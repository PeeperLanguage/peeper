//! Match arguments in source order. A parameter is missing only if no
//! possible placement uses it. Calls with the right count skip this work.

use std::cell::RefCell;

use arena::Id;
use diagnostics::Diagnostic;
use ids::DefId;
use model::entries::ParameterKind;
use model::semantic_types::ConstArgument;
use model::semantic_types::Type;
use model::semantic_types::TypeId;
use model::thir;
use source::Span;
use tree::ast;
use tree::operators::BinaryOp;

use crate::Checker;
use crate::builder;
use crate::constants::DeferredCall;
use crate::expression::expected::CandidateTypes;
use crate::expression::expected::DeferredStep;
use crate::expression::expected::Expected;
use crate::expression::expected::PartialType;
use crate::expression::expected::PendingOperators;
use crate::expression::expected::Target;
use crate::functions::calls::fixed_parameters;

pub(super) struct ShortCall<'a> {
    pub(super) arguments: &'a [Id<ast::Expr>],
    pub(super) source: (DefId, Option<u32>),
    pub(super) parameters: Vec<(ParameterKind, Option<TypeId>)>,
    pub(super) receiver: usize,
    pub(super) callee: Span,
    pub(super) span: Span,
}

pub(super) struct Placement {
    input: PartialType,
    branches: Vec<DeferredStep>,
    operators: Vec<(BinaryOp, Id<thir::Expr>)>,
    calls: Vec<DeferredCall>,
    /// No parameter in the ordered window fits. Only the final signature
    /// can tell us whether the argument fits elsewhere.
    misfit: bool,
    first: usize,
    last: usize,
}

fn has_open_parameter(
    checker: &Checker<'_, '_>,
    slots: &[(ParameterKind, Option<TypeId>)],
) -> bool {
    slots
        .iter()
        .any(|(_, ty)| ty.is_some_and(|ty| checker.tables.types.is_open(ty)))
}

/// A constant is required only when every possible value slot requires it.
fn common_role(left: ParameterKind, right: ParameterKind) -> ParameterKind {
    if left == right {
        left
    } else {
        ParameterKind::Value
    }
}

impl Checker<'_, '_> {
    /// In a call mixing const and runtime parameters, only the slots that fit count.
    /// An open parameter or deferred call can still change the answer.
    pub(crate) fn argument_requires_constant(
        &self,
        input: PartialType,
        slots: &[(ParameterKind, Option<TypeId>)],
    ) -> Result<bool, PartialType> {
        let role = slots
            .iter()
            .filter_map(|&(kind, ty)| ty.is_some_and(|ty| input.fits(self, ty)).then_some(kind))
            .reduce(common_role);
        if role == Some(ParameterKind::Constant) {
            Ok(true)
        } else if matches!(input, PartialType::Call(..)) || has_open_parameter(self, slots) {
            Err(input)
        } else {
            Ok(false)
        }
    }
}

impl Placement {
    /// Every branch that can supply a value must fit the same parameter.
    fn inputs(&self) -> impl Iterator<Item = PartialType> {
        DeferredStep::inputs(&self.branches)
            .map(|(_, input)| input)
            .chain(self.branches.is_empty().then_some(self.input))
    }
}

impl ShortCall<'_> {
    fn fits(&self, checker: &Checker<'_, '_>, arg: &Placement, at: usize) -> bool {
        match self.parameters[at].1 {
            None => matches!(
                arg.input,
                PartialType::TypeArgument(_) | PartialType::Unresolved(_)
            ),
            Some(ty) => arg.inputs().all(|input| input.fits(checker, ty)),
        }
    }

    /// Both ends fit, as do repetitions of either type. A different type
    /// in between can still fail, as in (i32, bool, i32) given 1.
    fn possible(&self, checker: &Checker<'_, '_>, arg: &Placement, at: usize) -> bool {
        let to = self.parameters[at].1;
        to == self.parameters[arg.first].1
            || to == self.parameters[arg.last].1
            || (arg.misfit && to.is_some())
            || self.fits(checker, arg, at)
    }

    fn target<'t>(
        &self,
        checker: &Checker<'_, '_>,
        arg: Option<&Placement>,
        candidates: &'t mut CandidateTypes,
    ) -> (ParameterKind, Expected<'t>, Option<usize>) {
        let Some(arg) = arg else {
            return (ParameterKind::Value, Expected::Unknown, None);
        };
        let position = (arg.first == arg.last).then_some(self.receiver + arg.first);
        let input = arg.input;
        if matches!(input, PartialType::TypeArgument(_)) {
            return (ParameterKind::Type, Expected::Unknown, position);
        }
        if matches!(input, PartialType::Unresolved(_)) {
            return (ParameterKind::Value, Expected::Unknown, None);
        }
        let (mut kind, first) = self.parameters[arg.first];
        let mut first = first.expect("a value fills a value parameter");
        // Two parameters can agree on a type even if only one requires a constant.
        let types = &checker.tables.types;
        let mut broken = first == TypeId::INVALID;
        let mut all_known = !types.is_open(first);
        let choices = candidates.reset();
        let others = (arg.first + 1..=arg.last).filter(|&at| self.possible(checker, arg, at));
        for at in others {
            let (other, Some(ty)) = self.parameters[at] else {
                continue;
            };
            kind = common_role(kind, other);
            broken |= ty == TypeId::INVALID;
            if broken || !all_known || ty == first || choices.last() == Some(&ty) {
                continue;
            }
            if choices.is_empty() {
                if let Some(shared) = types.common_spelling(first, ty) {
                    first = shared;
                    continue;
                }
                choices.push(first);
            }
            all_known = !types.is_open(ty);
            choices.push(ty);
        }
        let hint = match (all_known, choices.as_slice()) {
            _ if broken => Expected::Exact(TypeId::INVALID),
            (false, _) => Expected::Unknown,
            (true, []) => Expected::Exact(first),
            (true, _) => candidates.for_literals(types),
        };
        (kind, hint, position)
    }
}

impl builder::ThirBuilder<'_, '_, '_> {
    /// Learn the type once. A deferred argument has no checked children yet,
    /// so it can still take the scope of the parameter selected later.
    fn check_unplaced(
        &mut self,
        written: Id<ast::Expr>,
        slots: &[(ParameterKind, Option<TypeId>)],
        arg: &mut Placement,
    ) -> Option<thir::Expr> {
        let mut accepts_type = false;
        let mut constant = false;
        let mut runtime = false;
        for (kind, _) in slots {
            match kind {
                ParameterKind::Type => accepts_type = true,
                ParameterKind::Constant => constant = true,
                ParameterKind::Value | ParameterKind::Variadic => runtime = true,
            }
        }
        if !constant && !runtime {
            arg.input = PartialType::TypeArgument(self.written_type_argument(written));
            return None;
        }
        let mixed = (constant && runtime).then_some(slots);
        let mut deferred = false;
        let mut check = |builder: &mut Self| {
            let mut saved_names = builder.names.len();
            let pending = PendingOperators {
                slots,
                checks: RefCell::default(),
            };
            let (input, value) = builder.check_partial(
                written,
                Expected::Pending(&pending),
                mixed,
                accepts_type,
                &mut arg.branches,
                &mut saved_names,
            );
            arg.operators = pending.checks.into_inner();
            arg.input = input;
            let Some(mut value) = value else {
                deferred = true;
                return thir::Expr::UNDECIDED;
            };
            if value.ty.gives_no_value() && !arg.branches.is_empty() {
                (value, _) = builder.finish_branches(value, &arg.branches, Expected::Unknown);
                arg.branches.clear();
            }
            builder.argument_value(written, value)
        };
        let value = if !runtime {
            self.check_in_constant(check)
        } else if constant {
            let (checked, found) =
                self.check_before_demand(|builder| builder.check_for_evaluation(check));
            match checked {
                Ok(value) => {
                    arg.calls = found;
                    value
                }
                Err(_) => thir::Expr::INVALID,
            }
        } else {
            check(self)
        };
        if let PartialType::TypeArgument(ty) = arg.input {
            let span = self.checker.module().ast.exprs.span(written);
            arg.input = PartialType::TypeArgument(self.checker.positional_type(ty, span));
        }
        (!deferred).then_some(value)
    }

    /// Find the earliest and latest possible positions. Only the pass given
    /// storage for checked values may descend into the arguments.
    fn find_positions(
        &mut self,
        call: &ShortCall<'_>,
        required: usize,
        given: &mut [Placement],
        mut early: Option<&mut [Option<thir::Expr>]>,
    ) -> bool {
        let variadic = call.parameters.len() > required;
        let gaps = required - given.len();
        let mut next = 0;
        let mut earliest = 0;
        let mut in_order = true;
        for (place, arg) in given.iter_mut().enumerate() {
            let last = if variadic { required } else { place + gaps };
            if let Some(early) = &mut early {
                early[place] = self.check_unplaced(
                    call.arguments[place],
                    &call.parameters[earliest..=last],
                    arg,
                );
            }
            let input = arg.input;
            let mut first = (next..=last).find(|&at| call.fits(self.checker, arg, at));
            let misfit = first.is_none() && !matches!(input, PartialType::TypeArgument(_));
            if misfit {
                first = (next..=last).find(|&at| call.parameters[at].1.is_some());
            }
            let first = first.unwrap_or_else(|| {
                in_order = false;
                place
            });
            // Binding T can undo a gap before a value that matched T.
            // A supplied type still consumes at least one type position.
            if early.is_some() && first > earliest {
                if matches!(input, PartialType::TypeArgument(_)) {
                    earliest = (earliest..first)
                        .find(|&at| call.parameters[at].1.is_none())
                        .unwrap_or(first);
                } else if earliest == next
                    && !has_open_parameter(self.checker, &call.parameters[next..=first])
                {
                    earliest = first;
                }
            }
            next = (first + 1).min(required);
            earliest = (earliest + 1).min(next);
            arg.misfit = misfit;
            arg.first = first;
            arg.last = first;
        }

        // From the right, the arguments after this one take their latest
        // possible slots. A variadic parameter can be used more than once.
        if in_order {
            let mut end = call.parameters.len();
            for arg in given.iter_mut().rev() {
                if let Some(last) =
                    (arg.first + 1..end).rfind(|&at| call.possible(self.checker, arg, at))
                {
                    arg.last = last;
                }
                if arg.last < required {
                    end = arg.last;
                }
            }
        }
        in_order
    }

    /// A type may become certain only after placing values. Reuse their
    /// evidence when that type narrows the remaining choices.
    fn match_signature(
        &mut self,
        call: &mut ShortCall<'_>,
        required: usize,
        given: &mut [Placement],
        (initial, bindings): (TypeId, &mut [ConstArgument]),
        early: &mut [Option<thir::Expr>],
    ) -> (bool, TypeId) {
        let (definition, method) = call.source;
        let function = method
            .is_none()
            .then(|| model::program::entry(self.checker.modules, definition).function());
        let mut signature = initial;
        let mut check = Some(early);
        loop {
            let Type::Function {
                parameters,
                variadic,
                ..
            } = &self.checker.tables.types[signature]
            else {
                unreachable!("only a function can have missing arguments")
            };
            call.parameters.clear();
            call.parameters.extend(fixed_parameters(
                function,
                parameters,
                call.receiver,
                required,
            ));
            if *variadic {
                let slice = parameters.last().expect("a variadic parameter");
                call.parameters
                    .push((ParameterKind::Variadic, Some(self.variadic_element(*slice))));
            }

            if !self.find_positions(call, required, given, check.take()) {
                return (false, initial);
            }
            if bindings.is_empty() {
                break;
            }
            let supplied = |position| {
                let i = given.partition_point(|arg| call.receiver + arg.first < position);
                let arg = given.get(i)?;
                match arg.input {
                    PartialType::TypeArgument(ty)
                        if arg.first == arg.last && call.receiver + arg.first == position =>
                    {
                        Some(ty)
                    }
                    _ => None,
                }
            };
            match self
                .checker
                .bind_placed_types(definition, bindings, supplied)
            {
                Ok(false) => break,
                // A mismatch widened an earlier choice. Its assumed result
                // cannot justify a cast or a parameter-specific diagnostic.
                Err(()) => return (false, initial),
                Ok(true) => {
                    let next = self
                        .checker
                        .recover_signature(definition, initial, bindings, call.span);
                    if next == signature {
                        break;
                    }
                    signature = next;
                }
            }
        }
        // In f(u8, 300, [missing]), the array appears to fit an earlier T
        // until T binds to u8. Only then can we distinguish a bad value
        // from an out-of-order argument.
        let reordered = given.iter().any(|arg| {
            arg.misfit
                && (0..arg.first)
                    .chain(arg.last + 1..call.parameters.len())
                    .any(|at| call.fits(self.checker, arg, at))
        });
        if reordered {
            (false, initial)
        } else {
            (true, signature)
        }
    }

    /// Keep values that were checked while finding their positions. The
    /// ordinary call loop checks the rest with the resulting expectations.
    #[cold]
    pub(super) fn place_arguments(
        &mut self,
        call: &mut ShortCall<'_>,
        required: usize,
        mut tail: usize,
        signature: (TypeId, &mut [ConstArgument]),
        early: &mut Vec<Option<thir::Expr>>,
        message: String,
    ) -> (Vec<Placement>, bool, TypeId) {
        let mut given = Vec::new();
        given.resize_with(tail, || Placement {
            input: PartialType::Typed(TypeId::UNDECIDED),
            branches: Vec::new(),
            operators: Vec::new(),
            calls: Vec::new(),
            misfit: false,
            first: required,
            last: required,
        });
        early.resize(given.len(), None);
        let (in_order, resolved) =
            self.match_signature(call, required, &mut given, signature, early);
        if in_order {
            self.report_missing(call, &given, required, message);
            tail = given.partition_point(|arg| arg.first < required);
        } else {
            self.report_argument_count(message, call.span, "", call.source);
        }
        // A call can move into the variadic tail. Finish its operands
        // before handing those values to the ordinary spread checker.
        for (i, arg) in given.drain(tail..).enumerate() {
            let place = tail + i;
            self.finish_argument(
                call,
                place,
                arg,
                in_order,
                &mut early[place],
                &mut CandidateTypes::default(),
            );
        }
        (given, in_order, resolved)
    }

    /// Finish deferred operands with the same role and type that the call will use.
    pub(super) fn finish_argument<'t>(
        &mut self,
        call: &ShortCall<'_>,
        place: usize,
        mut arg: Placement,
        in_order: bool,
        early: &mut Option<thir::Expr>,
        choices: &'t mut CandidateTypes,
    ) -> (ParameterKind, Expected<'t>, Option<usize>) {
        let written = call.arguments[place];
        if matches!(arg.input, PartialType::Unresolved(_))
            && in_order
            && (arg.first..=arg.last)
                .all(|at| call.parameters[at].1.is_none() || !call.possible(self.checker, &arg, at))
        {
            arg.input = PartialType::TypeArgument(self.written_type_argument(written));
        }
        let placed = in_order || matches!(arg.input, PartialType::TypeArgument(_));
        let target = call.target(self.checker, placed.then_some(&arg), choices);
        let (kind, hint, _) = target;
        let constant = kind == ParameterKind::Constant;
        if !arg.branches.is_empty() || matches!(arg.input, PartialType::Call(..)) {
            let mut finish = |builder: &mut Self| {
                if let PartialType::Call(callee, signature, owner) = arg.input {
                    let target = Target::Resolved(callee, signature, owner);
                    let value = builder
                        .check_with_target(written, target)
                        .expect("resolved call");
                    builder.argument_value(written, value)
                } else {
                    let value = early.take().expect("choice with checked branches");
                    builder.finish_branches(value, &arg.branches, hint).0
                }
            };
            *early = Some(if constant {
                self.check_in_constant(finish)
            } else {
                finish(self)
            });
        }
        self.check_pending_operators(arg.operators, hint, arg.misfit);
        if !arg.calls.is_empty() {
            if constant {
                let value = early.take().expect("checked argument with deferred calls");
                *early = Some(self.require_calls(value, arg.calls));
            } else {
                self.defer_calls(arg.calls);
            }
        }
        if in_order && arg.misfit && arg.first != arg.last {
            // An exact target already checked each branch at its own location.
            if arg.branches.is_empty() || !matches!(hint, Expected::Exact(_)) {
                *early =
                    Some(self.check_misfit(call, written, arg.input, &arg.branches, early.take()));
            }
            return (ParameterKind::Value, Expected::Unknown, None);
        }
        target
    }

    fn check_misfit(
        &mut self,
        call: &ShortCall<'_>,
        written: Id<ast::Expr>,
        input: PartialType,
        branches: &[DeferredStep],
        early: Option<thir::Expr>,
    ) -> thir::Expr {
        let tree = &self.checker.module().ast;
        let name = tree.file.slice(call.callee);
        let form = |part| match part {
            PartialType::None => Some("`none`"),
            PartialType::Struct => Some("a struct literal"),
            _ => None,
        };
        let value = early.unwrap_or_else(|| {
            self.inferred_argument(written, form(input).map(|_| TypeId::INVALID))
        });

        let mut inputs = DeferredStep::inputs(branches);
        let first = inputs.next().unwrap_or((written, input));
        let mut others = inputs.filter(|(_, part)| *part != first.1).peekable();
        let mixed = others.peek().is_some();
        let mut rejected = false;
        for (at, part) in std::iter::once(first).chain(others) {
            // Even an occupied parameter may accept this branch, e.g. `none` for `?u8`.
            if mixed
                && call
                    .parameters
                    .iter()
                    .any(|&(_, ty)| ty.is_some_and(|ty| part.fits(self.checker, ty)))
            {
                continue;
            }
            rejected = true;
            let found = match part {
                PartialType::Typed(ty) if !self.checker.tables.types.is_open(ty) => ty,
                _ => value.ty,
            };
            let found = match form(part) {
                Some(form) => form.to_owned(),
                None if found == TypeId::INVALID => continue,
                None => format!("`{}`", self.checker.type_text(found)),
            };
            let message = format!("no parameter of `{name}` takes {found}");
            let span = tree.exprs.span(if mixed { at } else { written });
            self.checker
                .error(diagnostics::TYPE_MISMATCH, message, span);
            return thir::Expr::INVALID;
        }
        if rejected {
            return value;
        }
        let message = format!("no parameter of `{name}` accepts all branches of this argument");
        self.checker.error(
            diagnostics::TYPE_MISMATCH,
            message,
            tree.exprs.span(written),
        );
        thir::Expr::INVALID
    }

    fn report_missing(
        &mut self,
        call: &ShortCall<'_>,
        given: &[Placement],
        required: usize,
        message: String,
    ) {
        let tree = &self.checker.module().ast;
        let report = Diagnostic::new(diagnostics::WRONG_ARGUMENT_COUNT, message);
        let owner = self.checker.current_declaration();
        let shifted =
            (0..call.arguments.len()).find(|&i| given.get(i).is_none_or(|arg| arg.first != i));
        let at = shifted.map_or(call.span, |i| tree.exprs.span(call.arguments[i]));
        let mut report = report.label(owner, at, "");
        let mut missing = Vec::new();
        let mut unclear: Option<(usize, Span)> = None;
        for at in 0..required {
            let start = given.partition_point(|arg| arg.last < at);
            let fits = given[start..]
                .iter()
                .take_while(|arg| arg.first <= at)
                .find(|arg| call.possible(self.checker, arg, at));
            // A fixed position cannot overlap another ordered argument.
            if fits.is_some_and(|arg| arg.first == arg.last) {
                continue;
            }
            let place =
                self.checker
                    .parameter_span(call.source.0, call.source.1, call.receiver + at);
            if fits.is_some() {
                // Neighbors that could each be the missing one share a label.
                let run = match unclear {
                    Some((last, run)) if last + 1 == at => {
                        report.labels.pop();
                        Span::new(run.start as usize, place.end as usize)
                    }
                    _ => place,
                };
                unclear = Some((at, run));
                report = report.label(call.source.0, run, "an argument may be missing here");
            } else {
                missing.push(at);
                report = report.label(call.source.0, place, "missing argument");
            }
        }
        let ordinary = call
            .arguments
            .first()
            .is_none_or(|&id| tree.exprs.span(id).start >= call.callee.end);
        if unclear.is_none() && ordinary && tree.file.slice(call.span).ends_with(')') {
            let help = if missing.len() == 1 {
                "provide the missing argument"
            } else {
                "provide the missing arguments"
            };
            report = report.example(help, self.placeholders(call, &missing));
        }
        self.checker.report(report);
    }

    /// Only definite gaps get a preview. Each earlier omission shifts
    /// the remaining arguments one place to the left.
    fn placeholders(&self, call: &ShortCall<'_>, missing: &[usize]) -> Vec<diagnostics::fix::Fix> {
        let tree = &self.checker.module().ast;
        let mut omitted = 0;
        let gaps = missing.chunk_by(|&a, &b| a + 1 == b);
        gaps.map(|gap| {
            let position = gap[0] - omitted;
            omitted += gap.len();
            let texts: Vec<_> = (gap.iter())
                .map(|&at| match call.parameters[at].1 {
                    None => "/* type */".to_owned(),
                    Some(TypeId::INVALID) => "/* argument */".to_owned(),
                    Some(ty) => format!("/* {} */", self.checker.type_text(ty)),
                })
                .collect();
            let text = texts.join(", ");
            let (at, text) = match (call.arguments.get(position), call.arguments.last()) {
                (Some(&next), _) => (tree.exprs.span(next).start, format!("{text}, ")),
                (None, Some(&last)) => (tree.exprs.span(last).end, format!(", {text}")),
                (None, None) => (call.span.end - 1, text), // before the `)`
            };
            self.checker.fix(Span::at(at as usize), text)
        })
        .collect()
    }
}
