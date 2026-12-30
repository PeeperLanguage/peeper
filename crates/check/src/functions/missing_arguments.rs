//! Match arguments in source order. A parameter is missing only if no
//! possible placement uses it. Calls with the right count skip this work.

use std::cell::RefCell;

use arena::Id;
use diagnostics::Diagnostic;
use ids::DefId;
use model::entries::ParameterKind;
use model::semantic_types::{ConstArgument, Type, TypeId};
use model::thir;
use source::Span;
use tree::ast;
use tree::operators::BinaryOp;

use super::calls;
use crate::Checker;
use crate::builder;
use crate::constants::DeferredCall;
use crate::expression::expected::{DeferredStep, PartialType, TypeContext};
use crate::expression::operators::{CandidateTypes, PendingOperators};

/// The possible parameters can change as generic types become known.
/// The call being matched stays the same.
pub(super) struct ShortCall<'a> {
    pub(super) written: &'a calls::Call,
    pub(super) source: (DefId, Option<u32>),
    pub(super) parameters: Vec<(ParameterKind, Option<TypeId>)>,
}

pub(super) struct Placement {
    input: PartialType,
    branches: Vec<DeferredStep>,
    /// Operands still need checking in their original `unsafe` scope.
    pending_call: Option<Box<(calls::Call, bool)>>,
    operators: Vec<(BinaryOp, Id<thir::Expr>)>,
    required_bodies: Vec<DeferredCall>,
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

/// Given `fn either(x: i32, const y: i32)`, the result of `read(n)` in
/// `either(read(n))` fits both slots. Its arguments need the chosen scope.
pub(crate) struct MixedArgument<'a> {
    slots: &'a [(ParameterKind, Option<TypeId>)],
    pub(super) call: &'a mut Option<Box<(calls::Call, bool)>>,
}

impl MixedArgument<'_> {
    pub(super) fn requires_constant(&self, checker: &Checker<'_, '_>, input: PartialType) -> bool {
        self.slots
            .iter()
            .filter_map(|&(kind, ty)| ty.is_some_and(|ty| input.fits(checker, ty)).then_some(kind))
            .reduce(common_role)
            == Some(ParameterKind::Constant)
    }

    /// An open parameter can still change which slots fit an operand.
    pub(crate) fn operand_scope(
        &self,
        checker: &Checker<'_, '_>,
        input: PartialType,
    ) -> Result<bool, PartialType> {
        if self.requires_constant(checker, input) {
            Ok(true)
        } else if has_open_parameter(checker, self.slots) {
            Err(input)
        } else {
            Ok(false)
        }
    }
}

impl Placement {
    /// Every branch that can supply a value must fit the same parameter.
    fn inputs(&self) -> impl Iterator<Item = PartialType> {
        DeferredStep::values(&self.branches)
            .map(|(_, input, _)| input)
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
    ) -> (ParameterKind, TypeContext<'t>, Option<usize>) {
        let Some(arg) = arg else {
            return (ParameterKind::Value, TypeContext::Unknown, None);
        };
        let position =
            (arg.first == arg.last).then_some(self.written.first_parameter() + arg.first);
        let input = arg.input;
        if matches!(input, PartialType::TypeArgument(_)) {
            return (ParameterKind::Type, TypeContext::Unknown, position);
        }
        if matches!(input, PartialType::Unresolved(_)) {
            return (ParameterKind::Value, TypeContext::Unknown, None);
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
            _ if broken => TypeContext::Exact(TypeId::INVALID),
            (false, _) => TypeContext::Unknown,
            (true, []) => TypeContext::Exact(first),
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
        let mut deferred = false;
        let mut check = |builder: &mut Self| {
            let mut saved_names = builder.names.len();
            let checks = RefCell::default();
            let pending = PendingOperators {
                slots,
                checks: &checks,
                outer: None,
            };
            let (input, value) = builder.check_partial(
                written,
                TypeContext::Pending(&pending),
                (constant && runtime).then_some(MixedArgument {
                    slots,
                    call: &mut arg.pending_call,
                }),
                accepts_type,
                &mut arg.branches,
                &mut saved_names,
            );
            arg.operators = checks.into_inner();
            arg.input = input;
            let Some(mut value) = value else {
                deferred = true;
                return thir::Expr::UNDECIDED;
            };
            if value.ty.gives_no_value() && !arg.branches.is_empty() {
                (value, _) = builder.finish_branches(value, &arg.branches, TypeContext::Unknown);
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
                    arg.required_bodies = found;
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
                    call.written.arguments[place],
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
        let first = call.written.first_parameter();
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
            call.parameters.extend(calls::fixed_parameters(
                function, parameters, first, required,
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
                let i = given.partition_point(|arg| first + arg.first < position);
                let arg = given.get(i)?;
                match arg.input {
                    PartialType::TypeArgument(ty)
                        if arg.first == arg.last && first + arg.first == position =>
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
                    let next = self.checker.recover_signature(
                        definition,
                        initial,
                        bindings,
                        call.written.span,
                    );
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
            pending_call: None,
            operators: Vec::new(),
            required_bodies: Vec::new(),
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
            self.report_argument_count(message, call.written.span, "", call.source);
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
    ) -> (ParameterKind, TypeContext<'t>, Option<usize>) {
        let written = call.written.arguments[place];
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
        if !arg.branches.is_empty() || arg.pending_call.is_some() {
            let finish = |builder: &mut Self| {
                if let Some(pending) = arg.pending_call {
                    let (call, in_unsafe) = *pending;
                    let outer = std::mem::replace(&mut builder.in_unsafe, in_unsafe);
                    let value = source::grow_stack(|| builder.call_found(call));
                    builder.in_unsafe = outer;
                    builder.body.has_errors |= value.is_invalid();
                    // The signature placed the call. Only a value it actually
                    // supplied can justify a type mismatch.
                    let argument = builder.argument_value(written, value);
                    arg.input = PartialType::Typed(argument.ty);
                    argument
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
        if !arg.required_bodies.is_empty() {
            if constant {
                let value = early.take().expect("checked argument with deferred calls");
                *early = Some(self.require_calls(value, arg.required_bodies));
            } else {
                self.defer_calls(arg.required_bodies);
            }
        }
        if in_order && arg.misfit && arg.first != arg.last {
            // An exact target already checked each branch at its own location.
            if arg.branches.is_empty() || !matches!(hint, TypeContext::Exact(_)) {
                *early =
                    Some(self.check_misfit(call, written, arg.input, &arg.branches, early.take()));
            }
            return (ParameterKind::Value, TypeContext::Unknown, None);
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
        let name = tree.file.slice(call.written.callee_span);
        let value = early.unwrap_or_else(|| {
            self.inferred_argument(written, input.literal_form().map(|_| TypeId::INVALID))
        });

        // Even an occupied parameter may accept one path, e.g. `none` for `?u8`.
        let rejected = self.rejected_value(written, input, &value, branches, |part| {
            branches.is_empty()
                || !call
                    .parameters
                    .iter()
                    .any(|&(_, ty)| ty.is_some_and(|ty| part.fits(self.checker, ty)))
        });
        let Some((at, part, found)) = rejected else {
            let message = format!("no parameter of `{name}` accepts all branches of this argument");
            self.checker.error(
                diagnostics::TYPE_MISMATCH,
                message,
                tree.exprs.span(written),
            );
            return thir::Expr::INVALID;
        };
        let found = match part.literal_form() {
            Some(form) => form.to_owned(),
            None if found == TypeId::INVALID => return value,
            None if found == TypeId::UNDECIDED => "this value".to_owned(),
            None => format!("`{}`", self.checker.type_text(found)),
        };
        let message = format!("no parameter of `{name}` takes {found}");
        self.checker
            .error(diagnostics::TYPE_MISMATCH, message, tree.exprs.span(at));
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
        let shifted = (0..call.written.arguments.len())
            .find(|&i| given.get(i).is_none_or(|arg| arg.first != i));
        let at = shifted.map_or(call.written.span, |i| {
            tree.exprs.span(call.written.arguments[i])
        });
        let mut report = report.label(owner, at, "");
        let mut missing = Vec::new();
        let mut unclear: Option<(usize, Span)> = None;
        let first = call.written.first_parameter();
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
            let place = self
                .checker
                .parameter_span(call.source.0, call.source.1, first + at);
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
            .written
            .arguments
            .first()
            .is_none_or(|&id| tree.exprs.span(id).start >= call.written.callee_span.end);
        if unclear.is_none() && ordinary && tree.file.slice(call.written.span).ends_with(')') {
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
            let (at, text) = match (
                call.written.arguments.get(position),
                call.written.arguments.last(),
            ) {
                (Some(&next), _) => (tree.exprs.span(next).start, format!("{text}, ")),
                (None, Some(&last)) => (tree.exprs.span(last).end, format!(", {text}")),
                (None, None) => (call.written.span.end - 1, text), // before the `)`
            };
            self.checker.fix(Span::at(at as usize), text)
        })
        .collect()
    }
}
