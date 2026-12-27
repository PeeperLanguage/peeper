//! Match arguments in source order. A parameter is missing only if no
//! possible placement uses it. Calls with the right count skip this work.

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

use crate::Checker;
use crate::builder;
use crate::expression::expected::Expected;
use crate::expression::expected::PartialType;
use crate::expression::expected::Target;
use crate::expression::places::Projection;
use crate::functions::calls::fixed_parameters;
use crate::generics::FunctionUse;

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
    pending: Vec<Projection>,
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

/// A value belongs to a constant only if it fits at least one such slot
/// and no ordinary slot. Type parameters take no value.
fn constant_only(slots: &[(ParameterKind, Option<TypeId>)], fits: impl Fn(TypeId) -> bool) -> bool {
    let mut found = false;
    for &(kind, ty) in slots {
        if !ty.is_some_and(&fits) {
            continue;
        }
        if kind != ParameterKind::Constant {
            return false;
        }
        found = true;
    }
    found
}

impl ShortCall<'_> {
    fn fits(&self, checker: &Checker<'_, '_>, input: PartialType, at: usize) -> bool {
        match self.parameters[at].1 {
            None => matches!(
                input,
                PartialType::TypeArgument(_) | PartialType::Unresolved(_)
            ),
            Some(ty) => input.fits(checker, ty),
        }
    }

    /// A match for the first type also fits its repetitions. A different
    /// type in between can still fail, as in (i32, bool, i32) given 1.
    fn possible(&self, checker: &Checker<'_, '_>, arg: &Placement, at: usize) -> bool {
        let to = self.parameters[at].1;
        at == arg.last
            || to == self.parameters[arg.first].1
            || (arg.misfit && to.is_some())
            || self.fits(checker, arg.input, at)
    }

    pub(super) fn target<'t>(
        &self,
        checker: &Checker<'_, '_>,
        place: usize,
        given: &[Option<Placement>],
        choices: &'t mut Vec<TypeId>,
    ) -> (ParameterKind, Expected<'t>, Option<usize>) {
        let Some(arg) = &given[place] else {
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
        let first = first.expect("a value fills a value parameter");
        // Two parameters can agree on a type even if only one requires a constant.
        let types = &checker.tables.types;
        let mut broken = first == TypeId::INVALID;
        let mut all_known = !types.is_open(first);
        choices.clear();
        let others = (arg.first + 1..=arg.last).filter(|&at| self.possible(checker, arg, at));
        for at in others {
            let (other, Some(ty)) = self.parameters[at] else {
                continue;
            };
            if kind != other {
                kind = ParameterKind::Value;
            }
            broken |= ty == TypeId::INVALID;
            if broken || !all_known || ty == first {
                continue;
            }
            if choices.is_empty() && types.same(first, ty) {
                continue;
            }
            if choices.is_empty() {
                choices.push(first);
            }
            all_known = !types.is_open(ty);
            choices.push(ty);
        }
        let hint = match (all_known, choices.as_slice()) {
            _ if broken => Expected::Exact(TypeId::INVALID),
            (false, _) => Expected::Unknown,
            (true, []) => Expected::Exact(first),
            (true, candidates) => Expected::Candidates(candidates),
        };
        // A failed argument or a signature without a body cannot run on its own.
        if kind == ParameterKind::Constant && matches!(input, PartialType::InCaller(_)) {
            kind = ParameterKind::Value;
        }
        (kind, hint, position)
    }
}

impl builder::ThirBuilder<'_, '_, '_> {
    /// A known result can settle the scope before any operand is checked.
    #[inline(always)]
    pub(crate) fn check_operands(
        &mut self,
        target: Target<'_>,
        result: impl FnOnce(&Checker<'_, '_>) -> Option<PartialType>,
        check: impl FnOnce(&mut Self) -> thir::Expr,
    ) -> Result<thir::Expr, PartialType> {
        if let Target::Unplaced {
            mixed: Some(slots),
            independent_type,
            ..
        } = target
            && let Some(input) = result(self.checker)
        {
            if constant_only(slots, |ty| input.fits(self.checker, ty)) {
                return Ok(self.check_in_constant(|builder| {
                    let value = check(builder);
                    *independent_type = Some(value.ty);
                    value
                }));
            }
            // Binding a type or placing a later argument can rule out
            // the last runtime slot. Wait before allowing jumps out.
            if matches!(input, PartialType::Call(..)) || has_open_parameter(self.checker, slots) {
                return Err(input);
            }
        }
        Ok(check(self))
    }

    /// Learn the type once. A deferred argument has no checked children yet,
    /// so it can still take the scope of the parameter selected later.
    fn check_unplaced(
        &mut self,
        written: Id<ast::Expr>,
        slots: &[(ParameterKind, Option<TypeId>)],
        pending: &mut Vec<Projection>,
    ) -> (PartialType, Option<thir::Expr>) {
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
            return (
                PartialType::TypeArgument(self.written_type_argument(written)),
                None,
            );
        }
        let mixed = (constant && runtime).then_some(slots);
        let isolate = mixed.is_some() && self.function_use() == FunctionUse::Concrete;
        let mut independent_type = None;
        let mut partial = None;
        let mut check = |builder: &mut Self| {
            let context = Target::Unplaced {
                mixed,
                accepts_type,
                independent_type: &mut independent_type,
            };
            match builder.check_with_target(written, context) {
                Ok(value) => {
                    let value = builder.argument_value(written, value);
                    if !runtime || isolate {
                        // A failed operand can block evaluation without changing the result type.
                        independent_type.get_or_insert(value.ty);
                    }
                    value
                }
                Err(input) => {
                    partial = Some(input);
                    thir::Expr::UNDECIDED
                }
            }
        };
        let value = if !runtime {
            self.check_in_constant(check)
        } else if isolate {
            let checked = if matches!(self.evaluation, builder::Evaluation::Constant) {
                self.check_for_evaluation(check)
            } else {
                let outer = std::mem::replace(
                    &mut self.evaluation,
                    builder::Evaluation::Unplaced(Vec::new()),
                );
                let result = self.check_for_evaluation(check);
                let builder::Evaluation::Unplaced(work) =
                    std::mem::replace(&mut self.evaluation, outer)
                else {
                    unreachable!("nested evaluation restores its scope")
                };
                *pending = work;
                result
            };
            match checked {
                Err(value) if let Some(ty) = independent_type => {
                    return (PartialType::InCaller(ty), Some(value));
                }
                Ok(value) | Err(value) => value,
            }
        } else {
            check(self)
        };
        if let Some(input) = partial {
            if let PartialType::TypeArgument(ty) = input {
                let span = self.checker.module().ast.exprs.span(written);
                return (
                    PartialType::TypeArgument(self.checker.positional_type(ty, span)),
                    None,
                );
            }
            return (input, None);
        }
        let input = independent_type.map_or(PartialType::InCaller(value.ty), PartialType::Typed);
        (input, Some(value))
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
        let gaps = required - call.arguments.len();
        let mut next = 0;
        let mut earliest = 0;
        let mut in_order = true;
        for (place, arg) in given.iter_mut().enumerate() {
            let last = if variadic { required } else { place + gaps };
            if let Some(early) = &mut early {
                let (input, checked) = self.check_unplaced(
                    call.arguments[place],
                    &call.parameters[earliest..=last],
                    &mut arg.pending,
                );
                early[place] = checked;
                arg.input = input;
            }
            let input = arg.input;
            let mut first = (next..=last).find(|&at| call.fits(self.checker, input, at));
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
                    .any(|at| call.fits(self.checker, arg.input, at))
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
    ) -> (Vec<Option<Placement>>, TypeId) {
        let mut given = Vec::new();
        given.resize_with(call.arguments.len(), || Placement {
            input: PartialType::Typed(TypeId::UNDECIDED),
            pending: Vec::new(),
            misfit: false,
            first: required,
            last: required,
        });
        early.resize(given.len(), None);
        let (in_order, resolved) =
            self.match_signature(call, required, &mut given[..tail], signature, early);
        if in_order {
            self.report_missing(call, &given, required, message);
            tail = given.partition_point(|arg| arg.first < required);
        } else {
            self.report_argument_count(message, call.span, "", call.source);
        }
        // A call can move into the variadic tail. Finish its operands
        // before handing those values to the ordinary spread checker.
        let mut placed: Vec<_> = given
            .into_iter()
            .enumerate()
            .map(|(place, arg)| self.finish_argument(call, place, arg, in_order, &mut early[place]))
            .collect();
        placed.truncate(tail);
        (placed, resolved)
    }

    /// Finish only work that needed the final positions. Without a reliable
    /// match, check values without blaming a particular parameter.
    fn finish_argument(
        &mut self,
        call: &ShortCall<'_>,
        place: usize,
        mut arg: Placement,
        in_order: bool,
        early: &mut Option<thir::Expr>,
    ) -> Option<Placement> {
        let written = call.arguments[place];
        if !arg.pending.is_empty() || matches!(arg.input, PartialType::Call(..)) {
            let slots = &call.parameters[arg.first..=arg.last];
            let constant = in_order
                && constant_only(slots, |ty| arg.misfit || arg.input.fits(self.checker, ty));
            let mut resume = |builder: &mut Self| {
                if let PartialType::Call(callee, signature, owner) = arg.input {
                    let target = Target::Resolved(callee, signature, owner);
                    let value = builder
                        .check_with_target(written, target)
                        .expect("resolved call");
                    return builder.argument_value(written, value);
                }
                let mut value = early
                    .take()
                    .expect("a deferred expression has a result type");
                if !builder.finish_projections(std::mem::take(&mut arg.pending)) {
                    value.ty = TypeId::INVALID;
                }
                value
            };
            *early = Some(if constant {
                self.check_in_constant(resume)
            } else {
                resume(self)
            });
        }
        if matches!(arg.input, PartialType::Unresolved(_))
            && in_order
            && (arg.first..=arg.last)
                .all(|at| call.parameters[at].1.is_none() || !call.possible(self.checker, &arg, at))
        {
            arg.input = PartialType::TypeArgument(self.written_type_argument(written));
        }
        if matches!(arg.input, PartialType::TypeArgument(_)) {
            return Some(arg);
        }
        if !in_order {
            return None;
        }
        if arg.misfit && arg.first != arg.last {
            *early = Some(self.check_misfit(call, place, arg.input, early.take()));
            return None;
        }
        Some(arg)
    }

    fn check_misfit(
        &mut self,
        call: &ShortCall<'_>,
        place: usize,
        input: PartialType,
        early: Option<thir::Expr>,
    ) -> thir::Expr {
        let tree = &self.checker.module().ast;
        let written = call.arguments[place];
        let form = match input {
            PartialType::None => Some("`none`"),
            PartialType::Struct => Some("a struct literal"),
            _ => None,
        };
        let unknown = form.map(|_| TypeId::INVALID);
        let value = early.unwrap_or_else(|| self.inferred_argument(written, unknown));
        let found = match form {
            Some(form) => form.to_owned(),
            None if value.ty == TypeId::INVALID => return value,
            None => format!("`{}`", self.checker.type_text(value.ty)),
        };
        let message = format!(
            "no parameter of `{}` takes {found}",
            tree.file.slice(call.callee)
        );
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
        let shifted = (0..given.len()).find(|&i| given[i].first != i);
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
