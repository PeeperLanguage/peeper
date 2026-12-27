//! Match arguments in source order. A parameter is missing only if no
//! possible placement uses it. Calls with the right count skip this work.

use arena::Id;
use diagnostics::Diagnostic;
use ids::DefId;
use model::entries::ParameterKind;
use model::semantic_types::TypeId;
use model::thir;
use source::Span;
use tree::ast;

use crate::Checker;
use crate::builder;
use crate::expression::expected::Expected;
use crate::expression::expected::PartialType;
use crate::functions::calls::Target;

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
    /// An argument that fits nowhere could have been meant for any value slot.
    misfit: bool,
    first: usize,
    last: usize,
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
    /// A match for the first type also fits its repetitions. A different
    /// type in between can still fail, as in (i32, bool, i32) given 1.
    fn possible(&self, checker: &Checker<'_, '_>, arg: &Placement, at: usize) -> bool {
        if at == arg.first || at == arg.last {
            return true;
        }
        let Some(to) = self.parameters[at].1 else {
            return false;
        };
        arg.misfit || self.parameters[arg.first].1 == Some(to) || arg.input.fits(checker, to)
    }

    pub(super) fn target<'t>(
        &self,
        checker: &Checker<'_, '_>,
        place: usize,
        given: &[Option<Placement>],
        choices: &'t mut Vec<TypeId>,
    ) -> (ParameterKind, Expected<'t>, Option<usize>) {
        let Some(arg) = &given[place] else {
            let kind = match self.parameters[place].0 {
                ParameterKind::Type => ParameterKind::Type,
                _ => ParameterKind::Value,
            };
            return (kind, Expected::Unknown, None);
        };
        let position = (arg.first == arg.last).then_some(self.receiver + arg.first);
        let (mut kind, Some(first)) = self.parameters[arg.first] else {
            return (ParameterKind::Type, Expected::Unknown, position);
        };
        // Two parameters can agree on a type even if only one requires a constant.
        let types = &checker.tables.types;
        let known = |ty| ty != TypeId::INVALID && !types.is_open(ty);
        let mut all_known = known(first);
        choices.clear();
        let others = (arg.first + 1..=arg.last).filter(|&at| self.possible(checker, arg, at));
        for at in others {
            let (other, Some(ty)) = self.parameters[at] else {
                continue;
            };
            if kind != other {
                kind = ParameterKind::Value;
            }
            if !all_known || ty == first {
                continue;
            }
            if choices.is_empty() && types.same(first, ty) {
                continue;
            }
            if choices.is_empty() {
                choices.push(first);
            }
            all_known = known(ty);
            choices.push(ty);
        }
        let hint = match (all_known, choices.as_slice()) {
            (false, _) => Expected::Unknown,
            (true, []) => Expected::Exact(first),
            (true, candidates) => Expected::Candidates(candidates),
        };
        // A value checked under the caller's jump rules cannot be evaluated on its own.
        if kind == ParameterKind::Constant && matches!(arg.input, PartialType::InCaller(_)) {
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
        fits: impl Fn(&Checker<'_, '_>, TypeId) -> bool,
        check: impl FnOnce(&mut Self) -> thir::Expr,
    ) -> thir::Expr {
        if let Target::Unplaced {
            slots,
            independent_type,
        } = target
            && constant_only(slots, |ty| fits(self.checker, ty))
        {
            return self.check_in_constant(|builder| {
                let value = check(builder);
                *independent_type = Some(value.ty);
                value
            });
        }
        check(self)
    }

    /// Learn the type once. A deferred argument has no checked children yet,
    /// so it can still take the scope of the parameter selected later.
    fn check_unplaced(
        &mut self,
        written: Id<ast::Expr>,
        slots: &[(ParameterKind, Option<TypeId>)],
    ) -> (PartialType, Option<thir::Expr>) {
        let all_constant = constant_only(slots, |_| true);
        let mut independent_type = None;
        let mut partial = None;
        let mut check = |builder: &mut Self| {
            let context = Target::Unplaced {
                slots: if all_constant { &[] } else { slots },
                independent_type: &mut independent_type,
            };
            match builder.check_with_target(written, context) {
                Ok(value) => {
                    let value = builder.argument_value(written, value);
                    if all_constant {
                        independent_type = Some(value.ty);
                    }
                    value
                }
                Err(input) => {
                    partial = Some(input);
                    thir::Expr::UNDECIDED
                }
            }
        };
        let value = if all_constant {
            self.check_in_constant(check)
        } else {
            check(self)
        };
        if let Some(input) = partial {
            return (input, None);
        }
        let input = independent_type.map_or(PartialType::InCaller(value.ty), PartialType::Typed);
        (input, Some(value))
    }

    /// Keep values that were checked while finding their positions. The
    /// ordinary call loop checks the rest with the resulting expectations.
    #[cold]
    pub(super) fn place_arguments(
        &mut self,
        call: &ShortCall<'_>,
        required: usize,
        mut tail: usize,
        early: &mut Vec<Option<thir::Expr>>,
        message: String,
    ) -> Vec<Option<Placement>> {
        let variadic = call.parameters.len() > required;
        let gaps = required - call.arguments.len();
        let mut given = Vec::with_capacity(call.arguments.len());
        let mut next = 0;
        let mut in_order = true;
        early.resize(call.arguments.len(), None);
        for (place, &written) in call.arguments.iter().enumerate() {
            // Spreads start the tail. Positional types were bound in copy_called.
            if place >= tail || call.parameters[place].0 == ParameterKind::Type {
                let at = if place >= tail { required } else { place };
                in_order &= at == required || next == at;
                next = at + 1;
                given.push(Placement {
                    input: PartialType::Typed(TypeId::UNDECIDED),
                    misfit: false,
                    first: at,
                    last: at,
                });
                continue;
            }
            let last = if variadic { required } else { place + gaps };
            let (input, checked) = self.check_unplaced(written, &call.parameters[next..=last]);
            early[place] = checked;
            let fits = |at: usize| {
                call.parameters[at]
                    .1
                    .is_some_and(|ty| input.fits(self.checker, ty))
            };
            let (first, misfit) = if let Some(first) = (next..=last).find(|&at| fits(at)) {
                (first, false)
            } else if (0..next).chain(last + 1..call.parameters.len()).any(fits) {
                in_order = false;
                (place, false)
            } else {
                (next, true)
            };
            next = (first + 1).min(required);
            given.push(Placement {
                input,
                misfit,
                first,
                last: first,
            });
        }

        // From the right, the arguments after this one take their latest
        // possible slots. A variadic parameter can be used more than once.
        if in_order {
            let mut end = call.parameters.len();
            for arg in given[..tail].iter_mut().rev() {
                if call.parameters[arg.first].0 != ParameterKind::Type
                    && let Some(last) =
                        (arg.first + 1..end).rfind(|&at| call.possible(self.checker, arg, at))
                {
                    arg.last = last;
                }
                if arg.last < required {
                    end = arg.last;
                }
            }
            self.report_missing(call, &given, required, message);
            tail = given.partition_point(|arg| arg.first < required);
        } else {
            self.report_argument_count(message, call.span, "", call.source);
        }
        given
            .into_iter()
            .take(tail)
            .enumerate()
            .map(|(place, arg)| {
                if in_order && (!arg.misfit || arg.first == arg.last) {
                    return Some(arg);
                }
                if arg.misfit {
                    let value = early[place].take();
                    early[place] = Some(self.check_misfit(call, place, arg.input, value));
                }
                None
            })
            .collect()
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
