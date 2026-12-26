//! What the checker reports, and the texts of types and counts its messages
//! share.

use std::cell::RefCell;

use diagnostics::Code;
use diagnostics::Diagnostic;
use diagnostics::fix::Fix;
use ids::DeclarationCopy;
use ids::DefId;
use model::semantic_types::Naming;
use model::semantic_types::TypeId;
use rustc_hash::FxHashMap;
use source::Origin;
use source::Owner;
use source::Span;

use crate::Checker;
use crate::Checking;
use crate::ModuleChecks;
use crate::Tables;

/// Checks can nest. Keep messages in emission order and index each check's own.
#[derive(Default)]
pub(crate) struct Diagnostics {
    emitted: Vec<Diagnostic>,
    by_check: FxHashMap<Checking, Vec<usize>>,
}

impl ModuleChecks {
    /// Includes cached diagnostics. Use `live_diagnostics` for the current program.
    pub fn emitted_diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics.emitted
    }
}

impl Tables {
    /// Attach later diagnostics to their body.
    pub fn record_body_diagnostics(&mut self, copy: DeclarationCopy, diagnostics: Vec<Diagnostic>) {
        let body = Checking::Body(copy);
        let module = self.result_module(body).index();
        for diagnostic in diagnostics {
            self.module_checks[module]
                .diagnostics
                .push(body, diagnostic);
        }
    }
}

impl Diagnostics {
    /// Nested checks interleave their messages with the result being replaced.
    pub(crate) fn discard(&mut self, by: Checking) {
        let Some(removed) = self.by_check.remove(&by) else {
            return;
        };
        for index in self.by_check.values_mut().flatten() {
            *index -= removed.partition_point(|old| old < index);
        }
        let mut positions = removed.into_iter().peekable();
        let mut index = 0;
        self.emitted.retain(|_| {
            let keep = positions.next_if_eq(&index).is_none();
            index += 1;
            keep
        });
    }

    pub(crate) fn push(&mut self, check: Checking, diagnostic: Diagnostic) {
        self.by_check
            .entry(check)
            .or_default()
            .push(self.emitted.len());
        self.emitted.push(diagnostic);
    }

    pub(crate) fn for_check(&self, check: Checking) -> impl Iterator<Item = &Diagnostic> {
        self.by_check
            .get(&check)
            .into_iter()
            .flatten()
            .map(|&index| &self.emitted[index])
    }

    pub(crate) fn with_owners(&self) -> impl Iterator<Item = (Checking, &Diagnostic)> {
        self.by_check.iter().flat_map(move |(&check, indices)| {
            indices
                .iter()
                .map(move |&index| (check, &self.emitted[index]))
        })
    }

    /// Errors in nested checks belong to those checks alone.
    pub(crate) fn has_error_since(&self, check: Checking, since: usize) -> bool {
        self.emitted.len() != since
            && self.by_check.get(&check).is_some_and(|indices| {
                indices
                    .iter()
                    .rev()
                    .take_while(|&&index| index >= since)
                    .any(|&index| self.emitted[index].is_error())
            })
    }
}

/// Why a call of `callee` with `given` arguments is wrong, when it takes
/// `fixed` of them, or at least that many when `variadic`.
pub(crate) fn argument_count_message(
    callee: &str,
    what: &str,
    fixed: usize,
    variadic: bool,
    given: usize,
) -> String {
    format!(
        "`{callee}` takes {}{fixed} {what}{}, but {given} {} given",
        if variadic { "at least " } else { "" },
        if fixed == 1 { "" } else { "s" },
        if given == 1 { "was" } else { "were" },
    )
}

impl Checker<'_, '_> {
    /// The type `ty` as a message names it (`Types::text`).
    pub(crate) fn type_text(&self, ty: TypeId) -> String {
        model::program::type_text(self.modules, &self.tables.types, ty)
    }

    /// Both types as a message names them, with each one's module when two
    /// different declarations in them read the same: `a::Point`, `[1]b::Point`.
    pub(crate) fn type_texts(&self, first: TypeId, second: TypeId) -> (String, String) {
        let name = |naming: Naming| model::program::named_text(self.modules, naming);
        // `Types::text` needs a closure it can copy, so this one cannot own the list.
        let written = RefCell::new(Vec::new());
        let plain = |naming: Naming| {
            if let Naming::Declaration(definition) = naming {
                written.borrow_mut().push(definition);
            }
            name(naming)
        };
        let texts = (
            self.tables.types.text(first, plain),
            self.tables.types.text(second, plain),
        );
        let written = written.into_inner();
        let clash = |&one: &DefId| {
            let same_name = |&other: &DefId| {
                one != other && name(Naming::Declaration(one)) == name(Naming::Declaration(other))
            };
            written.iter().any(same_name)
        };
        if !written.iter().any(clash) {
            return texts;
        }
        // A type parameter is the one of the declaration being checked.
        let with_module = |naming: Naming| match naming {
            Naming::Declaration(definition) => {
                let module = &self.modules[definition.module.index()];
                format!("{}::{}", module.path, name(naming))
            }
            Naming::Parameter { .. } => name(naming).to_owned(),
        };
        (
            self.tables.types.text(first, with_module),
            self.tables.types.text(second, with_module),
        )
    }

    /// Report a diagnostic in the active check.
    pub fn report(&mut self, diagnostic: Diagnostic) {
        let active = self
            .tables
            .stack
            .len()
            .checked_sub(1)
            .expect("a diagnostic belongs to a check");
        self.report_at(active, diagnostic);
    }

    /// A cycle starts at an earlier frame. Its caller owns the diagnostic.
    pub(crate) fn report_at(&mut self, index: usize, mut diagnostic: Diagnostic) {
        let frame = &self.tables.stack[index];
        let by = frame.result;
        let module = self.tables.result_module(by).index();
        if frame.call.is_some() {
            if self.tables.module_checks[module]
                .diagnostics
                .for_check(by)
                .any(|earlier| earlier.reports_same(&diagnostic))
            {
                return;
            }
            diagnostic = self.label_calls(index, diagnostic);
        }
        self.tables.module_checks[module]
            .diagnostics
            .push(by, diagnostic);
    }

    /// A fix that writes `new_text` over `span` of the declaration being
    /// checked.
    pub(crate) fn fix(&self, span: Span, new_text: String) -> Fix {
        Fix {
            at: Origin {
                owner: Owner::Declaration(self.current_declaration()),
                span,
            },
            new_text,
        }
    }

    /// Reports the error `message` at `span` of the module, and gives the type
    /// of an error already reported, so nothing more is reported about it.
    pub fn error(&mut self, code: Code, message: impl Into<String>, span: Span) -> TypeId {
        let diagnostic = Diagnostic::new(code, message).label(self.current_declaration(), span, "");
        self.report(diagnostic);
        TypeId::INVALID
    }

    /// Reports the error `message` about the name at `span`, which names
    /// nothing, with a guess that it meant `meant`.
    pub(crate) fn report_unknown(
        &mut self,
        code: Code,
        span: Span,
        message: String,
        meant: Option<String>,
    ) {
        let diagnostic = self.unknown_diagnostic(code, span, message, meant, Some(span));
        self.report(diagnostic);
    }

    /// A spelling hint can be useful even when there is no safe edit.
    pub(crate) fn unknown_diagnostic(
        &self,
        code: Code,
        span: Span,
        message: String,
        meant: Option<String>,
        replace: Option<Span>,
    ) -> Diagnostic {
        let owner = self.current_declaration();
        let mut diagnostic = Diagnostic::new(code, message).label(owner, span, "");
        if let Some(meant) = meant {
            let text = format!("did you mean `{meant}`?");
            let fixes = replace.map(|at| self.fix(at, meant)).into_iter().collect();
            diagnostic = diagnostic.guess(text, fixes);
        }
        diagnostic
    }

    /// Reports syntax the checker does not handle, such as `what` =
    /// "reference types".
    pub(crate) fn not_supported(&mut self, span: Span, what: &str) -> TypeId {
        let message = format!("{what} are not supported");
        self.error(diagnostics::NOT_SUPPORTED, message, span)
    }
}
