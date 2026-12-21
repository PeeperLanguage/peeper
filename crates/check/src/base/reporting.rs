//! What the checker reports, and the texts of types and counts its messages
//! share.

use std::cell::RefCell;

use diagnostics::Code;
use diagnostics::Diagnostic;
use diagnostics::fix::Fix;
use ids::DefId;
use model::semantic_types::Naming;
use model::semantic_types::TypeId;
use source::Origin;
use source::Owner;
use source::Span;

use crate::Checker;
use crate::Checking;
use crate::ModuleChecks;
use crate::generics::uses::Use;

/// What one check reported and which other checks it required.
#[derive(Default)]
pub(crate) struct Reports {
    pub(crate) finding_indices: Vec<usize>,
    pub(crate) uses: Vec<Use>,
}

impl ModuleChecks {
    /// Raw findings in emission order. Use `diagnostics` to report a program.
    pub fn findings(&self) -> &[Diagnostic] {
        &self.findings
    }

    /// Checks can nest. Keep emission order while indexing each result separately.
    pub(crate) fn add_finding(&mut self, by: Checking, diagnostic: Diagnostic) {
        let reports = self.reports.entry(by).or_default();
        reports.finding_indices.push(self.findings.len());
        self.findings.push(diagnostic);
    }

    pub(crate) fn findings_of(&self, by: Checking) -> impl Iterator<Item = &Diagnostic> {
        self.reports
            .get(&by)
            .into_iter()
            .flat_map(|reports| &reports.finding_indices)
            .map(|&index| &self.findings[index])
    }

    /// Checks started on demand can append their own errors to the same module.
    pub(crate) fn reported_error(&self, by: Checking, since: usize) -> bool {
        self.findings.len() != since
            && self.reports.get(&by).is_some_and(|reports| {
                reports
                    .finding_indices
                    .iter()
                    .rev()
                    .take_while(|&&index| index >= since)
                    .any(|&index| self.findings[index].is_error())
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
            .expect("a finding belongs to a check");
        self.report_at(active, diagnostic);
    }

    /// A cycle starts at an earlier frame. Its caller owns the diagnostic.
    pub(crate) fn report_at(&mut self, index: usize, mut diagnostic: Diagnostic) {
        let frame = &self.tables.stack[index];
        let by = frame.result;
        let module = self.tables.result_module(by).index();
        if frame.call.is_some() {
            if self.tables.module_checks[module]
                .findings_of(by)
                .any(|earlier| earlier.reports_same(&diagnostic))
            {
                return;
            }
            diagnostic = self.label_calls(index, diagnostic);
        }
        self.tables.module_checks[module].add_finding(by, diagnostic);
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
        let owner = self.current_declaration();
        let mut diagnostic = Diagnostic::new(code, message).label(owner, span, "");
        if let Some(meant) = meant {
            let text = format!("did you mean `{meant}`?");
            diagnostic = diagnostic.guess(text, vec![self.fix(span, meant)]);
        }
        self.report(diagnostic);
    }

    /// Reports syntax the checker does not handle, such as `what` =
    /// "reference types".
    pub(crate) fn not_supported(&mut self, span: Span, what: &str) -> TypeId {
        let message = format!("{what} are not supported");
        self.error(diagnostics::NOT_SUPPORTED, message, span)
    }
}
