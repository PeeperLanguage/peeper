//! Compiler diagnostics. Each step returns the diagnostics it finds together
//! with its result; nothing collects them in a shared place.

use source::Origin;
use source::Owner;
use source::Span;

use crate::fix::Fix;

mod colors;
pub mod fix;
pub mod printer;
pub mod suggest;

/// From the most severe; the printer compares them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Severity {
    Error,
    Warning,
    Info,
    Hint,
}

/// What kind of problem a diagnostic reports. Each code is declared once,
/// below, together with its severity, so changing an id cannot change a
/// severity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Code {
    pub id: &'static str,
    pub severity: Severity,
}

const fn error(id: &'static str) -> Code {
    Code {
        id,
        severity: Severity::Error,
    }
}

const fn warning(id: &'static str) -> Code {
    Code {
        id,
        severity: Severity::Warning,
    }
}

const fn info(id: &'static str) -> Code {
    Code {
        id,
        severity: Severity::Info,
    }
}

const fn hint(id: &'static str) -> Code {
    Code {
        id,
        severity: Severity::Hint,
    }
}

pub const UNEXPECTED_CHARACTER: Code = error("L0001");
pub const UNTERMINATED_STRING: Code = error("L0002");
pub const INVALID_NUMBER: Code = error("L0003");
pub const UNTERMINATED_COMMENT: Code = error("L0005");
pub const EXPECTED_TOKEN: Code = error("P0002");
pub const INVALID_EXPRESSION: Code = error("P0003");
pub const INVALID_STATEMENT: Code = error("P0004");
pub const INVALID_DECLARATION: Code = error("P0005");
pub const MISSING_TYPE: Code = error("P0007");
pub const INVALID_TYPE: Code = error("P0011");
pub const INVALID_NUMBER_SUFFIX: Code = error("S0007");
pub const MODULE_NOT_FOUND: Code = error("M0001");
pub const CYCLIC_IMPORT: Code = error("M0002");
pub const INVALID_IMPORT_PATH: Code = error("M0003");
pub const NOT_EXPORTED: Code = error("M0004");
pub const ALIAS_IN_USE: Code = error("M0005");
pub const INVALID_ENTRY_POINT: Code = error("M0006");
pub const INVALID_PROJECT_FILE: Code = error("M0007");
pub const TYPE_MISMATCH: Code = error("T0001");
pub const UNDEFINED_NAME: Code = error("T0002");
pub const ALREADY_DECLARED: Code = error("T0003");
pub const INVALID_OPERATION: Code = error("T0004");
pub const NOT_CALLABLE: Code = error("T0005");
pub const WRONG_ARGUMENT_COUNT: Code = error("T0006");
pub const INVALID_ASSIGNMENT: Code = error("T0007");
pub const UNKNOWN_FIELD: Code = error("T0010");
pub const CIRCULAR_DEPENDENCY: Code = error("T0013");
pub const INVALID_CAST: Code = error("T0014");
pub const INVALID_RETURN: Code = error("T0016");
pub const MISSING_RETURN: Code = error("T0017");
pub const CONSTANT_REASSIGNMENT: Code = error("T0018");
pub const NOT_A_TYPE: Code = error("T0021");
pub const MISSING_FIELD: Code = error("T0029");
pub const USED_AFTER_MOVE: Code = error("T0034");
pub const PARTIAL_MOVE: Code = error("T0035");
pub const LOCAL_ADDRESS_RETURNED: Code = error("T0036");
pub const BORROW_CONFLICT: Code = error("T0037");
pub const USED_BEFORE_SET: Code = error("T0039");
pub const DUPLICATE_FIELD: Code = error("T0040");
pub const NOT_SUPPORTED: Code = error("T0043");
pub const EVALUATION_FAILED: Code = error("T0044");
pub const UNSAFE_OPERATION: Code = error("T0045");
pub const MISSING_CASE: Code = error("T0046");
pub const UNREACHABLE_ARM: Code = error("T0047");
pub const UNREACHABLE_CODE: Code = warning("W0001");
pub const HIDDEN_MUTABLE: Code = warning("W0018");
pub const REDUNDANT_PRELUDE_IMPORT: Code = info("S0004");
pub const IMPLICIT_RETURN: Code = hint("S0008");

/// One message about the source.
#[derive(Clone, Debug)]
pub struct Diagnostic {
    pub code: Code,
    pub message: String,
    pub labels: Vec<Label>, // the first is the primary place
    pub notes: Vec<Note>,
}

/// A place in the source marked with a short message.
#[derive(Clone, Debug)]
pub struct Label {
    pub at: Origin,
    pub message: String,
}

/// A note or help line. All displayed edits move with their source.
/// Only `fixes()` may be offered as edits to the user.
#[derive(Clone, Debug)]
pub struct Note {
    kind: NoteKind,
    pub text: String,
    pub shown_edits: Vec<Fix>,
}

/// What a note line is, and how sure a help line is that its fixes make the
/// code mean what was intended; `peeper fix` applies only the sure ones.
#[derive(Clone, Debug)]
enum NoteKind {
    /// A fact about the problem, with no fixes.
    Note,
    /// Help whose fixes, if any, are sure: the compiler already read the
    /// code as if fixed, as after a missing `;`.
    Help,
    /// The replacement fits locally. It stays manual until the edited
    /// body passes the normal compiler checks.
    Candidate,
    /// Help whose fixes are one likely meaning of several, as a name that is
    /// close to an unknown one.
    Guess,
    /// Help that shows edits still to be filled in, as `/* i32 */`. They
    /// are drawn and never applied.
    Example,
}

impl Note {
    /// The edits that can be applied.
    pub fn fixes(&self) -> &[Fix] {
        match self.kind {
            NoteKind::Note | NoteKind::Example => &[],
            NoteKind::Help | NoteKind::Candidate | NoteKind::Guess => &self.shown_edits,
        }
    }

    /// Whether it carries fixes that are sure: what `peeper fix` applies, an
    /// editor prefers and the printer labels `fix`.
    pub fn has_sure_fix(&self) -> bool {
        matches!(self.kind, NoteKind::Help) && !self.shown_edits.is_empty()
    }
}

impl Diagnostic {
    pub fn new(code: Code, message: impl Into<String>) -> Diagnostic {
        Diagnostic {
            code,
            message: message.into(),
            labels: Vec::new(),
            notes: Vec::new(),
        }
    }

    /// `name` declared again at `again` in the same `place` (a module, a
    /// type or a block), in the text of `owner`, where it was first declared
    /// at `first`.
    pub fn redeclared(
        owner: impl Into<Owner>,
        name: &str,
        place: &str,
        again: Span,
        first: Span,
    ) -> Diagnostic {
        let owner = owner.into();
        Diagnostic::new(
            ALREADY_DECLARED,
            format!("`{name}` is already declared in this {place}"),
        )
        .label(owner.clone(), again, "declared again here")
        .label(owner, first, "first declared here")
    }

    /// Changing mutability is a choice for the programmer, even where `mut` is legal.
    pub fn immutable_binding(
        self,
        owner: impl Into<Owner>,
        declared: Span,
        name: &str,
        read_only_kind: Option<&str>,
    ) -> Diagnostic {
        if let Some(kind) = read_only_kind {
            return self.label(owner, declared, format!("this {kind} binding is read-only"));
        }
        let declared_in = owner.into();
        let insert = Fix::insert(declared_in.clone(), declared.start, "mut ");
        self.label(declared_in, declared, "declared without `mut` here")
            .guess(format!("make `{name}` mutable"), vec![insert])
    }

    /// `name`, a type's name, given at `span` in the text of `owner` to
    /// `what` ("a value"), which would hide the type where the name is seen.
    pub fn type_name_taken(
        owner: impl Into<Owner>,
        name: &str,
        what: &str,
        span: Span,
    ) -> Diagnostic {
        Diagnostic::new(
            ALREADY_DECLARED,
            format!("`{name}` is a type; {what} can't take its name"),
        )
        .label(owner, span, "declared here")
    }

    /// The message, then the primary place's text and each note on a line of
    /// its own, for a reader with no source drawn beside them.
    pub fn full_message(&self) -> String {
        let mut message = self.message.clone();
        if let Some(label) = self.labels.first()
            && !label.message.is_empty()
        {
            message.push('\n');
            message.push_str(&label.message);
        }
        for note in &self.notes {
            message.push_str(if matches!(note.kind, NoteKind::Note) {
                "\nnote: "
            } else {
                "\nhelp: "
            });
            message.push_str(&note.text);
        }
        message
    }

    /// The primary place first, then supporting labels in reporting order.
    pub fn label_sites(&self) -> impl DoubleEndedIterator<Item = &Origin> {
        self.labels.iter().map(|label| &label.at)
    }

    /// Whether it reports what `other` does: the same code and message at
    /// the same primary place. A function's copies each find again what
    /// its text has wrong whatever its types are.
    pub fn reports_same(&self, other: &Diagnostic) -> bool {
        self.code == other.code
            && self.message == other.message
            && self.label_sites().next() == other.label_sites().next()
    }

    /// Whether it is an error, which fails the compile.
    pub fn is_error(&self) -> bool {
        self.code.severity == Severity::Error
    }

    /// Adds the place `span` in the text of `owner`, a file or a
    /// declaration; the first place added is the primary one, each other
    /// one a hint.
    pub fn label(
        mut self,
        owner: impl Into<Owner>,
        span: Span,
        message: impl Into<String>,
    ) -> Diagnostic {
        self.labels.push(Label {
            at: Origin {
                owner: owner.into(),
                span,
            },
            message: message.into(),
        });
        self
    }

    fn with_note(mut self, kind: NoteKind, text: impl Into<String>, shown_edits: Vec<Fix>) -> Self {
        self.notes.push(Note {
            kind,
            text: text.into(),
            shown_edits,
        });
        self
    }

    pub fn note(self, text: impl Into<String>) -> Diagnostic {
        self.with_note(NoteKind::Note, text, Vec::new())
    }

    /// Adds a help line whose `fixes`, if any, are sure.
    pub fn help(self, text: impl Into<String>, fixes: Vec<Fix>) -> Diagnostic {
        self.with_note(NoteKind::Help, text, fixes)
    }

    pub fn candidate(self, text: impl Into<String>, fixes: Vec<Fix>) -> Diagnostic {
        self.with_note(NoteKind::Candidate, text, fixes)
    }

    /// Adds a help line whose `fixes` are a guess.
    pub fn guess(self, text: impl Into<String>, fixes: Vec<Fix>) -> Diagnostic {
        self.with_note(NoteKind::Guess, text, fixes)
    }

    /// Adds a help line whose `edits` are only shown.
    pub fn example(self, text: impl Into<String>, edits: Vec<Fix>) -> Diagnostic {
        self.with_note(NoteKind::Example, text, edits)
    }
}
