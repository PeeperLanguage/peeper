//! Names indexed across a program and details for a single cursor query.

use crate::semantic_types::TypeId;
use crate::thir::{BindingSite, Local, Symbol};
use ids::{DeclarationCopy, DefId};
use source::Span;

/// What the checker found at a span in a module. Collected only for an
/// editor query.
#[derive(Clone, Copy, Debug)]
pub struct Fact {
    pub span: Span,
    pub kind: FactKind,
}

#[derive(Clone, Copy, Debug)]
pub enum FactKind {
    /// A name, where it is declared or used: what it stands for; never an
    /// enum case, which is a `Member` (`FactKind::named`).
    Name(Symbol),
    /// A number or string literal: the type it got.
    Literal(TypeId),
    /// A qualified path's explicit owner, including its type arguments.
    PathType(TypeId),
    /// A tuple's part where it is read, the `0` of `t.0`: the tuple's type
    /// and the part's place in it. No declaration names it, so it is no name.
    Part { tuple: TypeId, place: u32 },
    /// The name after a `.`, written or missing, or a field's name in a
    /// struct literal or pattern: the type it is a member of, the value's
    /// before the `.` as written, not yet reached through a reference.
    /// Completion offers its members after a `.`, and hover shows a field
    /// in that type; no name.
    MemberOf(TypeId),
    /// The type matched by `_` or a pattern whose shape fits the value.
    /// Hover can show what `...` leaves out even if one field name is wrong.
    Matched(TypeId),
    /// The parameter receiving `a...`. An interface method has no standalone function.
    SpreadArgument {
        function: Option<DefId>,
        parameter: TypeId,
    },
    /// The operand as written in `[(0..3)...]` and its checked type.
    SpreadEntry { values: Span, ty: TypeId },
    /// The name of a function with type or `const` parameters, where it is
    /// called. The arguments and signature keep the caller's aliases.
    Copy {
        function: DeclarationCopy,
        ty: TypeId,
    },
    /// A field of a struct, a method of an interface or a case of an enum,
    /// where it is declared or used: the type declaration `owner`, and its
    /// place among the fields, methods or cases.
    Member { owner: DefId, place: u32 },
    /// A parameter that is not `const`, where it is declared, with or
    /// without a body: its type in the function's signature, invalid after
    /// an error, and whether it is written `mut`. A body may reject the name.
    Parameter { ty: TypeId, mutable: bool },
    /// A name accepted in its scope. The same span may also use a field.
    Binding { local: Local, site: BindingSite },
    /// A parameter used in the signature's constraints or the body.
    BoundParameter(Local),
}

impl FactKind {
    /// In `pair.0`, `pair` is a name. Hover on `0` needs the first part's type.
    pub fn is_name(self) -> bool {
        match self {
            Self::Name(_)
            | Self::Copy { .. }
            | Self::Member { .. }
            | Self::Parameter { .. }
            | Self::Binding { .. }
            | Self::BoundParameter(_) => true,
            Self::Literal(_)
            | Self::PathType(_)
            | Self::Part { .. }
            | Self::MemberOf(_)
            | Self::SpreadArgument { .. }
            | Self::SpreadEntry { .. }
            | Self::Matched(_) => false,
        }
    }

    /// The fact of a name that stands for `symbol`: a case is a member of
    /// its enum, as a field is of its struct.
    pub fn named(symbol: Symbol) -> FactKind {
        match symbol {
            Symbol::Case { owner, place } => FactKind::Member { owner, place },
            symbol => FactKind::Name(symbol),
        }
    }
}
