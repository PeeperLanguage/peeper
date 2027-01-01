//! Semantic information emitted during checking. The observer owns what
//! survives a check, including how a retry replaces earlier results.

pub mod recovery;

use arena::{Id, List};
use ids::{ConstArguments, DeclarationCopy, DefId, ModuleId};
use model::program::Module;
use model::semantic_types;
use model::semantic_types::TypeId;
use model::thir::{BindingSite, Body, Expr, Local, Symbol};
use source::Span;
use tree::ast;

use self::recovery::Recovery;
use crate::core::builder::{Declared, ThirBuilder};
use crate::core::expression::entries::EntryTarget;
use crate::core::stack::Frame;
use crate::{Checker, Checking, Receiver};

/// The driver keeps the selected consumer alongside the results it describes.
/// A plain compile stores `()` and visits no observer.
pub trait Observations: Default {
    fn begin_check(&mut self, modules: usize) -> Option<&mut dyn Sink>;
}

impl Observations for () {
    fn begin_check(&mut self, _: usize) -> Option<&mut dyn Sink> {
        None
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Fact {
    pub span: Span,
    pub kind: FactKind,
}

impl Fact {
    /// In `pair.0`, `pair` is a name. Hover on `0` needs the first part's type.
    pub fn is_name(&self) -> bool {
        match self.kind {
            FactKind::Name(_)
            | FactKind::Copy { .. }
            | FactKind::Member { .. }
            | FactKind::Parameter { .. }
            | FactKind::Binding { .. }
            | FactKind::BoundParameter(_) => true,
            FactKind::Literal(_)
            | FactKind::PathType(_)
            | FactKind::Part { .. }
            | FactKind::MemberOf(_)
            | FactKind::Receiver(_)
            | FactKind::SpreadArgument { .. }
            | FactKind::SpreadEntry { .. }
            | FactKind::Matched(_) => false,
        }
    }
}

/// A source fact can survive an edit. The other answers are useful only
/// while checking a particular expression or declaration.
pub enum Event<'a> {
    Source(Fact),
    RejectedMember(u32),
    /// Intern the caller's aliases only if the recorded name matches.
    Call {
        name_end: u32,
        function: DeclarationCopy,
        signature: &'a mut dyn FnMut() -> Option<TypeId>,
    },
    DeclarationBody(&'a mut Body),
}

/// Each consumer explicitly opts into cursor recovery or program reuse.
pub trait Sink {
    fn record(&mut self, by: Checking, event: Event<'_>);
    fn discard(&mut self, by: Checking);
    fn recovery(&mut self) -> Option<&mut Recovery>;
    fn program(&mut self) -> Option<&mut dyn ProgramLifecycle>;
}

/// Only a program index carries facts between compiles.
pub trait ProgramLifecycle {
    fn restore(&mut self, modules: &[Module], by: Checking, relocate: &dyn Fn(&mut Span));
    fn finish_module(&mut self, module: ModuleId);
    fn finish(&mut self);
}

#[derive(Clone, Copy, Debug)]
pub enum FactKind {
    /// A name at its declaration or use. Enum cases are members.
    Name(Symbol),
    /// A number or string literal: the type it got.
    Literal(TypeId),
    /// A qualified path's explicit owner, including its type arguments.
    PathType(TypeId),
    /// A tuple's part where it is read, the `0` of `t.0`: the tuple's type
    /// and the part's place in it. No declaration names it, so it is no name.
    Part { tuple: TypeId, place: u32 },
    /// A field name in a struct literal or pattern has no receiver expression.
    MemberOf(TypeId),
    /// The value before a dot, recorded at the following name even when missing.
    Receiver(Receiver),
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

impl From<Symbol> for FactKind {
    /// The fact of a name that stands for `symbol`: a case is a member of
    /// its enum, as a field is of its struct.
    fn from(symbol: Symbol) -> Self {
        match symbol {
            Symbol::Case { owner, place } => FactKind::Member { owner, place },
            symbol => FactKind::Name(symbol),
        }
    }
}

impl Declared {
    /// Parameter uses in `where` and the body share a declaration. Block
    /// locals with the same slot in those two scopes are unrelated.
    pub(crate) fn use_fact(&self) -> FactKind {
        match self.site {
            BindingSite::Parameter => FactKind::BoundParameter(self.local),
            BindingSite::Block => Symbol::Local(self.local).into(),
        }
    }
}

impl EntryTarget {
    /// In `[((xs))...]` keep the written operand. In `sum(xs...)` the
    /// parameter is known even when the argument has the wrong type.
    pub(crate) fn record_spread(
        &self,
        checker: &mut Checker<'_, '_>,
        entry: Span,
        written: Span,
        ty: TypeId,
    ) {
        let fact = match *self {
            Self::Array { .. } => FactKind::SpreadEntry {
                values: written,
                ty,
            },
            Self::Variadic {
                parameter,
                function,
                ..
            } => FactKind::SpreadArgument {
                function,
                parameter,
            },
        };
        checker.record(entry, fact);
    }
}

impl ThirBuilder<'_, '_, '_> {
    /// Hover on `_` or `...` needs the type even when no name was bound.
    pub(super) fn record_matched(&mut self, pattern: Span, value: Id<Expr>) {
        let ty = self.body.exprs[value].ty;
        self.checker.record(pattern, FactKind::Matched(ty));
    }

    /// The `where` check has separate locals. Names after `in` refer to
    /// the parameters accepted in the body.
    pub(crate) fn record_origins(&mut self, origins: List<ast::Name>) {
        if origins.is_empty() || self.checker.observed_frame().is_none() {
            return;
        }
        let tree = &self.checker.module().ast;
        for origin in tree.children.lists.items(origins) {
            let span = tree.children.names.span(origin);
            self.local_at(tree.file.slice(span), span);
        }
    }
}

impl Checker<'_, '_> {
    /// Unlike a named field, `pair.0` has no declaration to rename.
    pub(super) fn part_at(&mut self, tuple: TypeId, place: usize, span: Span) {
        self.record(
            span,
            FactKind::Part {
                tuple,
                place: place as u32,
            },
        );
    }

    /// A declaration and a use identify the same member by its position.
    pub(super) fn member_at(&mut self, owner: DefId, place: usize, span: Span) {
        self.record(
            span,
            FactKind::Member {
                owner,
                place: place as u32,
            },
        );
    }

    /// A signature names its parameters even without a body or if binding fails.
    pub(crate) fn record_parameter(&mut self, parameter: ast::Param, ty: TypeId) {
        let Some(name) = parameter.name else { return };
        self.record_annotation(name.span, parameter.ty, ty);
        self.record(
            name.span,
            FactKind::Parameter {
                ty,
                mutable: parameter.mutable,
            },
        );
    }

    /// A type parameter's declaration means what its uses do (`resolve_global`).
    pub(crate) fn record_type_parameters(&mut self, parameters: &[Option<Span>]) {
        if parameters.is_empty() {
            return;
        }
        let Some((_, frame)) = self.observed_frame() else {
            return;
        };
        let arguments = frame.source.arguments;
        for (place, &declared) in parameters.iter().enumerate() {
            if let Some(declared) = declared
                && let semantic_types::ConstArgument::Type(ty) =
                    self.tables.types.arguments(arguments)[place]
            {
                self.record(declared, Symbol::TypeArgument { ty, declared });
            }
        }
    }

    /// Publish the source check only. A copy can see the same text again.
    fn observed_frame(&mut self) -> Option<(&mut (dyn Sink + '_), &Frame)> {
        let observer = self.services.observer()?;
        let frame = self
            .tables
            .stack
            .last()
            .filter(|frame| frame.is_original())?;
        Some((observer, frame))
    }

    pub(crate) fn record(&mut self, span: Span, fact: impl Into<FactKind>) {
        let Some((observer, frame)) = self.observed_frame() else {
            return;
        };
        let kind = fact.into();
        match kind {
            // Parameter locals belong to the body. Their constraints have a separate scope.
            FactKind::Binding {
                site: BindingSite::Parameter,
                ..
            } if !matches!(frame.result, Checking::Body(_)) => {}
            // An explicit path can identify its owner even if layout later fails.
            FactKind::PathType(TypeId::INVALID) => {}
            _ => observer.record(frame.result, Event::Source(Fact { span, kind })),
        }
    }

    /// Unlike source names, a failed field type can depend on the exact copy.
    pub(crate) fn record_rejected_member(&mut self, place: usize) {
        let by = self.frame().result;
        if let Some(observer) = self.services.observer() {
            observer.record(by, Event::RejectedMember(place as u32));
        }
    }

    /// The call's name belongs to the caller, even while checking a copy.
    pub(crate) fn record_copy(
        &mut self,
        name_end: u32,
        copy: DeclarationCopy,
        signature: TypeId,
        named: Option<&semantic_types::Type>,
    ) {
        let frame = self.frame();
        if frame.source.arguments != ConstArguments::NONE {
            return;
        }
        let by = frame.result;
        if let Some(observer) = self.services.observer() {
            let types = &mut self.tables.types;
            observer.record(
                by,
                Event::Call {
                    name_end,
                    function: copy,
                    signature: &mut || {
                        types.function_signature(signature)?;
                        Some(named.map_or(signature, |ty| types.intern(ty.clone())))
                    },
                },
            );
        }
    }

    pub(crate) fn record_declaration_body(&mut self, mut body: Body) {
        if let Some((observer, frame)) = self.observed_frame() {
            observer.record(frame.result, Event::DeclarationBody(&mut body));
        }
    }
}
