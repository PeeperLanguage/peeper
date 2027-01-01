//! Semantic information emitted during checking. The observer owns what
//! survives a check, including how a retry replaces earlier results.

use arena::{Id, List};
use ids::{ConstArguments, DeclarationCopy, DefId, ModuleId};
use model::program::Module;
use model::semantic_types;
use model::semantic_types::TypeId;
use model::thir::{BindingSite, Body, Expr, ExprKind, Local, Symbol};
use source::Span;
use tree::ast;

use crate::core::builder::ThirBuilder;
use crate::core::expression::entries::EntryTarget;
use crate::core::stack::Frame;
use crate::{Checker, Checking};

/// The driver keeps the selected consumer alongside the results it describes.
/// A plain compile stores `()` and visits no observer.
pub trait Observations: Default {
    fn begin_check(&mut self, modules: usize) -> Option<&mut dyn Observer>;
}

impl Observations for () {
    fn begin_check(&mut self, _: usize) -> Option<&mut dyn Observer> {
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
pub enum Observation<'a> {
    Source(Fact),
    RejectedMember(u32),
    Incomplete(Span, IncompleteType),
    /// Intern the caller's aliases only if the recorded name matches.
    Call {
        name_end: u32,
        function: DeclarationCopy,
        signature: &'a mut dyn FnMut() -> Option<TypeId>,
    },
    DeclarationBody(&'a mut Body),
}

pub trait Observer {
    fn record(&mut self, by: Checking, observation: Observation<'_>);
    fn discard(&mut self, by: Checking);

    // Cursor queries can request the receiver and recover an invalid annotation.
    fn wants_receiver(&self, _by: Checking, _value_end: u32, _field: Span) -> bool {
        false
    }

    fn incomplete_type(&self, _by: Checking, _span: Span) -> Option<IncompleteType> {
        None
    }

    // Only a program index carries facts between compiles.
    fn restore(&mut self, _modules: &[Module], _by: Checking, _relocate: &dyn Fn(&mut Span)) {}
    fn finish_module(&mut self, _module: ModuleId) {}
    fn finish(&mut self) {}
}

/// `i: &I` can still name members of `I` when a broken method prevents a layout.
/// This is never a checked value type.
#[derive(Clone, Copy)]
pub struct IncompleteType {
    owner: DeclarationCopy,
    borrow: Option<bool>,
}

/// What the place before a dot can supply. Flow still checks live loans and moves.
#[derive(Clone, Copy, Debug)]
pub struct Receiver {
    pub ty: TypeId,
    pub field_owner: TypeId,
    pub method_owner: TypeId,
    pub(crate) writable: bool,
    pub(crate) indirect: bool,
}

impl Receiver {
    /// `type V &I` can pass itself to its own methods, but only lend `I`.
    pub fn permits(self, types: &semantic_types::Types, target: TypeId, parameter: TypeId) -> bool {
        let through_pointer = target != self.ty;
        match types.identity(parameter).borrows() {
            Some(true) if through_pointer => {
                types[self.ty].writes_through() && (!self.indirect || self.writable)
            }
            Some(true) => self.writable,
            Some(false) => true,
            None => !(self.indirect || through_pointer) || types.is_copy(target),
        }
    }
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

impl FactKind {
    /// The fact of a name that stands for `symbol`: a case is a member of
    /// its enum, as a field is of its struct.
    pub fn named(symbol: Symbol) -> FactKind {
        match symbol {
            Symbol::Case { owner, place } => FactKind::Member { owner, place },
            symbol => FactKind::Name(symbol),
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
    /// Only completion may use the declared owner of an invalid variable.
    pub(crate) fn record_member_owner(&mut self, field: Span, value: Id<Expr>) {
        let Some((observer, frame)) = self.checker.observed_frame() else {
            return;
        };
        if !observer.wants_receiver(frame.result, self.body.exprs.span(value).end, field) {
            return;
        }
        let expr = &self.body.exprs[value];
        let mut ty = expr.ty;
        if ty == TypeId::INVALID
            && let ExprKind::Variable(id) = expr.kind
            && let Some(incomplete) =
                observer.incomplete_type(frame.result, self.body.variables.span(id))
        {
            let DeclarationCopy {
                definition,
                arguments,
            } = incomplete.owner;
            ty = self.checker.tables.types.named(definition, arguments);
            if let Some(mutable) = incomplete.borrow {
                ty = self.checker.reference_type(mutable, ty);
            }
        }
        let receiver = self.member_receiver(value, ty);
        self.checker.record(field, FactKind::Receiver(receiver));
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
            if let Some(binding) = self.local_binding(tree.file.slice(span)) {
                self.checker
                    .record(span, FactKind::BoundParameter(binding.local));
            }
        }
    }
}

impl Checker<'_, '_> {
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
                let symbol = Symbol::TypeArgument { ty, declared };
                self.record(declared, FactKind::Name(symbol));
            }
        }
    }

    /// Publish the source check only. A copy can see the same text again.
    fn observed_frame(&mut self) -> Option<(&mut (dyn Observer + '_), &Frame)> {
        let observer = self.services.observer()?;
        let frame = self
            .tables
            .stack
            .last()
            .filter(|frame| frame.is_original())?;
        Some((observer, frame))
    }

    pub(crate) fn record(&mut self, span: Span, kind: FactKind) {
        if let Some((observer, frame)) = self.observed_frame() {
            // Parameter locals belong to the body. Their constraints have a separate scope.
            if matches!(
                kind,
                FactKind::Binding {
                    site: BindingSite::Parameter,
                    ..
                }
            ) && !matches!(frame.result, Checking::Body(_))
            {
                return;
            }
            observer.record(frame.result, Observation::Source(Fact { span, kind }));
        }
    }

    /// Unlike source names, a failed field type can depend on the exact copy.
    pub(crate) fn record_rejected_member(&mut self, place: usize) {
        let by = self.frame().result;
        if let Some(observer) = self.services.observer() {
            observer.record(by, Observation::RejectedMember(place as u32));
        }
    }

    pub(crate) fn record_incomplete_type(&mut self, span: Span, owner: DeclarationCopy) {
        if let Some((observer, frame)) = self.observed_frame() {
            let ty = IncompleteType {
                owner,
                borrow: None,
            };
            observer.record(frame.result, Observation::Incomplete(span, ty));
        }
    }

    /// In `i: &api::I`, only the exact annotation can supply the owner of `i.`.
    /// A name inside `?I` or a generic argument belongs to a different value.
    pub(crate) fn record_incomplete_binding(&mut self, name: Span, written: Id<ast::Type>) {
        let tree = &self.module().ast;
        let (borrow, target) = match tree.types[written] {
            ast::Type::Reference { mutable, target } => (Some(mutable), target),
            _ => (None, written),
        };
        if let Some((observer, frame)) = self.observed_frame()
            && let Some(ty) = observer.incomplete_type(frame.result, tree.types.span(target))
        {
            observer.record(
                frame.result,
                Observation::Incomplete(name, IncompleteType { borrow, ..ty }),
            );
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
                Observation::Call {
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
            observer.record(frame.result, Observation::DeclarationBody(&mut body));
        }
    }
}
