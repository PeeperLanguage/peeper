//! A cursor can use the declared owner of an invalid value to suggest members.
//! This evidence never supplies a checked type or changes a diagnostic.

use arena::Id;
use ids::{DeclarationCopy, ModuleId};
use model::semantic_types::TypeId;
use model::thir::{Expr, ExprKind};
use rustc_hash::FxHashMap;
use source::Span;
use tree::ast;

use super::FactKind;
use crate::core::builder::ThirBuilder;
use crate::core::expression::places::Pointee;
use crate::{Checker, Checking};

/// The editor owns this for one query. Only the checker interprets the annotations.
pub struct Recovery {
    module: ModuleId,
    offset: u32,
    incomplete: FxHashMap<(Checking, Span), IncompleteType>,
}

#[derive(Clone, Copy)]
struct IncompleteType {
    owner: DeclarationCopy,
    borrow: Option<bool>,
}

impl Recovery {
    pub fn new(module: ModuleId, offset: u32) -> Self {
        Recovery {
            module,
            offset,
            incomplete: FxHashMap::default(),
        }
    }

    pub fn includes(&self, by: Checking) -> bool {
        by.definition().module == self.module
    }

    pub fn discard(&mut self, by: Checking) {
        self.incomplete.retain(|&(owner, _), _| owner != by);
    }

    fn at_field(&self, value_end: u32, field: Span) -> bool {
        // An unfinished `x.  ` has an empty name immediately after the dot.
        value_end <= self.offset && (self.offset <= field.end || field.start == field.end)
    }

    fn lookup(&self, by: Checking, span: Span) -> Option<IncompleteType> {
        // Parameters are declared in the signature and used in the body.
        self.incomplete
            .get(&(by, span))
            .or_else(|| match by {
                Checking::Body(copy) => self.incomplete.get(&(Checking::Declaration(copy), span)),
                Checking::Declaration(_) => None,
            })
            .copied()
    }
}

impl Checker<'_, '_> {
    fn recovery(&mut self) -> Option<(&mut Recovery, Checking)> {
        let (sink, frame) = self.observed_frame()?;
        let recovery = sink.recovery()?;
        recovery
            .includes(frame.result)
            .then_some((recovery, frame.result))
    }

    pub(crate) fn record_type_use(&mut self, span: Span, owner: DeclarationCopy, ty: TypeId) {
        if ty == TypeId::INVALID
            && let Some((recovery, by)) = self.recovery()
        {
            recovery.incomplete.insert(
                (by, span),
                IncompleteType {
                    owner,
                    borrow: None,
                },
            );
        }
    }

    /// In `i: &api::I`, only the exact annotation can supply the owner of `i.`.
    /// A name inside `?I` or a generic argument belongs to a different value.
    pub(crate) fn record_annotation(
        &mut self,
        name: Span,
        written: Id<ast::Type>,
        checked: TypeId,
    ) {
        if checked != TypeId::INVALID {
            return;
        }
        let tree = &self.module().ast;
        let Some((recovery, by)) = self.recovery() else {
            return;
        };
        let (borrow, target) = match tree.types[written] {
            ast::Type::Reference { mutable, target } => (Some(mutable), target),
            _ => (None, written),
        };
        if let Some(ty) = recovery.lookup(by, tree.types.span(target)) {
            recovery
                .incomplete
                .insert((by, name), IncompleteType { borrow, ..ty });
        }
    }
}

impl ThirBuilder<'_, '_, '_> {
    pub(crate) fn record_receiver(
        &mut self,
        field: Span,
        value: Id<Expr>,
        target: Option<Pointee>,
        selected: Option<(TypeId, bool)>,
    ) {
        let Some(ty) = self.receiver_type_at(field, value) else {
            return;
        };
        // A recovered annotation describes a different type from the failed expression.
        let selected = selected.filter(|_| ty == self.body.exprs[value].ty);
        let receiver = self.member_receiver(value, ty, target, selected);
        self.checker.record(field, FactKind::Receiver(receiver));
    }

    /// Only completion may use the declared owner of an invalid variable.
    fn receiver_type_at(&mut self, field: Span, value: Id<Expr>) -> Option<TypeId> {
        let (recovery, by) = self.checker.recovery()?;
        if !recovery.at_field(self.body.exprs.span(value).end, field) {
            return None;
        }
        let expr = &self.body.exprs[value];
        let mut ty = expr.ty;
        if ty == TypeId::INVALID
            && let ExprKind::Variable(id) = expr.kind
            && let Some(incomplete) = recovery.lookup(by, self.body.variables.span(id))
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
        Some(ty)
    }
}

#[cfg(test)]
mod tests {
    use ids::{ConstArguments, DefId};

    use super::*;

    #[test]
    fn retry_discards_only_the_annotations_from_that_check() {
        let module = ModuleId::from_index(0);
        let owner = DeclarationCopy {
            definition: DefId { module, index: 0 },
            arguments: ConstArguments::NONE,
        };
        let declaration = Checking::Declaration(owner);
        let body = Checking::Body(owner);
        let parameter = Span::new(1, 2);
        let local = Span::new(5, 6);
        let mut recovery = Recovery::new(module, 8);
        let ty = IncompleteType {
            owner,
            borrow: None,
        };
        recovery.incomplete.insert((declaration, parameter), ty);
        recovery.incomplete.insert((body, local), ty);
        assert!(recovery.lookup(declaration, local).is_none());

        recovery.discard(body);
        assert!(recovery.lookup(body, parameter).is_some());
        assert!(recovery.lookup(body, local).is_none());

        recovery.incomplete.insert((body, local), ty);
        recovery.discard(declaration);
        assert!(recovery.lookup(body, parameter).is_none());
        assert!(recovery.lookup(body, local).is_some());
    }
}
