//! The type supplied by context, and what can be known before it is supplied.

use arena::Id;
use model::semantic_types::Type;
use model::semantic_types::TypeId;
use model::thir::Expr;
use tree::ast;

use super::literals;
use super::operators;
use crate::Checker;
use crate::builder;
use crate::concepts::structs;

/// What context tells us before checking a value.
#[derive(Clone, Copy)]
pub(crate) enum Expected<'a> {
    Infer,
    Exact(TypeId),
    /// At least two viable types, all known. Never pick one to infer a type.
    Candidates(&'a [TypeId]),
    Unknown,
}

impl Expected<'_> {
    pub(super) fn target(self) -> Option<TypeId> {
        match self {
            Self::Infer => None,
            Self::Exact(ty) => Some(ty),
            Self::Candidates(_) | Self::Unknown => Some(TypeId::INVALID),
        }
    }
}

impl From<Option<TypeId>> for Expected<'_> {
    fn from(target: Option<TypeId>) -> Self {
        target.map_or(Self::Infer, Self::Exact)
    }
}

/// Evidence available before choosing an expected type. A reference to an
/// unknown type, for example, can still become a slice by ordinary conversion.
#[derive(Clone, Copy, Debug)]
pub(crate) enum PartialType {
    Typed(TypeId),
    /// Its operands may leave the caller, so it cannot be evaluated separately.
    InCaller(TypeId),
    Number {
        integer: bool,
        float: bool,
    },
    None,
    Struct,
}

impl PartialType {
    pub(crate) fn fits(self, checker: &Checker<'_, '_>, to: TypeId) -> bool {
        let types = &checker.tables.types;
        if to == TypeId::INVALID || types.identity(to).is_decided_per_copy() {
            return true;
        }
        match self {
            Self::Typed(ty) | Self::InCaller(ty) => {
                ty == TypeId::INVALID || types.conversion(ty, to).1.is_implicit()
            }
            Self::None => literals::none_value(types, to).is_some(),
            Self::Struct => structs::has_fields(checker, literals::literal_target(types, to)),
            Self::Number { .. } => {
                let target = types.identity(literals::literal_target(types, to));
                target.is_decided_per_copy() || self.takes_type(target)
            }
        }
    }
}

impl builder::ThirBuilder<'_, '_, '_> {
    /// A provisional number can take the other operand's type. Never fold
    /// using a width that the eventual target might change.
    pub(super) fn check_peer(
        &mut self,
        first: Id<ast::Expr>,
        ty: TypeId,
        other: Id<ast::Expr>,
        checked: Expr,
    ) -> (Expr, TypeId) {
        let found = checked.ty;
        if found == TypeId::INVALID || found == ty {
            return (checked, ty);
        }
        let types = &self.checker.tables.types;
        let tree = &self.checker.module().ast;
        let takes = |written, current, target| {
            matches!(current, TypeId::I32 | TypeId::F64)
                && operators::leading_number(tree, written)
                    .is_some_and(|number| number.fits(self.checker, target))
        };
        if takes(other, found, ty) {
            let value = self.body.add(checked, tree.exprs.span(other));
            return (self.failed_expr(ty, &[value.into()]), ty);
        }
        if takes(first, ty, found) {
            return (checked, found);
        }
        match (types.identity(ty), types.identity(found)) {
            (Type::Integer(_), Type::Integer(_)) | (Type::Float(_), Type::Float(_)) => {}
            _ => return (checked, ty),
        }
        match self.convert_implicitly(checked, tree.exprs.span(other), ty) {
            Ok(value) => (value, ty),
            Err((value, _)) if PartialType::Typed(ty).fits(self.checker, found) => (value, found),
            Err((value, _)) => (value, TypeId::INVALID), // a wider type may hold both
        }
    }
}
