//! The type supplied by context, and what can be known before it is supplied.

use arena::Id;
use model::Callee;
use model::entries::ParameterKind;
use model::semantic_types::Type;
use model::semantic_types::TypeId;
use model::thir::Expr;
use tree::ast;
use tree::operators::BinaryOp;
use tree::operators::UnaryOp;

use super::literals;
use super::operators;
use crate::Checker;
use crate::builder;
use crate::concepts::arrays::PendingArray;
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

/// A checked expression may need to wait for the context that will use it.
pub(crate) enum Target<'a> {
    Known(Expected<'a>),
    /// The enclosing access can learn its result type without a length.
    Projected(&'a mut Option<PendingArray>),
    Resolved(Callee, TypeId, Option<TypeId>),
    Unplaced {
        mixed: Option<&'a [(ParameterKind, Option<TypeId>)]>,
        accepts_type: bool,
        /// A type established without relying on the caller's control flow.
        /// It can locate even an argument whose evaluation failed.
        independent_type: &'a mut Option<TypeId>,
    },
}

impl Target<'_> {
    /// A block or `unsafe` passes on its value, but cannot supply a type.
    pub(crate) fn value_only(mut self) -> Self {
        if let Self::Unplaced { accepts_type, .. } = &mut self {
            *accepts_type = false;
        }
        self
    }
}

impl<'a> From<Expected<'a>> for Target<'a> {
    fn from(hint: Expected<'a>) -> Self {
        Self::Known(hint)
    }
}

/// Evidence available before choosing an expected type. A reference to an
/// unknown type, for example, can still become a slice by ordinary conversion.
#[derive(Clone, Copy, Debug)]
pub(crate) enum PartialType {
    TypeArgument(TypeId),
    /// Its result can locate the argument before its operands have a scope.
    Call(Callee, TypeId, Option<TypeId>),
    /// An unknown name could stand for either a type or a value.
    Unresolved(TypeId),
    /// The operator constrains the result before its operands have a scope.
    Unary(UnaryOp),
    Binary(BinaryOp),
    Typed(TypeId),
    /// An earlier error or a signature-only call prevents separate evaluation.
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
        let to = match self {
            Self::Number { .. } | Self::Struct | Self::Unary(_) | Self::Binary(_) => {
                literals::literal_target(types, to)
            }
            _ => to,
        };
        match self {
            Self::TypeArgument(_) => false,
            _ if to == TypeId::INVALID || types.identity(to).is_decided_per_copy() => true,
            Self::Call(_, signature, _) => {
                let Type::Function { result, .. } = types[signature] else {
                    unreachable!("only a resolved function can be deferred")
                };
                Self::Typed(result).fits(checker, to)
            }
            Self::Typed(ty) | Self::InCaller(ty) | Self::Unresolved(ty) => {
                ty == TypeId::INVALID || types.conversion(ty, to).1.is_implicit()
            }
            Self::Unary(_) | Self::Binary(_)
                if types.is_open(to) || matches!(types.identity(to), Type::Interface { .. }) =>
            {
                true
            }
            Self::Unary(op) => operators::unary_takes(types, op, to),
            Self::Binary(op) => operators::operator_takes(types, op, to),
            Self::None => literals::none_value(types, to).is_some(),
            Self::Struct => structs::has_fields(checker, to),
            Self::Number { .. } => self.takes_type(types.identity(to)),
        }
    }
}

impl builder::ThirBuilder<'_, '_, '_> {
    /// A provisional number can take the other operand's type. Never fold
    /// using a width that the eventual target might change.
    pub(crate) fn check_peer(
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
