//! Literal targets, strings and `none`.

use mir::constant;
use model::editor_facts::FactKind;
use model::semantic_types::Type;
use model::semantic_types::TypeId;
use model::semantic_types::Types;
use model::thir::Expr;
use model::thir::ExprKind;
use source::Span;

use crate::builder;

/// A literal can fill nested optionals and takes a distinct type's storage
/// type. Converting that value to the distinct type still requires a cast.
pub(super) fn literal_target(types: &Types, mut ty: TypeId) -> TypeId {
    loop {
        let owner = types.identity(ty);
        let Type::Optional { value } = *owner else {
            return owner.underlying().unwrap_or(ty);
        };
        ty = value;
    }
}

pub(super) fn none_value(types: &Types, ty: TypeId) -> Option<Expr> {
    let kind = match types.identity(ty) {
        Type::RawPointer { .. } => ExprKind::Constant(constant::Value::Null),
        Type::Optional { .. } => ExprKind::Variant {
            case: model::layout::OPTIONAL_NONE,
            payload: None,
        },
        target if target.is_decided_per_copy() => ExprKind::Undecided,
        _ => return None,
    };
    Some(Expr { ty, kind })
}

impl builder::ThirBuilder<'_, '_, '_> {
    /// In `let p: T = (none, 1)`, the parts have targets, but only a copy
    /// can name them. Inferring them now would reject `none` or fix a width.
    pub(crate) fn unknown_part(&self, expected: Option<TypeId>) -> Option<TypeId> {
        match &self.checker.tables.types[expected?] {
            Type::Invalid => Some(TypeId::INVALID),
            ty if ty.is_decided_per_copy() => Some(TypeId::UNDECIDED),
            _ => None,
        }
    }

    /// The string literal at `span`, a `&str` or with its `c` a `&cstr` (`ty`):
    /// its bytes.
    pub(crate) fn string_literal(&mut self, span: Span, ty: TypeId) -> Expr {
        self.checker.record(span, FactKind::Literal(ty));
        let bytes = literal::value(self.checker.module().ast.file.slice(span));
        Expr {
            ty,
            kind: ExprKind::Constant(constant::Value::Bytes(bytes.into())),
        }
    }

    pub(crate) fn check_none(&mut self, span: Span, expected: Option<TypeId>) -> Expr {
        match expected {
            Some(TypeId::INVALID) => Expr::INVALID,
            Some(ty) => {
                if let Some(value) = none_value(&self.checker.tables.types, ty) {
                    return value;
                }
                let message = format!(
                    "mismatched types: expected `{}`, found `none`",
                    self.checker.type_text(ty)
                );
                self.checker
                    .error(diagnostics::TYPE_MISMATCH, message, span);
                Expr::INVALID
            }
            None => {
                let message =
                    "`none` needs its type from where it is used: write `let p: ?T = none`";
                self.checker.error(diagnostics::MISSING_TYPE, message, span);
                Expr::INVALID
            }
        }
    }
}
