//! Literal targets, numbers, strings and `none`.

use bigint::Limbs;
use literal::numeric;
use mir::constant;
use model::semantic_types::{Float, Type, TypeId, Types};
use model::thir::{Expr, ExprKind};
use source::Span;

use crate::core::builder;

/// For `fn narrow(a: i8, b: u8)`, `narrow(255)` tries both widths.
/// Keep the magnitude for this token only. Floats round from the original text.
pub(super) struct Number<'a> {
    literal: numeric::Literal<'a>,
    negative: bool,
    magnitude: Option<Vec<u64>>,
}

impl<'a> Number<'a> {
    pub(super) fn new(literal: numeric::Literal<'a>, negative: bool) -> Self {
        Self {
            literal,
            negative,
            magnitude: None,
        }
    }
}

impl builder::Literal for &mut Number<'_> {
    #[inline(always)]
    fn value_at(self, target: &Type) -> Option<constant::Value> {
        let integer = match *target {
            Type::Integer(integer) => integer,
            Type::Float(float) => return float_value(&self.literal, self.negative, float),
            _ => unreachable!("a number literal's type is a number type"),
        };
        let digits = self
            .magnitude
            .get_or_insert_with(|| self.literal.integer_value());
        if !integer.fits(digits, self.negative) {
            return None;
        }
        let mut value = Limbs::new(integer.bits, digits);
        if self.negative {
            value = bigint::negate(integer.bits, &value);
        }
        Some(constant::Value::Integer(value))
    }
}

impl builder::Literal for &str {
    fn value_at(self, target: &Type) -> Option<constant::Value> {
        assert!(matches!(target, Type::Str | Type::CString));
        Some(constant::Value::Bytes(literal::value(self).into()))
    }
}

pub(super) fn float_value(
    literal: &numeric::Literal<'_>,
    negative: bool,
    float: Float,
) -> Option<constant::Value> {
    let value = match float {
        Float::F32 => literal.float_value::<f32>().map(f64::from),
        Float::F64 => literal.float_value::<f64>(),
    }?;
    Some(constant::Value::Float(
        if negative { -value } else { value }.to_bits(),
    ))
}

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
        let text = self.checker.module().ast.file.slice(span);
        self.literal(span, ty, text)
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
