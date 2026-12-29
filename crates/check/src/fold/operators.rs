//! What each operator gives on constant values.
//!
//! Integers have any width from 1 to 2^23 bits. Arithmetic wraps to the width,
//! as the language's fixtures expect (`127i8 + 1i8 == -128i8`); division rounds
//! toward zero and `MIN / -1` is `MIN`, as the runtime defines it. Division by
//! zero and out-of-range shifts trap at run time, so they have no value here.
//!
//! Floats follow IEEE 754 in their own precision, as LLVM's `fadd`, `fsub`,
//! `fmul`, `fdiv` and `frem` do: an `f32` operation computes in `f32`.
//! Division by zero gives an infinity. `==` is true only for ordered equal
//! values and `!=` is its negation (`fcmp oeq` and `une`); `<` and the others
//! are false when either side is NaN. Which NaN an operation gives is not
//! specified, as in LLVM.

use std::borrow::Borrow;
use std::borrow::Cow;

use arena::Arena;
use bigint::Limbs;
use mir::Class;
use mir::IntegerOp;
use mir::constant;
use model::arithmetic;
use model::semantic_types::Integer;
use model::semantic_types::Type;
use model::semantic_types::TypeId;
use model::semantic_types::Types;
use model::thir::Expr;
use model::thir::ExprKind;
use rustc_hash::FxHashMap;
use tree::operators::BinaryOp;
use tree::operators::UnaryOp;

use eval::operations;
use eval::operations::RegisterValue;

use super::conversions::exact_integer;

/// Intermediate results may differ by width even when the answer agrees, as in
/// `(2 << 7) & 1` at u8 and u64. Only fold checked operations with an unsettled width.
pub(crate) fn integer_at(
    types: &Types,
    exprs: &Arena<Expr>,
    expr: &Expr,
    ty: TypeId,
    divisors: &mut FxHashMap<(usize, TypeId), Option<constant::Value>>,
) -> Option<constant::Value> {
    let target = &types[ty];
    if let ExprKind::Constant(value) = &expr.kind {
        return exact_integer(value, &types[expr.ty], target);
    }
    if expr.ty != TypeId::UNDECIDED {
        return None;
    }
    source::grow_stack(|| match expr.kind {
        ExprKind::Convert(value) if types.conversion(exprs[value].ty, ty).1.is_implicit() => {
            integer_at(types, exprs, &exprs[value], ty, divisors)
        }
        ExprKind::Unary { op, value } => {
            let operand = integer_at(types, exprs, &exprs[value], ty, divisors)?;
            Some(unary(op, target, &operand))
        }
        ExprKind::Binary { op, left, right } => {
            let left = integer_at(types, exprs, &exprs[left], ty, divisors)?;
            let rhs = &exprs[right];
            let right_type = if op.shifts() { rhs.ty } else { ty };
            let right = if op.can_trap() && !op.shifts() && rhs.ty == TypeId::UNDECIDED {
                let key = (right.index(), ty);
                if let Some(value) = divisors.get(&key) {
                    value.clone()?
                } else {
                    let value = integer_at(types, exprs, rhs, ty, divisors);
                    divisors.insert(key, value.clone());
                    value?
                }
            } else {
                integer_at(types, exprs, rhs, right_type, divisors)?
            };
            binary(op, target, &left, &types[right_type], &right).ok()
        }
        _ => None,
    })
}

/// `left op right`. Both operands have one type, except that a shift count
/// has its own integer type (`value << count`). Check only gives an operator
/// operands it accepts. `Err` is what a program that traps here is told.
pub fn binary(
    op: BinaryOp,
    left_type: &Type,
    left: &constant::Value,
    right_type: &Type,
    right: &constant::Value,
) -> Result<constant::Value, String> {
    debug_assert!(
        op.shifts() || left_type == right_type,
        "check gives `{op:?}` operands of one type"
    );
    let count;
    let (class, bits, left, right) = match (left_type, left, right_type, right) {
        (
            &Type::Integer(integer),
            constant::Value::Integer(left),
            &Type::Integer(right_type),
            constant::Value::Integer(right),
        ) => {
            let right = if op.shifts() {
                count = shift_count(integer, right_type, right);
                &count
            } else {
                right
            };
            let register = |limbs| RegisterValue::of_limbs(integer.bits, Cow::Borrowed(limbs));
            let class = Class::integer(integer.bits);
            (class, integer.bits, register(left), register(right))
        }
        (&Type::Float(float), &constant::Value::Float(left), _, &constant::Value::Float(right)) => {
            let class = float.class();
            let register =
                |bits| RegisterValue::Narrow(operations::float_bits(class, f64::from_bits(bits)));
            (class, class.bits(), register(left), register(right))
        }
        (Type::Bool, constant::Value::Bool(left), Type::Bool, constant::Value::Bool(right)) => {
            return Ok(constant::Value::Bool(match op {
                _ if let Some(stop) = op.short_circuit_value() => {
                    if *left == stop {
                        stop
                    } else {
                        *right
                    }
                }
                BinaryOp::EqualTo => left == right,
                BinaryOp::NotEqualTo => left != right,
                _ => unreachable!("check gives `{op:?}` no bool operands"),
            }));
        }
        // The only constant pointer is `none`.
        (Type::RawPointer { .. }, constant::Value::Null, _, constant::Value::Null) => {
            return Ok(constant::Value::Bool(op == BinaryOp::EqualTo));
        }
        _ => {
            unreachable!("check gives `{op:?}` operands of types {left_type:?} and {right_type:?}")
        }
    };
    Ok(match arithmetic::binary_operation(op, left_type) {
        arithmetic::BinaryOperation::Integer(operation) => {
            integer_value(bits, &operations::integer(operation, bits, &left, &right)?)
        }
        arithmetic::BinaryOperation::Float(operation) => {
            let value = operations::float(operation, class, left.narrow(), right.narrow());
            constant::Value::Float(operations::float_value(class, value).to_bits())
        }
        arithmetic::BinaryOperation::Compare {
            comparison,
            swapped,
        } => {
            let (left, right) = if swapped {
                (right, left)
            } else {
                (left, right)
            };
            constant::Value::Bool(operations::compare(comparison, class, bits, &left, &right))
        }
    })
}

/// `op value`, where the operand has the type `operand_type`; what
/// lowering's instructions for it compute, except that a NaN's sign is
/// flipped too (a float's `Negate`).
pub fn unary(op: UnaryOp, operand_type: &Type, value: &constant::Value) -> constant::Value {
    match (op, operand_type, value) {
        (UnaryOp::LogicalNot, Type::Bool, constant::Value::Bool(value)) => {
            constant::Value::Bool(!value)
        }
        (UnaryOp::Negate, &Type::Integer(integer), constant::Value::Integer(value)) => {
            let zero = Limbs::new(integer.bits, &[]);
            integer_unary(IntegerOp::Subtract, integer, &zero, value)
        }
        // The sign flipped, a NaN's too, as LLVM's `fneg`: `-NAN` is
        // another value than `NAN`. Computing `-0.0 - x` would leave a
        // NaN's sign to the host's arithmetic. A constant `f32` is kept in
        // an `f64`, whose sign is its sign.
        (UnaryOp::Negate, Type::Float(_), &constant::Value::Float(bits)) => {
            constant::Value::Float(bits ^ (1 << 63))
        }
        (UnaryOp::BitNot, &Type::Integer(integer), constant::Value::Integer(value)) => {
            let ones = vec![u64::MAX; integer.bits.div_ceil(64) as usize];
            integer_unary(
                IntegerOp::Xor,
                integer,
                value,
                &Limbs::new(integer.bits, &ones),
            )
        }
        _ => unreachable!("check gives `{op:?}` an operand of type {operand_type:?}"),
    }
}

/// `left operation right` on integers of the type `integer`, which cannot
/// trap.
fn integer_unary(
    operation: IntegerOp,
    integer: Integer,
    left: &Limbs,
    right: &Limbs,
) -> constant::Value {
    let register = |limbs| RegisterValue::of_limbs(integer.bits, Cow::Borrowed(limbs));
    let value = operations::integer(operation, integer.bits, &register(left), &register(right));
    integer_value(
        integer.bits,
        &value.expect("only a division or a shift traps"),
    )
}

/// The integer of `bits` bits `register` holds.
fn integer_value(bits: u32, register: &RegisterValue) -> constant::Value {
    constant::Value::Integer(register.limbs(bits).into_owned())
}

/// The count of a shift of a `shifted` value by `count`, of the type
/// `count_type`, at the shifted type's width: as lowering checks it, a
/// negative count or one past the width is the width, out of range.
fn shift_count(shifted: Integer, count_type: Integer, count: &Limbs) -> Limbs {
    let width = u64::from(shifted.bits);
    let count = bigint::to_u64(count_type.bits, count_type.signed, count)
        .map_or(width, |count| count.min(width));
    Limbs::new(shifted.bits, &[count])
}

/// What a program is told when `op` traps whatever its left operand, of the type `left_type`, is,
/// with the right operand `right`, of the type `right_type`: a division by
/// zero or a shift count out of range. Both depend on the right operand
/// only, so `op` is tried on a zero left one.
/// Request the value only if it can matter. A proposed edit may need to convert it.
pub(crate) fn known_trap<V: Borrow<constant::Value>>(
    op: BinaryOp,
    left_type: &Type,
    right_type: &Type,
    right: impl FnOnce() -> V,
) -> Option<String> {
    let Type::Integer(integer) = left_type else {
        return None; // float division gives an infinity or NaN
    };
    // Skipping the others keeps folding cheap.
    if !op.can_trap() {
        return None;
    }
    let zero = constant::Value::Integer(Limbs::new(integer.bits, &[]));
    binary(op, left_type, &zero, right_type, right().borrow()).err()
}
