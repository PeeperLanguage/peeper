//! MIR operations for numbers and register comparisons. Constant folding
//! and lowering use the same interpretation of numeric operators.

use tree::operators;

use crate::semantic_types;

/// A binary operation on two registers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinaryOperation {
    Integer(mir::IntegerOp),
    Float(mir::FloatOp),
    /// A comparison; `swapped` when it compares the right side with the
    /// left, as `>` and `>=` are `<` and `<=` the other way round.
    Compare {
        comparison: mir::Comparison,
        swapped: bool,
    },
}

/// The left operand determines the operation even if the right is a shift count.
pub fn binary_operation(op: operators::BinaryOp, left: &semantic_types::Type) -> BinaryOperation {
    debug_assert!(
        left.compares_held(),
        "aggregate equality compares the parts"
    );
    let compare = |comparison, swapped| BinaryOperation::Compare {
        comparison,
        swapped,
    };
    match op {
        operators::BinaryOp::EqualTo => return compare(mir::Comparison::Equal, false),
        operators::BinaryOp::NotEqualTo => return compare(mir::Comparison::NotEqual, false),
        _ => {}
    }
    let (float, signed) = match *left {
        semantic_types::Type::Float(_) => (true, false),
        semantic_types::Type::Integer(semantic_types::Integer { signed, .. }) => (false, signed),
        _ => unreachable!("only numbers have arithmetic"),
    };
    let (less, less_or_equal) = if float {
        (
            mir::Comparison::FloatLess,
            mir::Comparison::FloatLessOrEqual,
        )
    } else {
        mir::Comparison::integer_less(signed)
    };
    let integer = BinaryOperation::Integer;
    let float_operation = BinaryOperation::Float;
    match (op, float) {
        (operators::BinaryOp::LessThan, _) => compare(less, false),
        (operators::BinaryOp::LessOrEqual, _) => compare(less_or_equal, false),
        (operators::BinaryOp::GreaterThan, _) => compare(less, true),
        (operators::BinaryOp::GreaterOrEqual, _) => compare(less_or_equal, true),
        (operators::BinaryOp::Add, true) => float_operation(mir::FloatOp::Add),
        (operators::BinaryOp::Subtract, true) => float_operation(mir::FloatOp::Subtract),
        (operators::BinaryOp::Multiply, true) => float_operation(mir::FloatOp::Multiply),
        (operators::BinaryOp::Divide, true) => float_operation(mir::FloatOp::Divide),
        (operators::BinaryOp::Remainder, true) => float_operation(mir::FloatOp::Remainder),
        (operators::BinaryOp::Add, false) => integer(mir::IntegerOp::Add),
        (operators::BinaryOp::Subtract, false) => integer(mir::IntegerOp::Subtract),
        (operators::BinaryOp::Multiply, false) => integer(mir::IntegerOp::Multiply),
        (operators::BinaryOp::Divide, false) if signed => integer(mir::IntegerOp::SignedDivide),
        (operators::BinaryOp::Divide, false) => integer(mir::IntegerOp::UnsignedDivide),
        (operators::BinaryOp::Remainder, false) if signed => {
            integer(mir::IntegerOp::SignedRemainder)
        }
        (operators::BinaryOp::Remainder, false) => integer(mir::IntegerOp::UnsignedRemainder),
        (operators::BinaryOp::ShiftLeft, false) => integer(mir::IntegerOp::ShiftLeft),
        (operators::BinaryOp::ShiftRight, false) if signed => {
            integer(mir::IntegerOp::SignedShiftRight)
        }
        (operators::BinaryOp::ShiftRight, false) => integer(mir::IntegerOp::UnsignedShiftRight),
        (operators::BinaryOp::BitAnd, false) => integer(mir::IntegerOp::And),
        (operators::BinaryOp::BitOr, false) => integer(mir::IntegerOp::Or),
        (operators::BinaryOp::BitXor, false) => integer(mir::IntegerOp::Xor),
        _ => unreachable!("the checker allows no other operator on numbers"),
    }
}
