//! Operator kinds, shared by the syntax tree, THIR, MIR and constant folding.

/// Declares an operator enum once, each operator with its spelling and,
/// for one with a doc comment, what it does: the enum, `symbol` and `doc`.
macro_rules! operators {
    (
        $(#[doc = $enum_doc:literal])*
        pub enum $enum:ident {
            $(
                $(#[doc = $doc:literal] $(#[doc = $doc_more:literal])*)?
                $op:ident = $symbol:literal,
            )*
        }
    ) => {
        $(#[doc = $enum_doc])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum $enum {
            $(
                $(#[doc = $doc] $(#[doc = $doc_more])*)?
                $op,
            )*
        }

        impl $enum {
            /// How the operator is written, for messages and dumps.
            pub const fn symbol(self) -> &'static str {
                match self {
                    $($enum::$op => $symbol,)*
                }
            }

            /// What the operator does, as Markdown; `None` for one without
            /// a doc. Each line keeps the space after its `///`, which
            /// Markdown drops.
            pub const fn doc(self) -> Option<&'static str> {
                match self {
                    $($($enum::$op => Some(concat!($doc $(, "\n", $doc_more)*)),)?)*
                    _ => None,
                }
            }
        }
    };
}

impl BinaryOp {
    /// A left operand equal to this value decides the result by itself.
    /// Other operators always evaluate both operands.
    pub const fn short_circuit_value(self) -> Option<bool> {
        match self {
            BinaryOp::LogicalAnd => Some(false),
            BinaryOp::LogicalOr => Some(true),
            BinaryOp::Add
            | BinaryOp::Subtract
            | BinaryOp::Multiply
            | BinaryOp::Divide
            | BinaryOp::Remainder
            | BinaryOp::ShiftLeft
            | BinaryOp::ShiftRight
            | BinaryOp::BitAnd
            | BinaryOp::BitOr
            | BinaryOp::BitXor
            | BinaryOp::EqualTo
            | BinaryOp::NotEqualTo
            | BinaryOp::LessThan
            | BinaryOp::LessOrEqual
            | BinaryOp::GreaterThan
            | BinaryOp::GreaterOrEqual => None,
        }
    }

    /// Whether the right operand is a count, of a type of its own.
    pub const fn shifts(self) -> bool {
        matches!(self, BinaryOp::ShiftLeft | BinaryOp::ShiftRight)
    }

    pub const fn tests_equality(self) -> bool {
        matches!(self, BinaryOp::EqualTo | BinaryOp::NotEqualTo)
    }

    /// Whether the operator compares its operands, giving a `bool`.
    pub const fn compares(self) -> bool {
        self.tests_equality()
            || matches!(
                self,
                BinaryOp::LessThan
                    | BinaryOp::LessOrEqual
                    | BinaryOp::GreaterThan
                    | BinaryOp::GreaterOrEqual
            )
    }

    /// Whether the operator can stop a program, for some operands: a division
    /// by zero or a shift count out of range.
    pub const fn can_trap(self) -> bool {
        self.shifts() || matches!(self, BinaryOp::Divide | BinaryOp::Remainder)
    }
}

operators! {
    /// A binary operator, named after what it does.
    pub enum BinaryOp {
        Add = "+",
        Subtract = "-",
        Multiply = "*",
        Divide = "/",
        Remainder = "%",
        ShiftLeft = "<<",
        ShiftRight = ">>",
        BitAnd = "&",
        BitOr = "|",
        BitXor = "^",
        EqualTo = "==",
        NotEqualTo = "!=",
        LessThan = "<",
        LessOrEqual = "<=",
        GreaterThan = ">",
        GreaterOrEqual = ">=",
        LogicalAnd = "&&",
        LogicalOr = "||",
    }
}

impl BinaryOp {
    /// How tightly the operator binds.
    pub const fn precedence(self) -> Precedence {
        match self {
            BinaryOp::Add | BinaryOp::Subtract => Precedence::Sum,
            BinaryOp::Multiply | BinaryOp::Divide | BinaryOp::Remainder => Precedence::Product,
            BinaryOp::ShiftLeft | BinaryOp::ShiftRight => Precedence::Shift,
            BinaryOp::BitAnd => Precedence::BitAnd,
            BinaryOp::BitOr => Precedence::BitOr,
            BinaryOp::BitXor => Precedence::BitXor,
            BinaryOp::EqualTo | BinaryOp::NotEqualTo => Precedence::Equality,
            BinaryOp::LessThan
            | BinaryOp::LessOrEqual
            | BinaryOp::GreaterThan
            | BinaryOp::GreaterOrEqual => Precedence::Compare,
            BinaryOp::LogicalAnd => Precedence::LogicalAnd,
            BinaryOp::LogicalOr => Precedence::LogicalOr,
        }
    }
}

/// How tightly an operator binds, from loosest to tightest.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Precedence {
    Lowest,
    /// `=` and `op=`, read right to left; reading above it (`if` and `for`
    /// conditions) leaves a `=` for the reader to report
    Assign,
    Range,
    OrElse,
    Pipe,
    LogicalOr,
    LogicalAnd,
    BitOr,
    BitXor,
    BitAnd,
    Equality,
    Compare,
    Shift,
    Sum,
    Product,
    Cast,
    Prefix,
    Call,
}

operators! {
    /// A unary operator. There is no `+x`: it would change nothing, so the
    /// parser reports it.
    pub enum UnaryOp {
        Negate = "-",
        LogicalNot = "!",
        BitNot = "~",
    }
}
