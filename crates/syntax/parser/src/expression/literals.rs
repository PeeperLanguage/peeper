//! Literals: numbers, characters, bools, strings and `none`.

use arena::Id;
use token::TokenKind;
use tree::ast::Expr;
use tree::ast::StringKind;

use crate::Parser;

/// Reads `none`.
pub(crate) fn none_literal(p: &mut Parser) -> Id<Expr> {
    p.leaf(Expr::None)
}

/// Reads `true` or `false`.
pub(crate) fn bool_literal(p: &mut Parser) -> Id<Expr> {
    let value = p.tok().kind == TokenKind::True;
    p.leaf(Expr::Bool(value))
}

/// Reads `"text"` or `c"text"`.
pub(crate) fn string_literal(p: &mut Parser) -> Id<Expr> {
    let kind = match p.tok().kind {
        TokenKind::CString => StringKind::C,
        _ => StringKind::Plain,
    };
    p.leaf(Expr::String(kind))
}

pub(crate) fn number_literal(p: &mut Parser) -> Id<Expr> {
    p.leaf(Expr::Number)
}
