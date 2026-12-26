//! Expressions, read by a Pratt parser. A prefix rule reads an expression that
//! a token begins (a name, a literal, `(`); an infix rule reads what a token
//! adds after an expression on its left (an operator and its right side, a
//! call). Each token with an infix rule has a precedence: it joins the expression being read only when it
//! binds tighter than the operator before it, so precedence and associativity
//! live in the table below and not in nested grammar rules.

use arena::Id;
use arena::List;
use diagnostics::Diagnostic;
use source::Span;
use token::TokenKind;
use tree::ast::Expr;
use tree::ast::Ident;
use tree::ast::Type;
use tree::operators::BinaryOp;
use tree::operators::Precedence;
use tree::operators::UnaryOp;

use crate::ListSite;
use crate::Parser;
use crate::RULES;
use crate::Rules;

mod literals;

/// Reads the expression the current token begins.
pub(crate) type PrefixRule = fn(&mut Parser) -> Id<Expr>;

/// Reads what continues the path `path` in an expression, from the token
/// after it.
pub(crate) type AfterPathRule = fn(&mut Parser, Id<Type>) -> Id<Expr>;

/// Reads what the current token adds to the expression `left`.
pub(crate) type InfixRule = fn(&mut Parser, Id<Expr>) -> Id<Expr>;

impl Rules {
    pub(crate) const fn prefix(&mut self, kind: TokenKind, read: PrefixRule) {
        assert!(
            self.prefix[kind as usize].is_none(),
            "two rules begin an expression with one token"
        );
        self.prefix[kind as usize] = Some(read);
    }

    pub(crate) const fn infix(&mut self, kind: TokenKind, precedence: Precedence, read: InfixRule) {
        assert!(
            self.infix[kind as usize].is_none(),
            "two rules continue an expression with one token"
        );
        self.infix[kind as usize] = Some((precedence, read));
    }

    /// The rule that reads what continues a path when the two tokens after
    /// it are `first` and `second`.
    pub(crate) fn after_path_rule(
        &self,
        first: TokenKind,
        second: TokenKind,
    ) -> Option<AfterPathRule> {
        let (paired, read) = self.after_path[second as usize]?;
        (paired == first).then_some(read)
    }

    const fn binary_operator(&mut self, kind: TokenKind, op: BinaryOp) {
        self.infix(kind, op.precedence(), binary);
        self.binary[kind as usize] = Some(op);
    }
}

/// Adds the rules of names, literals and operators to `rules`.
pub(crate) const fn expression_rows(rules: &mut Rules) {
    // values
    rules.prefix(TokenKind::Ident, name_or_path);
    rules.prefix(TokenKind::LeftBrace, block_value);
    rules.prefix(TokenKind::If, crate::statement::if_expression);
    rules.prefix(TokenKind::Unsafe, unsafe_value);
    rules.prefix(TokenKind::SelfValue, self_name);
    rules.prefix(TokenKind::Number, literals::number_literal);
    rules.prefix(TokenKind::None, literals::none_literal);
    rules.prefix(TokenKind::True, literals::bool_literal);
    rules.prefix(TokenKind::False, literals::bool_literal);
    rules.prefix(TokenKind::String, literals::string_literal);
    rules.prefix(TokenKind::CString, literals::string_literal);
    rules.prefix(TokenKind::LeftParen, parentheses);

    // prefix operators
    rules.prefix(TokenKind::Plus, leading_plus);
    rules.prefix(TokenKind::Minus, unary);
    rules.prefix(TokenKind::Bang, unary);
    rules.prefix(TokenKind::Tilde, unary);
    rules.prefix(TokenKind::Ampersand, reference);
    rules.prefix(TokenKind::AndAnd, double_reference);

    // logical
    rules.binary_operator(TokenKind::OrOr, BinaryOp::LogicalOr);
    rules.binary_operator(TokenKind::AndAnd, BinaryOp::LogicalAnd);

    // bitwise
    rules.binary_operator(TokenKind::Pipe, BinaryOp::BitOr);
    rules.binary_operator(TokenKind::Caret, BinaryOp::BitXor);
    rules.binary_operator(TokenKind::Ampersand, BinaryOp::BitAnd);

    // equality and comparison
    rules.binary_operator(TokenKind::EqualEqual, BinaryOp::EqualTo);
    rules.binary_operator(TokenKind::BangEqual, BinaryOp::NotEqualTo);
    rules.binary_operator(TokenKind::Less, BinaryOp::LessThan);
    rules.binary_operator(TokenKind::LessEqual, BinaryOp::LessOrEqual);
    rules.binary_operator(TokenKind::Greater, BinaryOp::GreaterThan);
    rules.binary_operator(TokenKind::GreaterEqual, BinaryOp::GreaterOrEqual);

    // arithmetic
    rules.binary_operator(TokenKind::ShiftLeft, BinaryOp::ShiftLeft);
    rules.binary_operator(TokenKind::ShiftRight, BinaryOp::ShiftRight);
    rules.binary_operator(TokenKind::Plus, BinaryOp::Add);
    rules.binary_operator(TokenKind::Minus, BinaryOp::Subtract);
    rules.binary_operator(TokenKind::Asterisk, BinaryOp::Multiply);
    rules.binary_operator(TokenKind::Slash, BinaryOp::Divide);
    rules.binary_operator(TokenKind::Percent, BinaryOp::Remainder);

    // call, index and selector
    rules.infix(TokenKind::LeftParen, Precedence::Call, call);
    rules.infix(TokenKind::LeftBracket, Precedence::Call, index);
    rules.infix(TokenKind::Dot, Precedence::Call, selector);

    rules.infix(TokenKind::As, Precedence::Cast, cast);

    // assignment
    rules.infix(TokenKind::Assign, Precedence::Assign, assignment);
    rules.infix(TokenKind::PlusAssign, Precedence::Assign, assignment);
    rules.infix(TokenKind::MinusAssign, Precedence::Assign, assignment);
    rules.infix(TokenKind::AsteriskAssign, Precedence::Assign, assignment);
    rules.infix(TokenKind::SlashAssign, Precedence::Assign, assignment);
    rules.infix(TokenKind::PercentAssign, Precedence::Assign, assignment);
}

/// Whether an expression can begin with `kind`.
pub(crate) fn starts_expression(kind: TokenKind) -> bool {
    RULES.prefix[kind as usize].is_some()
}

impl Parser {
    /// Reads an expression whose operators bind tighter than `min`.
    pub(crate) fn expr(&mut self, min: Precedence) -> Id<Expr> {
        source::grow_stack(|| {
            let t = self.tok();
            let Some(read) = RULES.prefix[t.kind as usize] else {
                self.fail(
                    Diagnostic::new(
                        diagnostics::EXPECTED_TOKEN,
                        format!("expected expression, found `{}`", t.kind.text()),
                    )
                    .label(
                        &self.tree.file,
                        t.span,
                        "expected an expression here",
                    ),
                );
                return self.add(self.last_end, Expr::Invalid);
            };
            // Nested blocks, match arms and full expressions such as call
            // arguments have their own assignments. Only the operators
            // continuing this condition inherit comparison recovery.
            let outer = self.condition_start.take();
            let left = read(self);
            if min != Precedence::Lowest {
                self.condition_start = outer;
            }
            let value = self.expr_rest(left, min);
            self.condition_start = outer;
            value
        })
    }

    /// Continues an expression from its already-read left side. Block-led
    /// statements and match arms first read the block to check its boundary.
    pub(crate) fn expr_rest(&mut self, mut left: Id<Expr>, min: Precedence) -> Id<Expr> {
        while let Some((precedence, read)) = RULES.infix[self.tok().kind as usize] {
            if precedence > min {
                left = read(self, left);
            } else if let Some(start) = self.condition_start
                && min < BinaryOp::EqualTo.precedence()
                && self.at(TokenKind::Assign)
                && !self.recovering
            {
                left = self.recover_comparison(left, start);
            } else {
                break;
            }
        }
        left
    }

    /// Read `=` at equality precedence. Only a complete comparison spanning
    /// the condition is safe to edit without asking about grouping.
    fn recover_comparison(&mut self, left: Id<Expr>, start: u32) -> Id<Expr> {
        let at = self.tok().span;
        let before = self.errors.len();
        let comparison = binary(self, left);
        let whole = self.start_of(left) == start
            && self.tree.exprs[left].precedence() > BinaryOp::EqualTo.precedence()
            && self.at(TokenKind::LeftBrace)
            && self.errors.len() == before;
        let error = Diagnostic::new(
            diagnostics::EXPECTED_TOKEN,
            "expected `==` in condition, found `=`",
        )
        .label(&self.tree.file, at, "");
        let help = "compare with `==`";
        let fixes = vec![self.fix(at, "==")];
        let error = if whole {
            error.help(help, fixes)
        } else {
            error.guess(help, fixes)
        };
        // Keep the operator error even if its right operand failed to parse.
        self.errors.insert(before, error);
        comparison
    }

    /// Reads the current token as an expression without children.
    pub(crate) fn leaf(&mut self, mut node: Expr) -> Id<Expr> {
        let span = self.next().span;
        if self.lexer_reported(span.start, span.end) {
            node = Expr::Invalid;
        }
        self.tree.add(node, span)
    }

    /// The start of expression `id`, where an infix expression on it starts.
    pub(crate) fn start_of(&self, id: Id<Expr>) -> u32 {
        self.tree.exprs.span(id).start
    }
}

/// Reads `self`, the name of a type's function's first parameter.
fn self_name(p: &mut Parser) -> Id<Expr> {
    p.leaf(Expr::Name { name_only: false })
}

/// Reads a name; or, when a path or type arguments follow it, a path
/// (`a::B`, `Box::<T>::new`) or what a feature reads after one
/// (`Point::{...}`).
pub(crate) fn name_or_path(p: &mut Parser) -> Id<Expr> {
    if p.ahead(1).kind != TokenKind::ColonColon {
        return p.leaf(Expr::Name { name_only: false });
    }
    let path = p.expression_path();
    let start = p.tree.types.span(path).start;
    if let Some(read) = RULES.after_path_rule(p.tok().kind, p.ahead(1).kind) {
        return read(p, path);
    }
    p.add(start, Expr::Path(path))
}

/// Reads `as Type` after `value`.
fn cast(p: &mut Parser, value: Id<Expr>) -> Id<Expr> {
    p.next();
    let ty = p.type_expr();
    p.add(p.start_of(value), Expr::Cast { value, ty })
}

/// Reads `{ statements }` where a value goes.
fn block_value(p: &mut Parser) -> Id<Expr> {
    let block = p.block();
    let span = p.tree.blocks.span(block);
    p.tree.add(Expr::Block(block), span)
}

/// Reads `unsafe value`. Before a block, an `if` or a `match`, the value
/// ends with its block, so `unsafe { p.* } + 1` adds to the block's value.
fn unsafe_value(p: &mut Parser) -> Id<Expr> {
    let start = p.unsafe_prefix();
    let min = if p.at_block_ending() {
        Precedence::Call
    } else {
        Precedence::Lowest
    };
    let value = p.expr(min);
    p.add(start, Expr::Unsafe(value))
}

/// Reads `= value` or `op= value` after `target`. The value is read at the
/// lowest precedence, so `a = b = c` is `a = (b = c)`.
fn assignment(p: &mut Parser, target: Id<Expr>) -> Id<Expr> {
    let token = p.next();
    let op = match token.kind {
        TokenKind::Assign => None,
        TokenKind::PlusAssign => Some(BinaryOp::Add),
        TokenKind::MinusAssign => Some(BinaryOp::Subtract),
        TokenKind::AsteriskAssign => Some(BinaryOp::Multiply),
        TokenKind::SlashAssign => Some(BinaryOp::Divide),
        TokenKind::PercentAssign => Some(BinaryOp::Remainder),
        _ => unreachable!("an assignment's rule is added for its operators only"),
    };
    let value = p.expr(Precedence::Lowest);
    p.add(
        p.start_of(target),
        Expr::Assign {
            target,
            op,
            op_span: token.span,
            value,
        },
    )
}

/// Reads `( expression )`.
fn parentheses(p: &mut Parser) -> Id<Expr> {
    let start = p.tok().span.start;
    let (inner, made_tuple) = p.parenthesized(
        starts_expression,
        |p| p.expr(Precedence::Lowest),
        Expr::Tuple,
    );
    if made_tuple {
        return inner;
    }
    p.add(start, Expr::Parentheses(inner))
}

/// Reads a binary operator and its right side. The right side takes only
/// operators that bind tighter, so operators of one precedence group to the
/// left: a - b - c is (a - b) - c.
fn binary(p: &mut Parser, left: Id<Expr>) -> Id<Expr> {
    let token = p.next();
    let op = match token.kind {
        TokenKind::Assign => BinaryOp::EqualTo,
        _ => RULES.binary[token.kind as usize].expect("binary is the rule of operator tokens only"),
    };
    let right = p.expr(op.precedence());
    p.add(
        p.start_of(left),
        Expr::Binary {
            op,
            op_span: token.span,
            left,
            right,
        },
    )
}

/// Reads the arguments of a call to `callee`. The type arguments of a
/// callee written `f::<T>` or `a::f::<T>` are the call's, and the callee
/// is the name or path without them.
fn call(p: &mut Parser, callee: Id<Expr>) -> Id<Expr> {
    let start = p.start_of(callee);
    let mut callee = callee;
    let mut type_arguments = List::EMPTY;
    if let Expr::Path(path) = p.tree.exprs[callee] {
        let segments: Vec<Id<Type>> = match p.tree.types[path] {
            Type::Path(segments) => p.tree.children.lists.items(segments).collect(),
            _ => vec![path],
        };
        let (&last, before) = segments.split_last().expect("a path has a name");
        if let Type::Generic { name, arguments } = p.tree.types[last] {
            type_arguments = arguments;
            callee = if before.is_empty() {
                p.tree.add(Expr::Name { name_only: false }, name.span)
            } else {
                let last = p.tree.add(Type::Name, name.span);
                let items: Vec<_> = before.iter().chain([&last]).map(|&s| s.into()).collect();
                let segments = p.tree.children.lists.add(&items);
                let span = Span::new(start as usize, name.span.end as usize);
                let path = p.tree.add(Type::Path(segments), span);
                p.tree.add(Expr::Path(path), span)
            };
        }
    }
    call_arguments(p, callee, type_arguments)
}

/// Reads `(arguments)`, those of a call to `callee` given `type_arguments`.
fn call_arguments(p: &mut Parser, callee: Id<Expr>, type_arguments: List<Type>) -> Id<Expr> {
    let start = p.start_of(callee);
    let arguments = p.delimited(
        TokenKind::LeftParen,
        TokenKind::RightParen,
        ListSite::Plain,
        starts_expression,
        spreadable,
    );
    p.add(
        start,
        Expr::Call {
            callee,
            type_arguments,
            arguments,
        },
    )
}

/// Reads an entry of an array literal or an argument of a call: `value` or
/// `value...`.
pub(crate) fn spreadable(p: &mut Parser) -> Id<Expr> {
    let start = p.tok().span.start;
    let value = p.expr(Precedence::Lowest);
    if !p.at(TokenKind::Ellipsis) {
        return value;
    }
    p.next();
    p.add(start, Expr::Spread(value))
}

/// Reads `+x` as `x`, reporting the `+`: there is no unary `+`, as it would
/// change nothing.
fn leading_plus(p: &mut Parser) -> Id<Expr> {
    let plus = p.next().span;
    let fix = p.fix(plus, "");
    p.repair(
        Diagnostic::new(
            diagnostics::INVALID_EXPRESSION,
            "`+` is not a prefix operator",
        )
        .label(&p.tree.file, plus, "")
        .help("remove it; `+x` is just `x`", vec![fix]),
    );
    p.expr(Precedence::Prefix)
}

/// Reads `-x`, `!x` or `~x`.
fn unary(p: &mut Parser) -> Id<Expr> {
    let token = p.next();
    let op = match token.kind {
        TokenKind::Minus => UnaryOp::Negate,
        TokenKind::Bang => UnaryOp::LogicalNot,
        TokenKind::Tilde => UnaryOp::BitNot,
        _ => unreachable!("unary is the rule of operator tokens only"),
    };
    let value = p.expr(Precedence::Prefix);
    p.add(token.span.start, Expr::Unary { op, value })
}

/// Reads `&x` or `&mut x`.
fn reference(p: &mut Parser) -> Id<Expr> {
    let start = p.next().span.start;
    reference_after(p, start)
}

/// Reads `&&x`, a reference to `&x`, though the lexer reads one token.
fn double_reference(p: &mut Parser) -> Id<Expr> {
    let start = p.next().span.start;
    let value = reference_after(p, start + 1);
    p.add(
        start,
        Expr::Reference {
            mutable: false,
            value,
        },
    )
}

/// Reads the rest of a `&x` or `&mut x` whose `&` starts at `start`.
fn reference_after(p: &mut Parser, start: u32) -> Id<Expr> {
    // `&[]T` and `&mut []T` are slice types; nothing after `&` reads `[]`.
    let after_mut = usize::from(p.at(TokenKind::Mut));
    let open = p.ahead(after_mut);
    if open.kind == TokenKind::LeftBracket && p.ahead(after_mut + 1).kind == TokenKind::RightBracket
    {
        let ty = p.reference_type(start);
        return p.add(start, Expr::Type(ty));
    }
    let mutable = p.at(TokenKind::Mut);
    if mutable {
        p.next();
    }
    let value = p.expr(Precedence::Prefix);
    p.add(start, Expr::Reference { mutable, value })
}

/// Reads `[index]` after `value`.
fn index(p: &mut Parser, value: Id<Expr>) -> Id<Expr> {
    let open = p.next();
    let index = p.expr(Precedence::Lowest);
    p.close(TokenKind::RightBracket, open);
    p.add(p.start_of(value), Expr::Index { value, index })
}

/// Reads `.name`, `.0` or `.*` after `value`, or `.name::<T>(arguments)`,
/// a call of the method `name` given type arguments.
fn selector(p: &mut Parser, value: Id<Expr>) -> Id<Expr> {
    p.next();
    if p.at(TokenKind::Asterisk) {
        p.next();
        return p.add(p.start_of(value), Expr::Dereference(value));
    }
    let field = if p.at(TokenKind::Number) {
        Ident {
            span: p.next().span,
        }
    } else {
        p.name()
    };
    let selector = p.add(p.start_of(value), Expr::Selector { value, field });
    // `x.f::<T>(...)`: type arguments are given in a call only.
    if !p.at_type_arguments() {
        return selector;
    }
    p.next();
    let type_arguments = p.type_arguments();
    call_arguments(p, selector, type_arguments)
}

#[cfg(test)]
mod tests {
    use tree::ast::Decl;
    use tree::ast::Stmt;
    use tree::ast::StringKind;
    use tree::ast::Tree;

    use super::*;
    use crate::testing;
    use crate::tests::dump_of;
    use crate::tests::one_error;

    /// There is no unary `+`: a leading one is reported, and its fix removes it.
    #[test]
    fn leading_plus() {
        one_error(
            "fn f() { let a = +5; }",
            "`+` is not a prefix operator",
            Some("fn f() { let a = 5; }"),
        );
    }

    /// An operator is written as the token it is read from: each binary and
    /// unary operator comes from exactly one operator token, whose text is
    /// the operator's symbol.
    #[test]
    fn operators_are_written_as_their_tokens() {
        let (mut binary, mut unary) = (0, 0);
        for &kind in token::OPERATORS {
            for text in [
                format!("fn f() {{ a {} b; }}", kind.text()),
                format!("fn f() {{ {}a; }}", kind.text()),
            ] {
                let (tree, errors) = testing::parse_text(&text);
                if !errors.is_empty() {
                    continue;
                }
                for id in tree.exprs.ids() {
                    match tree.exprs[id] {
                        Expr::Binary { op, .. } => {
                            assert_eq!(op.symbol(), kind.text(), "{text}");
                            binary += 1;
                        }
                        Expr::Unary { op, .. } => {
                            assert_eq!(op.symbol(), kind.text(), "{text}");
                            unary += 1;
                        }
                        _ => {}
                    }
                }
            }
        }
        assert_eq!((binary, unary), (18, 3));
    }

    /// The expression of the first statement of the first function.
    fn first_expression(tree: &Tree) -> Id<Expr> {
        let decl = tree.declarations().next().unwrap();
        let Decl::Function(f) = tree.decls[decl] else {
            panic!("not a function")
        };
        let statement = tree
            .children
            .lists
            .items(tree.blocks[f.body.unwrap()].statements)
            .next()
            .unwrap();
        let Stmt::Expression(e) = tree.stmts[statement] else {
            panic!("not an expression statement")
        };
        e
    }

    /// An expression with each binary operation and cast in parentheses.
    fn grouped(t: &Tree, id: Id<Expr>) -> String {
        let text = |span| t.file.slice(span).to_string();
        match t.exprs[id] {
            Expr::Cast { value, ty } => {
                format!("({} as {})", grouped(t, value), text(t.types.span(ty)))
            }
            Expr::Binary {
                op, left, right, ..
            } => {
                format!(
                    "({} {} {})",
                    grouped(t, left),
                    op.symbol(),
                    grouped(t, right)
                )
            }
            Expr::Unary { value, .. } | Expr::Reference { value, .. } => {
                let (span, inner) = (t.exprs.span(id), t.exprs.span(value));
                let prefix = t.file.text[span.start as usize..inner.start as usize].trim();
                let space = if let Expr::Reference { mutable: true, .. } = t.exprs[id] {
                    " "
                } else {
                    ""
                };
                format!("{prefix}{space}{}", grouped(t, value))
            }
            Expr::Selector { value, field } => {
                format!("{}.{}", grouped(t, value), text(field.span))
            }
            Expr::Dereference(value) => format!("{}.*", grouped(t, value)),
            Expr::Index { value, index } => {
                format!("{}[{}]", grouped(t, value), text(t.exprs.span(index)))
            }
            Expr::Call {
                callee, arguments, ..
            } => {
                let arguments: Vec<_> = t
                    .children
                    .lists
                    .items(arguments)
                    .map(|a| grouped(t, a))
                    .collect();
                format!("{}({})", grouped(t, callee), arguments.join(", "))
            }
            _ => text(t.exprs.span(id)),
        }
    }

    /// How operators group, from loosest to tightest, and that operators of
    /// one precedence group to the left. A cast binds tighter than every binary
    /// operator.
    #[test]
    fn precedence() {
        for (text, want) in [
            ("a || b && c", "(a || (b && c))"),
            ("a | b ^ c & d", "(a | (b ^ (c & d)))"),
            ("a & b == c", "(a & (b == c))"),
            ("a == b < c", "(a == (b < c))"),
            ("a < b << c", "(a < (b << c))"),
            ("a << b + c", "(a << (b + c))"),
            ("a + b * c", "(a + (b * c))"),
            ("a - b - c", "((a - b) - c)"),
            ("a * b % c / d", "(((a * b) % c) / d)"),
            ("(a + b) * f(c, d + e)", "((a + b) * f(c, (d + e)))"),
            ("a != b >= c > d <= e", "(a != (((b >= c) > d) <= e))"),
            ("-a * b", "(-a * b)"),
            ("-a.b(c)[d]", "-a.b(c)[d]"),
            ("!a && b", "(!a && b)"),
            ("&mut a + b", "(&mut a + b)"),
            ("x.y.z[0][i]", "x.y.z[0][i]"),
            ("-r.* * r.x.*", "(-r.* * r.x.*)"),
            ("&mut r.*.x", "&mut r.*.x"),
            ("a + b as i64", "(a + (b as i64))"),
            ("a as i32 * b", "((a as i32) * b)"),
        ] {
            let (tree, errors) = testing::parse_text(&format!("fn f() {{ {text}; }}"));
            assert!(errors.is_empty(), "{text}: {errors:?}");
            assert_eq!(grouped(&tree, first_expression(&tree)), want, "{text}");
        }
    }

    #[test]
    fn parses_expressions() {
        let text = r#"fn f() {
    none;
    Box::<i32>::new(1);
    Max::<f64, i32>(1);
    p.With::<f64>(2).x;
    list::Sum::<u8>();
    sum(1, (a)..., &mut b...);
    items[n];
}
"#;
        let want = r#"module
  function declaration
    declared name f
    block
      expression statement
        none literal none
      expression statement
        call expression
          path
            generic type
              type name Box
              type name i32
            type name new
          number literal 1
      expression statement
        call expression
          name reference Max
          type name f64
          type name i32
          number literal 1
      expression statement
        selector expression
          call expression
            selector expression
              name reference p
              field name With
            type name f64
            number literal 2
          field name x
      expression statement
        call expression
          path
            type name list
            type name Sum
          type name u8
      expression statement
        call expression
          name reference sum
          number literal 1
          spread
            parentheses
              name reference a
          spread
            reference expression mut
              name reference b
      expression statement
        index expression
          name reference items
          name reference n
"#;
        assert!(testing::messages(text).is_empty());
        assert_eq!(dump_of(text), want);
    }

    #[test]
    fn expression_errors() {
        one_error("fn f() { a.; }", "expected `identifier`, found `;`", None);
    }

    /// A spelling that can only be a type is read as one where a value could go,
    /// for an argument that takes a type.
    #[test]
    fn type_expressions() {
        let text = "fn f() { g(&[]i32, &mut []u8, &x); }\n";
        let want = r#"module
  function declaration
    declared name f
    block
      expression statement
        call expression
          name reference g
          type expression
            slice type
              type name i32
          type expression
            slice type mut
              type name u8
          reference expression
            name reference x
"#;
        assert!(testing::messages(text).is_empty());
        assert_eq!(dump_of(text), want);
    }

    /// In an expression `<` compares; type arguments follow `::`.
    #[test]
    fn comparison_is_not_type_arguments() {
        for (text, want) in [
            ("a < b && c > d;", "binary"),
            ("Box::<T>::new();", "call"),
            ("a < b;", "binary"),
            ("f(a < b, c > d);", "call"),
            ("Max::<f64>(1);", "call"),
            ("a < b > (c);", "binary"),
            ("a < b && c > (d);", "binary"),
        ] {
            let (tree, errors) = testing::parse_text(&format!("fn f() {{ {text} }}"));
            assert!(errors.is_empty(), "{text}: {errors:?}");
            let got = match tree.exprs[first_expression(&tree)] {
                Expr::Binary { .. } => "binary",
                Expr::Call { .. } => "call",
                other => panic!("{text}: {other:?}"),
            };
            assert_eq!(got, want, "{text}");
        }
    }

    /// `true` and `false` are bool literals, each spanning its word, and an
    /// operand like any value.
    #[test]
    fn bool_literals() {
        let (tree, errors) = testing::parse_text("fn f() { true; false; !true == false; }");
        assert!(errors.is_empty(), "{errors:?}");
        let literals: Vec<(bool, &str)> = (tree.exprs.ids())
            .filter_map(|id| match tree.exprs[id] {
                Expr::Bool(value) => Some((value, tree.file.slice(tree.exprs.span(id)))),
                _ => None,
            })
            .collect();
        assert_eq!(
            literals,
            [
                (true, "true"),
                (false, "false"),
                (true, "true"),
                (false, "false")
            ]
        );
    }

    /// `"..."` is a plain string literal and `c"..."` a C one, each spanning
    /// its quotes.
    #[test]
    fn string_literals() {
        let (tree, errors) = testing::parse_text(r#"fn f() { g("a", c"b"); }"#);
        assert!(errors.is_empty(), "{errors:?}");
        let literals: Vec<(StringKind, &str)> = (tree.exprs.ids())
            .filter_map(|id| match tree.exprs[id] {
                Expr::String(kind) => Some((kind, tree.file.slice(tree.exprs.span(id)))),
                _ => None,
            })
            .collect();
        assert_eq!(
            literals,
            [(StringKind::Plain, "\"a\""), (StringKind::C, "c\"b\"")]
        );
    }
}
