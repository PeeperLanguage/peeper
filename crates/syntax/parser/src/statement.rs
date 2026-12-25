//! Blocks and statements.

use arena::Id;
use arena::List;
use diagnostics::Diagnostic;
use token::TokenKind;
use tree::ast::Block;
use tree::ast::Expr;
use tree::ast::Metadata;
use tree::ast::Stmt;
use tree::operators::Precedence;

use crate::Parser;
use crate::RULES;
use crate::Rules;
use crate::declaration::const_decl;
use crate::declaration::starts_declaration;
use crate::pattern::PatternSite;
use crate::starts_statement;

/// Reads the statement the current keyword begins.
pub(crate) type StatementRule = fn(&mut Parser) -> Id<Stmt>;

/// Adds the reader of each statement a keyword begins; any other token
/// begins an expression statement.
pub(crate) const fn statement_rows(rules: &mut Rules) {
    rules.statement(TokenKind::Let, let_statement);
    rules.statement(TokenKind::Const, |p| {
        let decl = const_decl(p, Metadata::NONE);
        let span = p.tree.decls.span(decl);
        p.tree.add(Stmt::Const(decl), span)
    });
    rules.statement(TokenKind::If, block_ending_statement);
    rules.statement(TokenKind::For, for_statement);
    rules.statement(TokenKind::LeftBrace, block_ending_statement);
    rules.statement(TokenKind::Unsafe, |p| {
        let subject = p.after_unsafe();
        if ends_with_block(subject) {
            return block_ending_statement(p);
        }
        if !matches!(subject, TokenKind::Let | TokenKind::For | TokenKind::Const) {
            return p.expression_statement();
        }
        let start = p.unsafe_prefix();
        let statement = p.stmt();
        p.add(start, Stmt::Unsafe(statement))
    });
}

/// Reads a statement starting with a block, `if` or `match`. An immediate
/// `(` starts the next statement, as in `if c {} (p).* = 1;`.
pub(crate) fn block_ending_statement(p: &mut Parser) -> Id<Stmt> {
    let start = p.tok().span.start;
    let block = p.expr(Precedence::Call);
    let value = if p.at(TokenKind::LeftParen) {
        block
    } else {
        p.expr_rest(block, Precedence::Lowest)
    };
    if value != block && !p.at(TokenKind::RightBrace) || p.at(TokenKind::Semicolon) {
        p.end();
    }
    p.add(start, Stmt::Expression(value))
}

fn ends_with_block(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::If | TokenKind::Match | TokenKind::LeftBrace
    )
}

/// Whether `kind` begins a statement other than an expression statement.
pub(crate) fn is_statement_keyword(kind: TokenKind) -> bool {
    RULES.statements[kind as usize].is_some()
}

impl Parser {
    /// Repeated `unsafe` keywords mark the same statement or expression.
    pub(crate) fn unsafe_prefix(&mut self) -> u32 {
        let start = self.next().span.start;
        while self.at(TokenKind::Unsafe) {
            self.next();
        }
        start
    }

    /// Whether the expression starting here ends with its block: `if`,
    /// `match` or `{ }`, after `unsafe` too.
    pub(crate) fn at_block_ending(&self) -> bool {
        ends_with_block(self.after_unsafe())
    }

    fn after_unsafe(&self) -> TokenKind {
        self.tokens[self.current()..]
            .iter()
            .map(|token| token.kind)
            .find(|&kind| !matches!(kind, TokenKind::Unsafe | TokenKind::DocComment))
            .unwrap_or(TokenKind::Eof)
    }

    /// Reads a block. A keyword that begins a declaration but not a statement
    /// means its `}` is missing: the block ends there and the declaration is
    /// read next.
    pub(crate) fn block(&mut self) -> Id<Block> {
        let Some(open) = self.expect(TokenKind::LeftBrace) else {
            return self.add(
                self.last_end,
                Block {
                    statements: List::EMPTY,
                    tail: None,
                },
            );
        };
        let mark = self.list_items.len();
        let mut last = None;
        loop {
            let kind = self.tok().kind;
            if kind == TokenKind::RightBrace
                || kind == TokenKind::Eof
                || starts_declaration(kind) && !is_statement_keyword(kind)
            {
                break;
            }
            if kind == TokenKind::Semicolon {
                // an empty statement: a matter of style, left to a lint
                self.next();
                continue;
            }
            if starts_statement(kind) {
                self.recovering = false;
            }
            let statement = self.stmt();
            self.list_items.push(statement.into());
            last = Some(statement);
        }
        // The last statement is the tail when it is an expression that
        // nothing ends: no `;` after it, so its span is the expression's.
        let tail = last.and_then(|last| match self.tree.stmts[last] {
            Stmt::Expression(value)
                if self.tree.stmts.span(last).end == self.tree.exprs.span(value).end =>
            {
                Some(value)
            }
            _ => None,
        });
        if tail.is_some() {
            self.list_items.pop();
        }
        let statements = self.finish_list(mark);
        if self.at(TokenKind::RightBrace) {
            self.recovering = false; // the block's own `}`: in step again
        }
        self.close(TokenKind::RightBrace, open);
        self.add(open.span.start, Block { statements, tail })
    }

    /// Reads a statement: one a keyword begins, or an expression statement.
    fn stmt(&mut self) -> Id<Stmt> {
        source::grow_stack(|| {
            if let Some(read) = RULES.statements[self.tok().kind as usize] {
                return read(self);
            }
            self.expression_statement()
        })
    }

    /// Reads an expression and its `;`; right before the block's `}` it
    /// needs none, as it is the block's tail.
    fn expression_statement(&mut self) -> Id<Stmt> {
        let start = self.tok().span.start;
        let value = self.expr(Precedence::Lowest);
        if !self.at(TokenKind::RightBrace) {
            self.end();
        }
        self.add(start, Stmt::Expression(value))
    }

    /// Reads the block of an if, else or for; when it is missing, it reports
    /// "missing <what> body" where the block should start.
    fn body(&mut self, what: &str) -> Option<Id<Block>> {
        if self.at(TokenKind::LeftBrace) {
            return Some(self.block());
        }
        let at = self.here();
        self.fail(
            Diagnostic::new(diagnostics::EXPECTED_TOKEN, format!("missing {what} body")).label(
                &self.tree.file,
                at,
                "expected `{` here",
            ),
        );
        None
    }
}

/// Reads `let mut name: Type = value;`, where `mut`, the type and the value
/// may be left out, or a `let` that takes a value apart into names:
/// `let .{ fields } = value;`, `let [a, b] = value;`, `let (a, b) = value;`.
fn let_statement(p: &mut Parser) -> Id<Stmt> {
    let start = p.next().span.start;
    let mutable = p.at(TokenKind::Mut).then(|| p.mut_keyword());
    if matches!(
        p.tok().kind,
        TokenKind::Dot | TokenKind::LeftBracket | TokenKind::LeftParen
    ) {
        let pattern = p.pattern(PatternSite::Let(mutable), None);
        p.expect(TokenKind::Assign);
        let value = p.expr(Precedence::Lowest);
        p.end();
        return p.add(start, Stmt::Destructure { pattern, value });
    }
    let (name, ty, value) = p.binding();
    p.add(
        start,
        Stmt::Let {
            mutable: mutable.is_some(),
            name,
            ty,
            value,
        },
    )
}

/// Reads `if condition { } else if ... else { }`. A `=` written for `==` in
/// the condition is read as `==`.
pub(crate) fn if_expression(p: &mut Parser) -> Id<Expr> {
    source::grow_stack(|| {
        let start = p.next().span.start;
        p.condition_start = Some(p.tok().span.start);
        let condition = p.expr(Precedence::Assign);
        p.condition_start = None;
        let then = p.body("if");
        let mut otherwise = None;
        if p.at(TokenKind::Else) {
            p.next();
            otherwise = if p.at(TokenKind::If) {
                Some(if_expression(p))
            } else {
                p.body("else").map(|block| {
                    let span = p.tree.blocks.span(block);
                    p.tree.add(Expr::Block(block), span)
                })
            };
        }
        p.add(
            start,
            Expr::If {
                condition,
                then,
                otherwise,
            },
        )
    })
}

/// Reads `for { }`, `for control { }`, `for value in items { }` or `for
/// index, value in items { }`. Whether `control` is a condition or a range
/// to count through is its type's to say, which the checker decides.
fn for_statement(p: &mut Parser) -> Id<Stmt> {
    let start = p.next().span.start;
    let unnamed_index = p.at(TokenKind::Underscore) && p.ahead(1).kind == TokenKind::Comma;
    if unnamed_index
        || p.at(TokenKind::Ident) && matches!(p.ahead(1).kind, TokenKind::In | TokenKind::Comma)
    {
        let mut index = None;
        if unnamed_index {
            p.next(); // `_`
            p.next(); // `,`
        }
        let mut value = p.name();
        if !unnamed_index && p.at(TokenKind::Comma) {
            p.next();
            index = Some(value);
            value = p.name();
        }
        p.expect(TokenKind::In);
        let iterable = p.expr(Precedence::Assign);
        let body = p.body("for");
        return p.add(
            start,
            Stmt::ForIn {
                index,
                value,
                iterable,
                body,
            },
        );
    }
    let mut control = None;
    if !p.at(TokenKind::LeftBrace) {
        let value = p.expr(Precedence::Assign);
        if p.at(TokenKind::In) {
            let span = p.tree.exprs.span(value);
            p.fail(
                Diagnostic::new(diagnostics::INVALID_EXPRESSION, "invalid loop variable").label(
                    &p.tree.file,
                    span,
                    "expected an identifier before `in`",
                ),
            );
        }
        control = Some(value);
    }
    let body = p.body("for");
    p.add(start, Stmt::Loop { control, body })
}

#[cfg(test)]
mod tests {
    use crate::testing;
    use crate::tests::dump_of;
    use crate::tests::fixed;
    use crate::tests::one_error;

    /// A `return` without a value needs only its `;`, and none as a block's
    /// tail: one missing at a line end is read past with a fix, one missing
    /// inside a line is reported.
    #[test]
    fn lone_return() {
        one_error(
            "fn f() {\n    return\n    let x = 1;\n}",
            "expected `;`, found `let`",
            Some("fn f() {\n    return;\n    let x = 1;\n}"),
        );
        one_error(
            "fn f() { return let x = 1; }",
            "expected `;`, found `let`",
            None,
        );
        assert!(testing::messages("fn f() { return }").is_empty());
    }

    #[test]
    fn parses_statements() {
        let text = "fn f() {
    let mut n: i32 = 0;
    let .{ x, y as z, ... } = point;
    const limit = 10;
    n = n + 1;
    n += 1 * 2;
    if n == 1 { } else if n == 2 { } else { }
    for { break; }
    for n < limit { continue; }
    for item in items { }
    for i, item in items { }
    for n { }
    for v in values { }
    { }
}
";
        let want = "module
  function declaration
    declared name f
    block
      let statement mut
        declared name n
        type name i32
        number literal 0
      destructure statement
        struct pattern
          field pattern
            field name x
          field pattern
            field name y
            declared name z
          rest pattern ...
        name reference point
      const declaration
        declared name limit
        number literal 10
      expression statement
        assign expression
          name reference n
          binary expression +
            name reference n
            number literal 1
      expression statement
        assign expression +
          name reference n
          binary expression *
            number literal 1
            number literal 2
      expression statement
        if expression
          binary expression ==
            name reference n
            number literal 1
          block { }
          if expression
            binary expression ==
              name reference n
              number literal 2
            block { }
            block expression
              block { }
      loop statement
        block
          expression statement
            break expression break
      loop statement
        binary expression <
          name reference n
          name reference limit
        block
          expression statement
            continue expression continue
      for in statement
        declared name item
        name reference items
        block { }
      for in statement
        declared name i
        declared name item
        name reference items
        block { }
      loop statement
        name reference n
        block { }
      for in statement
        declared name v
        name reference values
        block { }
      block expression
        block { }
";
        assert!(testing::messages(text).is_empty());
        assert_eq!(dump_of(text), want);
    }

    /// Recovery must read the same tree as the proposed edit.
    #[test]
    fn assignment_in_condition_is_read_as_equal_to() {
        for (condition, sure) in [
            ("a = b", true),
            ("a + b = c * d", true),
            ("(a && b) = (c || d)", true),
            ("a = b && c", false),
            ("a && b = c", false),
            ("a orelse b = c", false),
            ("a = b == c", false),
            ("a == b = c", false),
        ] {
            let text = format!("fn f() {{ if {condition} {{}} }}");
            let (tree, errors) = testing::parse_text(&text);
            assert_eq!(errors.len(), 1, "{text}: {errors:?}");
            let edited = fixed(&text, &errors[0]);
            assert_eq!(edited, text.replace(" = ", " == "));
            assert_eq!(crate::dump::dump(&tree, false), dump_of(&edited), "{text}");
            assert_eq!(errors[0].notes[0].has_sure_fix(), sure, "{text}");
        }
    }

    #[test]
    fn nested_assignments_do_not_compare() {
        let text = "fn f() {
            if test(a && b = c) {}
            if { a = b; true } {}
            if match a { _ => { true } && b = c } {}
        }";
        let errors = testing::messages(text);
        assert!(errors.is_empty(), "{errors:?}");
    }

    #[test]
    fn missing_operand_keeps_both_errors() {
        let (_, errors) = testing::parse_text("fn f() { if a = ; }");
        assert_eq!(errors.len(), 2, "{errors:?}");
        assert_eq!(errors[0].message, "expected `==` in condition, found `=`");
        assert!(!errors[0].notes[0].has_sure_fix());
        assert_eq!(errors[1].message, "expected expression, found `;`");
    }

    #[test]
    fn statement_errors() {
        for (text, message, fixed) in [
            (
                "if a = b {}",
                "expected `==` in condition, found `=`",
                Some("if a == b {}"),
            ),
            ("if a", "missing if body", None),
            ("if a {} else", "missing else body", None),
            ("for x in items", "missing for body", None),
            ("for a.b in x {}", "invalid loop variable", None),
            ("break outer;", "labeled break is not supported", None),
            (
                "let .{ a = b } = v;",
                "a destructure field is renamed with `as`",
                Some("let .{ a as b } = v;"),
            ),
            (
                "let .{ ..., a, ... } = v;",
                "one `...` stands for all the parts left out",
                Some("let .{ ..., a,  } = v;"),
            ),
            (
                "let (mut a, ..., [b, ...], ...) = t;",
                "one `...` stands for all the parts left out",
                Some("let (mut a, ..., [b, ...], ) = t;"),
            ),
            ("let (1, b) = t;", "`let` only takes values apart", None),
            ("let (mut _, b) = t;", "cannot make `_` mutable", None),
            ("let [mut ..., b] = t;", "cannot make `...` mutable", None),
            (
                "let (mut mut /* keep */ a, b) = t;",
                "`mut` is repeated",
                Some("let (mut /* keep */ a, b) = t;"),
            ),
            ("let (mut, b) = t;", "expected a name", None),
            (
                "let mut (a, [mut b, _]) = t;",
                "redundant `mut` on binding `b`",
                None,
            ),
            (
                "let .{ mut x as y } = p;",
                "put `mut` on the binding after `as`",
                None,
            ),
            (
                "let [a, Shape::Dot] = t;",
                "`let` only takes values apart",
                None,
            ),
            (
                "let .{ x as ?y } = t;",
                "`let` only takes values apart",
                None,
            ),
        ] {
            let fixed = fixed.map(|f| format!("fn f() {{ {f} }}"));
            one_error(&format!("fn f() {{ {text} }}"), message, fixed.as_deref());
        }
    }

    /// `unsafe` marks the statement after it, a block or a `let` too, and
    /// before `fn` the function.
    #[test]
    fn parses_unsafe() {
        let text = "unsafe fn f() {
    unsafe let n = p.*;
    unsafe { }
}
fn g() { }
";
        let want = "module
  function declaration unsafe
    declared name f
    block
      unsafe statement
        let statement
          declared name n
          dereference expression
            name reference p
      unsafe expression
        block expression
          block { }
  function declaration
    declared name g
    block { }
";
        assert_eq!(dump_of(text), want);
        assert_eq!(
            testing::messages("fn f() { unsafe fn g() {} }"),
            ["expected expression, found `fn`"]
        );
    }

    /// Assignment groups to the right, `- 1` continues the `if` across a
    /// line break, and `x` is the block's tail.
    #[test]
    fn parses_block_values() {
        let text = "fn f() {
    a = b = 1;
    let x = unsafe { p.* };
    if c { 1 } else { 2 }
    - 1;
    x
}
";
        let want = "module
  function declaration
    declared name f
    block
      expression statement
        assign expression
          name reference a
          assign expression
            name reference b
            number literal 1
      let statement
        declared name x
        unsafe expression
          block expression
            block
              dereference expression
                name reference p
      expression statement
        binary expression -
          if expression
            name reference c
            block
              number literal 1
            block expression
              block
                number literal 2
          number literal 1
      name reference x
";
        assert_eq!(dump_of(text), want);
    }
}
