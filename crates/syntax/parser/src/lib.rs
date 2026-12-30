//! Builds the syntax tree of one file: imports; functions, constants, structs,
//! enums, interfaces and type aliases with their doc comments and attributes;
//! and every type, statement, pattern and expression.
//!
//! A node's span runs from the token that begins it to the end of the last
//! token read for it. A missing name or expression is an empty span there.
//!
//! One mistake gives one error. After an error the parser is recovering: it
//! reports nothing more until it is in step with the source again, at the next
//! `;`, the `}` closing the block, or a keyword starting a statement or
//! declaration (see `sync`).
//!
//! The parser is recursive. The rules that nest (`expr`, `type_expr`, `stmt`,
//! `if_statement`, `case_pattern`) run inside `source::grow_stack`, which moves to a new
//! stack segment when little stack is left, so no nesting depth overflows the
//! stack.

mod concepts;
mod declaration;
mod expression;
mod pattern;
mod statement;
mod types;

#[cfg(test)]
mod dump;
#[cfg(test)]
mod testing;

use std::num::NonZeroU32;
use std::ops::Range;
use std::sync::Arc;

use arena::{Id, List, Node};
use diagnostics::Diagnostic;
use diagnostics::fix::Confidence;
use diagnostics::fix::Fix;
use source::{Origin, Owner, SourceFile, Span};
use token::{Token, TokenKind};
use tree::ast::{Ident, Tree};
use tree::operators::{BinaryOp, Precedence};

use crate::declaration::DeclarationRule;
use crate::expression::{AfterPathRule, InfixRule, PrefixRule};
use crate::statement::StatementRule;
use crate::types::TypeStartRule;

/// The rules of each token, indexed by token kind. A token without a prefix
/// rule cannot begin an expression; a token without an infix rule never
/// continues one. `binary` holds the same operation for `+` and `+=`,
/// and none for plain `=`. A statement or declaration rule reads what its
/// keyword begins. Other tokens start expression statements. Two rules
/// for the same token in the same position fail the build.
pub(crate) struct Rules {
    prefix: [Option<PrefixRule>; 256],
    /// After a path, indexed by the second of the two tokens there, the
    /// rule that reads them when the first is the one paired with it
    /// (`Point::{` begins a struct literal, `Shape::Circle::(` a case).
    after_path: [Option<(TokenKind, AfterPathRule)>; 256],
    infix: [Option<(Precedence, InfixRule)>; 256],
    binary: [Option<BinaryOp>; 256],
    statements: [Option<StatementRule>; 256],
    block_expressions: [bool; 256],
    declarations: [Option<DeclarationRule>; 256],
    /// The type each token begins (`struct { ... }`, `[4]T`), read after the
    /// token; a declaration of one by its keyword (`struct Name { ... }`)
    /// reads it after the name (`type_decl`).
    type_starts: [Option<TypeStartRule>; 256],
    /// Whether a token begins a type and no value (`type_only`).
    only_types: [bool; 256],
}

impl Rules {
    /// A table with no rules.
    const fn empty() -> Rules {
        Rules {
            prefix: [None; 256],
            after_path: [None; 256],
            infix: [None; 256],
            binary: [None; 256],
            statements: [None; 256],
            block_expressions: [false; 256],
            declarations: [None; 256],
            type_starts: [None; 256],
            only_types: [false; 256],
        }
    }

    /// Reads the statement the keyword `kind` begins with `read`.
    pub(crate) const fn statement(&mut self, kind: TokenKind, read: StatementRule) {
        assert!(
            self.statements[kind as usize].is_none(),
            "two rules begin a statement with one token"
        );
        self.statements[kind as usize] = Some(read);
    }

    /// Reads the declaration `kind` begins with `read`.
    pub(crate) const fn declaration(&mut self, kind: TokenKind, read: DeclarationRule) {
        assert!(
            self.declarations[kind as usize].is_none(),
            "two rules begin a declaration with one token"
        );
        self.declarations[kind as usize] = Some(read);
    }

    /// Reads the type the token `kind` begins with `read`. A token
    /// `Parser::type_expr` has an arm for cannot be one: it reads those
    /// first.
    pub(crate) const fn type_start(&mut self, kind: TokenKind, read: TypeStartRule) {
        assert!(
            !types::starts_type_expr_arm(kind) && self.type_starts[kind as usize].is_none(),
            "two rules begin a type with one token"
        );
        self.type_starts[kind as usize] = Some(read);
    }

    /// Reads the type the token `kind` begins with `read`, a token that
    /// begins no value: where a value could go it is a type too
    /// (`types::type_value`).
    pub(crate) const fn type_only(&mut self, kind: TokenKind, read: TypeStartRule) {
        self.type_start(kind, read);
        self.prefix(kind, types::type_value);
        self.only_types[kind as usize] = true;
    }

    /// Reads with `read` what a path continues with when the token after it
    /// is `first` and the next one `second`.
    pub(crate) const fn after_path(
        &mut self,
        first: TokenKind,
        second: TokenKind,
        read: AfterPathRule,
    ) {
        assert!(
            self.after_path[second as usize].is_none(),
            "two rules continue a path with one pair of tokens"
        );
        self.after_path[second as usize] = Some((first, read));
    }
}

/// Every token's rules, built once, when the compiler is: two rules for one
/// token fail the build.
static RULES: Rules = {
    let mut rules = Rules::empty();
    expression::expression_rows(&mut rules);
    statement::statement_rows(&mut rules);
    declaration::declaration_rows(&mut rules);
    concepts::arrays::rows(&mut rules);
    concepts::chars::rows(&mut rules);
    concepts::enums::rows(&mut rules);
    concepts::interfaces::rows(&mut rules);
    concepts::leaving::rows(&mut rules);
    concepts::matching::rows(&mut rules);
    concepts::optionals::rows(&mut rules);
    concepts::pipes::rows(&mut rules);
    concepts::printing::rows(&mut rules);
    concepts::ranges::rows(&mut rules);
    concepts::raw_pointers::rows(&mut rules);
    concepts::structs::rows(&mut rules);
    rules
};

/// Returns the syntax tree of `file` and the lexical and syntax errors in it.
pub fn parse(file: &Arc<SourceFile>) -> (Tree, Vec<Diagnostic>) {
    let (tokens, errors) = lexer::scan(file);
    let mut p = Parser {
        tree: Tree::new(file.clone()),
        tokens,
        pos: 0,
        last_end: 0,
        condition_start: None,
        lex_errors: 0..errors.len(),
        errors,
        recovering: false,
        list_items: Vec::new(),
    };
    p.tree.complete = true;
    p.module();
    p.tree.complete &= p.lex_errors.is_empty();
    (p.tree, p.errors)
}

/// Which separators can be recovered in a comma-separated list.
pub(crate) enum ListSite {
    Plain,
    Declaration,
    Parameters,
}

pub(crate) struct Parser {
    pub tree: Tree, // the tree being built
    tokens: Vec<Token>,
    pos: usize,
    last_end: u32, // end of the last token read
    /// Start of the current `if` condition, to distinguish a comparison
    /// of the whole condition from one inside a larger expression.
    condition_start: Option<u32>,
    errors: Vec<Diagnostic>,
    lex_errors: Range<usize>, // lexer errors not yet covered by a syntax node
    recovering: bool,         // an error was reported and the parser is not yet in step again
    list_items: Vec<NonZeroU32>, // the items of the lists being read, innermost last
}

impl Parser {
    /// The index of the current token: the next one that is not a doc comment.
    /// Doc comments are read only where a declaration may begin (see
    /// `doc_comment`); everywhere else the parser looks past them.
    fn current(&self) -> usize {
        let mut i = self.pos;
        while self.tokens[i].kind == TokenKind::DocComment {
            i += 1;
        }
        i
    }

    pub(crate) fn tok(&self) -> Token {
        self.tokens[self.current()]
    }

    pub(crate) fn at(&self, kind: TokenKind) -> bool {
        self.tok().kind == kind
    }

    /// The token `n` tokens after the current one, or the end of file past the
    /// end.
    pub(crate) fn ahead(&self, mut n: usize) -> Token {
        let mut i = self.current();
        while n > 0 && self.tokens[i].kind != TokenKind::Eof {
            i += 1;
            while self.tokens[i].kind == TokenKind::DocComment {
                i += 1;
            }
            n -= 1;
        }
        self.tokens[i]
    }

    pub(crate) fn next(&mut self) -> Token {
        self.pos = self.current();
        let t = self.tokens[self.pos];
        if t.kind != TokenKind::Eof {
            self.pos += 1;
            self.last_end = t.span.end;
        }
        t
    }

    /// An empty span at the end of what was read.
    pub(crate) fn here(&self) -> Span {
        Span::at(self.last_end as usize)
    }

    fn line(&self, offset: u32) -> usize {
        self.tree.file.line(offset as usize)
    }

    fn text(&self, t: Token) -> &str {
        self.tree.file.slice(t.span)
    }

    /// Keep words separate when replacing a token (`x=y` → `x as y`) or
    /// removing one (`return+x` → `return x`).
    pub(crate) fn fix(&self, span: Span, replacement: &str) -> Fix {
        let text = &self.tree.file.text;
        let word = |c: char| c == '_' || c.is_alphanumeric();
        let left = text[..span.start as usize].ends_with(word);
        let right = text[span.end as usize..].starts_with(word);
        let mut new_text = String::new();
        if left && (replacement.starts_with(word) || replacement.is_empty() && right) {
            new_text.push(' ');
        }
        new_text.push_str(replacement);
        if right && replacement.ends_with(word) {
            new_text.push(' ');
        }
        Fix {
            at: Origin {
                owner: Owner::File(self.tree.file.clone()),
                span,
            },
            new_text,
        }
    }

    /// Leave following comments and line breaks in place.
    pub(crate) fn remove_keyword(&self, mut span: Span) -> Fix {
        let bytes = self.tree.file.text.as_bytes();
        while matches!(bytes.get(span.end as usize), Some(b' ' | b'\t')) {
            span.end += 1;
        }
        self.fix(span, "")
    }

    /// Adds `node`, spanning from `start`, where the token beginning it was, to
    /// the end of the last token read. A node that read nothing (its start lies
    /// past what was read) is an empty span at the read position.
    pub(crate) fn add<T: Node<Container = Tree>>(&mut self, start: u32, node: T) -> Id<T> {
        let span = Span::new(start.min(self.last_end) as usize, self.last_end as usize);
        self.tree.add(node, span)
    }

    /// One token can contain several lexer errors. Any earlier error that
    /// no token covered means the lexer skipped text.
    fn lexer_reported(&mut self, start: u32, end: u32) -> bool {
        let mut reported = false;
        for error in &self.errors[self.lex_errors.clone()] {
            let span = error.labels[0].at.span;
            if span.end > end {
                break;
            }
            self.lex_errors.start += 1;
            if span.start < start {
                self.tree.complete = false;
            } else {
                reported = true;
            }
        }
        reported
    }

    /// Reports a mistake the parser cannot read past, and starts recovering.
    /// Nothing is reported while recovering already, or when a lexical error lies
    /// between the last token read and the current one: an illegal character
    /// makes no token, so the parser's error would only repeat it.
    pub(crate) fn fail(&mut self, d: Diagnostic) {
        if !self.recovering && !self.lexer_reported(self.last_end, self.tok().span.start) {
            self.errors.push(d);
        }
        self.recovering = true;
        self.tree.complete = false; // `sync` skips what follows
    }

    /// Reports a mistake the parser reads past as if the missing token were
    /// there, so it stays in step and goes on reporting.
    pub(crate) fn repair(&mut self, d: Diagnostic) {
        if !self.recovering {
            self.errors.push(d);
        }
    }

    pub(crate) fn expect(&mut self, kind: TokenKind) -> Option<Token> {
        if self.at(kind) {
            return Some(self.next());
        }
        let d = self.missing(kind);
        self.fail(d);
        None
    }

    /// "expected `kind`, found" the current token, without a label.
    fn expected(&self, kind: TokenKind) -> Diagnostic {
        Diagnostic::new(
            diagnostics::EXPECTED_TOKEN,
            format!(
                "expected `{}`, found `{}`",
                kind.text(),
                self.tok().kind.text()
            ),
        )
    }

    /// Describes `kind` missing before the current token. A missing closer
    /// belongs at the end of the text read so far, and so does any token when
    /// the current one is on a later line: the error points there and, when
    /// `kind` has one fixed spelling, offers to insert it. Otherwise it points at
    /// the token found. The line decides only where the error points, never how
    /// parsing goes on.
    fn missing(&self, kind: TokenKind) -> Diagnostic {
        let t = self.tok();
        let d = self.expected(kind);
        let closer = matches!(
            kind,
            TokenKind::RightParen
                | TokenKind::RightBracket
                | TokenKind::RightBrace
                | TokenKind::Greater
        );
        if self.last_end == 0 || !closer && self.line(t.span.start) == self.line(self.last_end) {
            return d.label(
                &self.tree.file,
                t.span,
                format!("expected `{}` here", kind.text()),
            );
        }
        let d = d.label(&self.tree.file, self.here(), "");
        // only a keyword or an operator has one text to insert
        if !token::KEYWORDS.contains(&kind) && !token::OPERATORS.contains(&kind) {
            return d;
        }
        let text = kind.text();
        d.fix(
            format!("add missing `{text}`"),
            vec![self.fix(self.here(), text)],
            Confidence::Automatic,
        )
    }

    /// Reads the token closing what `open` opened. When that closer comes later
    /// at this depth, what stands before it cannot be in the list: that is
    /// reported, and parsing skips to the closer. Otherwise the closer is
    /// missing, and the error also marks `open` if it is on an earlier line.
    pub(crate) fn close(&mut self, kind: TokenKind, open: Token) {
        if self.at(kind) {
            self.next();
            return;
        }
        let i = self.closer_ahead();
        if self.tokens[i].kind == kind {
            let d = self.expected(kind);
            self.fail(d.label(&self.tree.file, self.tok().span, "this cannot be here"));
            while self.current() < i {
                self.next();
            }
            self.next();
            return;
        }
        let mut d = self.missing(kind);
        if self.line(open.span.start) < self.line(d.labels[0].at.span.start) {
            d = d.label(
                &self.tree.file,
                open.span,
                format!("this `{}` is still open", open.kind.text()),
            );
        }
        self.fail(d);
    }

    /// Skips to where parsing can go on after an error: past the next `;`, or up
    /// to a `}` closing the current block, a keyword that starts a statement, or
    /// the end of file. Brackets opened on the way are skipped whole, and a stray
    /// closing `)` or `]` is skipped. Passing a `;` puts the parser in step again.
    pub(crate) fn sync(&mut self) {
        let mut depth = 0usize;
        while !self.at(TokenKind::Eof) {
            match self.tok().kind {
                TokenKind::LeftParen | TokenKind::LeftBracket | TokenKind::LeftBrace => depth += 1,
                TokenKind::RightParen | TokenKind::RightBracket => depth = depth.saturating_sub(1),
                TokenKind::RightBrace => {
                    if depth == 0 {
                        return;
                    }
                    depth -= 1;
                }
                TokenKind::Semicolon if depth == 0 => {
                    self.next();
                    self.recovering = false;
                    return;
                }
                kind if depth == 0 && starts_statement(kind) => return,
                _ => {}
            }
            self.next();
        }
    }

    /// Reads the items of a list up to `close`, separated by commas. `item`
    /// reads one item and `starts_item` tells whether a token can begin one.
    /// Extra commas are accepted (they are a matter of style, left to a lint).
    /// Definite separator fixes are grouped once per list. Ambiguous
    /// parameter separators need an individual choice.
    ///   - an item that follows another without a comma, when the list's own
    ///     close comes next at this depth;
    ///   - a `;` between the items of a `{ }` list: always in a declaration's
    ///     body (`ListSite::Declaration`), and in an expression's braces when they end
    ///     the expression (`;`, `,` or `)` follows the `}`).
    fn items<T>(
        &mut self,
        close: TokenKind,
        site: ListSite,
        starts_item: fn(TokenKind) -> bool,
        mut item: impl FnMut(&mut Self) -> Id<T>,
    ) -> List<T> {
        let mark = self.list_items.len();
        let mut missing = Vec::new();
        let mut semicolons = Vec::new();
        loop {
            while self.at(TokenKind::Comma) {
                self.next();
            }
            if !starts_item(self.tok().kind) {
                break; // neither the close nor the end of file starts an item
            }
            let start = self.pos;
            let id = item(self);
            self.list_items.push(id.into());
            let t = self.tok();
            if t.kind == TokenKind::Comma {
                continue;
            }
            if t.kind == TokenKind::Semicolon
                && close == TokenKind::RightBrace
                && self.semicolon_separates(matches!(site, ListSite::Declaration))
            {
                let text = if self.ahead(1).kind == TokenKind::RightBrace {
                    ""
                } else {
                    ","
                };
                semicolons.push(self.fix(t.span, text));
                self.next();
                continue;
            }
            // `>` is no bracket the closer scan follows; in `<T U>` the next name
            // can only be another item.
            if starts_item(t.kind)
                && (close == TokenKind::Greater || self.tokens[self.closer_ahead()].kind == close)
            {
                if matches!(site, ListSite::Parameters) && self.report_ambiguous_parameter(start) {
                    continue;
                }
                missing.push(self.fix(self.here(), ","));
                continue;
            }
            break;
        }
        if !missing.is_empty() {
            let help = if missing.len() > 1 {
                "add the missing commas"
            } else {
                "add missing `,`"
            };
            let d = Diagnostic::new(diagnostics::EXPECTED_TOKEN, "expected `,`").label(
                &self.tree.file,
                missing[0].at.span,
                "",
            );
            self.repair(d.fix(help, missing, Confidence::Automatic));
        }
        if !semicolons.is_empty() {
            let d = Diagnostic::new(
                diagnostics::EXPECTED_TOKEN,
                "expected `,` between items, found `;`",
            )
            .label(&self.tree.file, semicolons[0].at.span, "");
            self.repair(d.fix("separate items with `,`", semicolons, Confidence::Automatic));
        }
        self.finish_list(mark)
    }

    /// Reads `open`, the items of a list up to `close` (see `items`), and
    /// `close`. A missing `open` is reported and gives an empty list.
    pub(crate) fn delimited<T>(
        &mut self,
        open: TokenKind,
        close: TokenKind,
        site: ListSite,
        starts_item: fn(TokenKind) -> bool,
        item: impl FnMut(&mut Self) -> Id<T>,
    ) -> List<T> {
        let Some(open) = self.expect(open) else {
            return List::EMPTY;
        };
        let items = self.items(close, site, starts_item, item);
        self.close(close, open);
        items
    }

    /// Reads `( item )`, which gives the item, or `( item, ... )`, the items
    /// of a tuple, which `tuple` makes one node of: a `,` after a lone item
    /// makes it a tuple of one part. `( )` reads one item, which reports it
    /// missing. With it, whether the parentheses made the tuple: a group's
    /// item may be a tuple of its own (`((1, 2))`).
    pub(crate) fn parenthesized<T: Node<Container = Tree>>(
        &mut self,
        starts_item: fn(TokenKind) -> bool,
        mut item: impl FnMut(&mut Self) -> Id<T>,
        tuple: fn(List<T>) -> T,
    ) -> (Id<T>, bool) {
        let open = self.next();
        if !starts_item(self.tok().kind) {
            let missing = item(self);
            self.close(TokenKind::RightParen, open);
            return (missing, false);
        }
        let items = self.items(
            TokenKind::RightParen,
            ListSite::Plain,
            starts_item,
            &mut item,
        );
        let last = self.tokens[self.pos - 1].kind;
        self.close(TokenKind::RightParen, open);
        if items.len() > 1 || last == TokenKind::Comma {
            return (self.add(open.span.start, tuple(items)), true);
        }
        let only = self.tree.children.lists.items(items).next();
        (only.expect("an item starts here"), false)
    }

    /// Moves the ids that `list_items` holds from `mark` on into a list.
    fn finish_list<T>(&mut self, mark: usize) -> List<T> {
        let list = self.tree.children.lists.add(&self.list_items[mark..]);
        self.list_items.truncate(mark);
        list
    }

    /// Whether the `;` at the current token stands for a `,` in a `{ }` list
    /// (see `items`): the list's `}` comes next at this depth, and the list is a
    /// declaration's body or `;`, `,` or `)` follows the `}`.
    fn semicolon_separates(&self, in_declaration: bool) -> bool {
        let i = self.closer_ahead();
        if self.tokens[i].kind != TokenKind::RightBrace {
            return false;
        }
        in_declaration
            || matches!(
                self.tokens[(i + 1).min(self.tokens.len() - 1)].kind,
                TokenKind::Semicolon | TokenKind::Comma | TokenKind::RightParen
            )
    }

    /// The index of the first closing bracket ahead at the current depth, or of
    /// the end of file when there is none.
    fn closer_ahead(&self) -> usize {
        let mut depth = 0usize;
        for (i, t) in self.tokens.iter().enumerate().skip(self.pos) {
            match t.kind {
                TokenKind::LeftParen | TokenKind::LeftBracket | TokenKind::LeftBrace => depth += 1,
                TokenKind::RightParen | TokenKind::RightBracket | TokenKind::RightBrace => {
                    if depth == 0 {
                        return i;
                    }
                    depth -= 1;
                }
                _ => {}
            }
        }
        self.tokens.len() - 1
    }

    /// Reads a name; a missing one is empty, where it should be.
    pub(crate) fn name(&mut self) -> Ident {
        let span = match self.expect(TokenKind::Ident) {
            Some(t) => t.span,
            None => self.here(),
        };
        Ident { span }
    }

    /// Reads the `;` that closes a statement, which puts the parser in step
    /// again. A `;` missing at the end of a line, before what starts the next
    /// statement or closes the block, is read as if it were there: nothing
    /// needs skipping. Otherwise the parser skips to where parsing can go on.
    pub(crate) fn end(&mut self) {
        if self.at(TokenKind::Semicolon) {
            self.next();
            self.recovering = false;
            return;
        }
        let t = self.tok();
        let next_line = self.line(t.span.start) > self.line(self.last_end);
        let next_starts = matches!(
            t.kind,
            TokenKind::RightBrace | TokenKind::Eof | TokenKind::Ident
        ) || starts_statement(t.kind);
        if next_line && next_starts {
            let d = self.missing(TokenKind::Semicolon);
            self.repair(d);
            self.recovering = false;
            return;
        }
        self.expect(TokenKind::Semicolon);
        self.sync();
    }
}

/// Whether `kind` begins a statement or declaration wherever it appears, so
/// parsing is in step again there.
fn starts_statement(kind: TokenKind) -> bool {
    statement::is_statement_keyword(kind)
        || declaration::starts_declaration(kind)
        || concepts::leaving::is_leaving_keyword(kind)
}

pub(crate) fn is_name(kind: TokenKind) -> bool {
    kind == TokenKind::Ident
}

#[cfg(test)]
mod tests;
