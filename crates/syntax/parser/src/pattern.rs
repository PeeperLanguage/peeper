//! Patterns: what a `match` arm and a payload test and take apart, and
//! the smaller part of them a `let` takes apart into names.

use arena::Id;
use diagnostics::Diagnostic;
use diagnostics::fix::Confidence;
use source::Span;
use token::{Token, TokenKind};
use tree::ast::Pattern;
use tree::operators::Precedence;

use crate::is_name;
use crate::{ListSite, Parser};

/// A `let mut` applies to every name inside the pattern. Keep its span for
/// the diagnostic when a name also has its own `mut`.
#[derive(Clone, Copy)]
pub(crate) enum PatternSite {
    Let(Option<Span>),
    Match,
}

impl Parser {
    /// Reads `.{ a, b as c, ... }` or `::{ ... }` after a path.
    fn struct_pattern(&mut self, site: PatternSite) -> Id<Pattern> {
        let start = self.next().span.start; // `.` or `::`
        let mut has_rest = false;
        let fields = self.delimited(
            TokenKind::LeftBrace,
            TokenKind::RightBrace,
            ListSite::Plain,
            |kind| is_name(kind) || matches!(kind, TokenKind::Ellipsis | TokenKind::Mut),
            |p| {
                let (field_token, mutable) = p.pattern_start(site);
                if field_token.kind == TokenKind::Ellipsis {
                    return p.rest_pattern(&mut has_rest);
                }
                let field = p.name();
                let mut pattern = None;
                let t = p.tok();
                if t.kind == TokenKind::As || t.kind == TokenKind::Assign {
                    p.next();
                    if t.kind == TokenKind::Assign {
                        let fix = p.fix(t.span, "as");
                        let help = format!("write `{} as name`", p.text(field_token));
                        p.repair(
                            Diagnostic::new(
                                diagnostics::EXPECTED_TOKEN,
                                "a destructure field is renamed with `as`",
                            )
                            .label(&p.tree.file, t.span, "")
                            .fix(
                                help,
                                vec![fix],
                                Confidence::Automatic,
                            ),
                        );
                    }
                    pattern = Some(p.pattern(site, None));
                } else if mutable {
                    // `mut x` binds the same name as `x as mut x`.
                    pattern = Some(p.tree.add(Pattern::Binding { mutable }, field.span));
                }
                p.add(field_token.span.start, Pattern::Field { field, pattern })
            },
        );
        self.add(start, Pattern::Struct(fields))
    }

    fn array_pattern(&mut self, site: PatternSite) -> Id<Pattern> {
        let start = self.tok().span.start;
        let mut has_rest = false;
        let elements = self.delimited(
            TokenKind::LeftBracket,
            TokenKind::RightBracket,
            ListSite::Plain,
            starts_part,
            |p| p.pattern(site, Some(&mut has_rest)),
        );
        self.add(start, Pattern::Array(elements))
    }

    /// `(pattern)` groups one pattern. A comma or `...` makes it a tuple.
    fn parenthesized_pattern(&mut self, site: PatternSite) -> Id<Pattern> {
        let start = self.tok().span.start;
        let mut has_rest = false;
        let (pattern, _) = self.parenthesized(
            starts_part,
            |p| p.pattern(site, Some(&mut has_rest)),
            Pattern::Tuple,
        );
        if matches!(self.tree.patterns[pattern], Pattern::Rest) {
            let parts = self.tree.children.lists.add(&[pattern.into()]);
            return self.add(start, Pattern::Tuple(parts));
        }
        pattern
    }

    /// Each list has its own `...`, even when lists nest.
    fn rest_pattern(&mut self, has_rest: &mut bool) -> Id<Pattern> {
        let span = self.next().span;
        if *has_rest {
            let fix = self.fix(span, "");
            self.repair(
                Diagnostic::new(
                    diagnostics::EXPECTED_TOKEN,
                    "one `...` stands for all the parts left out",
                )
                .label(&self.tree.file, span, "")
                .fix("remove this `...`", vec![fix], Confidence::Automatic),
            );
        }
        *has_rest = true;
        self.tree.add(Pattern::Rest, span)
    }

    /// The first token after any `mut` and whether the name it gives is mutable.
    #[inline(always)]
    fn pattern_start(&mut self, site: PatternSite) -> (Token, bool) {
        let t = self.tok();
        if t.kind != TokenKind::Mut {
            return (t, matches!(site, PatternSite::Let(Some(_))));
        }
        let marker = self.mut_keyword();
        let name = self.tok();
        let mutable = self.binding_mutability(site, marker, name);
        (name, mutable)
    }

    /// Checks an explicit `mut` on a name or shorthand field.
    fn binding_mutability(&mut self, site: PatternSite, marker: Span, name: Token) -> bool {
        let message = match (site, name.kind) {
            (PatternSite::Match, _) => "`mut` in a pattern requires `let`",
            (_, TokenKind::Underscore | TokenKind::Ellipsis) => {
                let message = format!("cannot make `{}` mutable", self.text(name));
                self.repair(
                    Diagnostic::new(diagnostics::INVALID_EXPRESSION, message)
                        .label(&self.tree.file, marker, "")
                        .label(&self.tree.file, name.span, "binds no name")
                        .fix(
                            "remove `mut`",
                            vec![self.remove_keyword(marker)],
                            Confidence::Automatic,
                        ),
                );
                return false;
            }
            (_, TokenKind::Ident) if self.ahead(1).kind == TokenKind::As => {
                "put `mut` on the binding after `as`"
            }
            (PatternSite::Let(None), TokenKind::Ident) => return true,
            (PatternSite::Let(Some(outer)), TokenKind::Ident) => {
                let message = format!("redundant `mut` on binding `{}`", self.text(name));
                self.repair(
                    Diagnostic::new(diagnostics::INVALID_EXPRESSION, message)
                        .label(&self.tree.file, marker, "already mutable")
                        .label(&self.tree.file, outer, "makes all bindings mutable")
                        .fix(
                            "remove the inner `mut` to keep all bindings mutable",
                            vec![self.remove_keyword(marker)],
                            Confidence::Manual,
                        )
                        .fix(
                            "remove the outer `mut` to make only explicitly marked bindings mutable",
                            vec![self.remove_keyword(outer)],
                            Confidence::Manual,
                        ),
                );
                return true;
            }
            (_, kind) if starts_pattern(kind) => "`mut` must precede a binding name",
            _ => return false, // The pattern reader reports the missing name.
        };
        let error = Diagnostic::new(diagnostics::INVALID_EXPRESSION, message);
        self.repair(error.label(&self.tree.file, marker, ""));
        false
    }

    /// Reads a path written as in an expression, perhaps followed by an
    /// inner pattern, `::(pattern)` or `::{ fields }`; what the path names,
    /// an enum case, the checker finds.
    fn path_pattern(&mut self) -> Id<Pattern> {
        let start = self.tok().span.start;
        let path = self.expression_path();
        let inner = match (self.at(TokenKind::ColonColon), self.ahead(1).kind) {
            (true, TokenKind::LeftBrace) => Some(self.struct_pattern(PatternSite::Match)),
            (true, TokenKind::LeftParen) => {
                self.next();
                Some(self.parenthesized_pattern(PatternSite::Match))
            }
            _ => None,
        };
        self.add(start, Pattern::Path { path, inner })
    }

    /// Only `match` can test a value. In a `let`, read such a test for
    /// recovery and report it at its own span.
    /// A tuple or array passes its own `has_rest` to check `...` as it goes.
    pub(crate) fn pattern(
        &mut self,
        site: PatternSite,
        has_rest: Option<&mut bool>,
    ) -> Id<Pattern> {
        source::grow_stack(|| {
            let (t, mutable) = self.pattern_start(site);
            if t.kind == TokenKind::Ellipsis
                && let Some(has_rest) = has_rest
            {
                return self.rest_pattern(has_rest);
            }
            match t.kind {
                TokenKind::Underscore => {
                    self.next();
                    self.add(t.span.start, Pattern::Wildcard)
                }
                TokenKind::Dot => self.struct_pattern(site),
                TokenKind::LeftBracket => self.array_pattern(site),
                TokenKind::LeftParen => self.parenthesized_pattern(site),
                TokenKind::Ident
                    if !matches!(self.ahead(1).kind, TokenKind::ColonColon | TokenKind::Less) =>
                {
                    self.next();
                    self.tree.add(Pattern::Binding { mutable }, t.span)
                }
                kind if matches!(site, PatternSite::Let(_)) && starts_pattern(kind) => {
                    let test = self.pattern(PatternSite::Match, None);
                    let span = self.tree.patterns.span(test);
                    self.repair(
                        Diagnostic::new(
                            diagnostics::INVALID_EXPRESSION,
                            "`let` only takes values apart",
                        )
                        .label(&self.tree.file, span, "")
                        .help("to test a value, use `match`"),
                    );
                    self.add(t.span.start, Pattern::Invalid)
                }
                _ if matches!(site, PatternSite::Let(_)) => {
                    self.fail(
                        Diagnostic::new(diagnostics::EXPECTED_TOKEN, "expected a name")
                            .label(&self.tree.file, t.span, "")
                            .help("write a name, `_`, `( )`, `[ ]` or `.{ }`"),
                    );
                    self.add(self.here().start, Pattern::Invalid)
                }
                TokenKind::Question | TokenKind::QuestionQuestion => {
                    self.next();
                    let inner = self.pattern(site, None);
                    // `??` is one token holding two markers: an optional
                    // holding one.
                    let inner = if t.kind == TokenKind::QuestionQuestion {
                        self.add(t.span.start + 1, Pattern::Present(inner))
                    } else {
                        inner
                    };
                    self.add(t.span.start, Pattern::Present(inner))
                }
                TokenKind::None => {
                    self.next();
                    self.add(t.span.start, Pattern::None)
                }
                TokenKind::Ident => self.path_pattern(),
                kind if starts_value(kind) => {
                    let value = self.expr(Precedence::Prefix);
                    self.add(t.span.start, Pattern::Value(value))
                }
                _ => {
                    self.fail(
                        Diagnostic::new(
                            diagnostics::EXPECTED_TOKEN,
                            "expected a pattern",
                        )
                        .label(&self.tree.file, t.span, "")
                        .help("write `_`, a name, a literal, `.{ field }`, `none`, `?pattern`, or a case"),
                    );
                    self.add(self.here().start, Pattern::Invalid)
                }
            }
        })
    }
}

/// A tuple or array part can also skip unlisted elements.
fn starts_part(kind: TokenKind) -> bool {
    starts_pattern(kind) || matches!(kind, TokenKind::Ellipsis | TokenKind::Mut)
}

/// Whether a token of the kind `kind` starts a pattern `Parser::pattern`
/// reads.
pub(crate) const fn starts_pattern(kind: TokenKind) -> bool {
    starts_value(kind)
        || matches!(
            kind,
            TokenKind::Question
                | TokenKind::QuestionQuestion
                | TokenKind::None
                | TokenKind::Underscore
                | TokenKind::Dot
                | TokenKind::LeftBracket
                | TokenKind::LeftParen
                | TokenKind::Ident
        )
}

/// Whether a token of the kind `kind` starts a literal value a pattern
/// matches: `1`, `-1`, `'a'`, `b'a'`, `"text"`, `c"text"`, `true`, `false`.
const fn starts_value(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Number
            | TokenKind::Minus
            | TokenKind::Char
            | TokenKind::ByteChar
            | TokenKind::String
            | TokenKind::CString
            | TokenKind::True
            | TokenKind::False
    )
}
