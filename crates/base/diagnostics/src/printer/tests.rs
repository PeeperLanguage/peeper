use super::*;

use source::Origin;

use crate::Code;
use crate::IMPLICIT_RETURN;
use crate::UNDEFINED_NAME;
use crate::colors::BOLD_RED;
use crate::fix::Confidence;

fn span(file: &SourceFile, text: &str) -> Span {
    let start = file.text.find(text).unwrap();
    Span::new(start, start + text.len())
}

fn edit(file: &Arc<SourceFile>, span: Span, text: &str) -> Fix {
    Fix {
        at: Origin {
            owner: file.into(),
            span,
        },
        new_text: text.into(),
    }
}

fn render(diagnostics: &[Diagnostic]) -> String {
    let mut out = Vec::new();
    print(&mut out, diagnostics, &SourceMap::new(Vec::new()), None).unwrap();
    String::from_utf8(out).unwrap()
}

fn no_tokens(_: &Arc<SourceFile>) -> Vec<(Span, Option<Highlight>)> {
    Vec::new()
}

fn code(id: &'static str, severity: Severity) -> Code {
    Code { id, severity }
}

#[test]
fn two_files() {
    let main = Arc::new(SourceFile::new(
        "src/main.peep",
        "fn main() -> i32 {\n    global::exit(0);\n}\n",
    ));
    let global = Arc::new(SourceFile::new(
        "lib/global.peep",
        "#[extern(\"exit\")]\nfn exit(code: i32);\n",
    ));
    let d = Diagnostic::new(
        code("M0004", Severity::Error),
        "`exit` is not exported from `global`",
    )
    .label(
        &main,
        span(&main, "global::exit"),
        "use of unexported symbol",
    )
    .label(
        &global,
        {
            let s = span(&global, "exit(");
            Span::new(s.start as usize, s.end as usize - 1)
        },
        "defined here",
    )
    .note("symbols with uppercase are exported otherwise private");
    let want = "[M0004]: `exit` is not exported from `global`
  --> src/main.peep:2:5
  | 
1 | fn main() -> i32 {
2 |     global::exit(0);
  |     ^^^^^^^^^^^^ use of unexported symbol

  --> lib/global.peep:2:4
  | 
1 | #[extern(\"exit\")]
2 | fn exit(code: i32);
  |    ---- defined here
  | 
  = note: symbols with uppercase are exported otherwise private

Compilation failed with 1 error(s)
";
    assert_eq!(render(&[d]), want);
}

/// A sure fix is labeled `fix`; a guess and plain advice stay `help`.
#[test]
fn fix_and_help_labels() {
    let file = Arc::new(SourceFile::new("a.peep", "cout\n"));
    let at = span(&file, "cout");
    let d = Diagnostic::new(code("T0002", Severity::Error), "unknown name `cout`")
        .label(&file, at, "")
        .fix(
            "did you mean `count`?",
            vec![edit(&file, at, "count")],
            Confidence::Manual,
        )
        .help("declare it first");
    let got = render(&[d]);
    assert!(got.contains("= help: did you mean `count`?"), "{got}");
    assert!(got.contains("= help: declare it first"), "{got}");
    assert!(!got.contains("= fix:"), "{got}");
}

#[test]
fn fix_with_preview() {
    let file = Arc::new(SourceFile::new(
        "a.peep",
        "struct S {\n    value: i32,\n}\n",
    ));
    let comma = span(&file, ",");
    let d = Diagnostic::new(
        code("S0001", Severity::Info),
        "trailing comma is unnecessary",
    )
    .label(&file, comma, "")
    .fix(
        "remove this comma",
        vec![edit(&file, comma, "")],
        Confidence::Automatic,
    );
    let want = "[S0001]: trailing comma is unnecessary
  --> a.peep:2:15
  | 
1 | struct S {
2 |     value: i32,
  |               ^
  | 
  = fix: remove this comma
  | 
  |     value: i32,
  |               -
2 |     value: i32

";
    assert_eq!(render(&[d]), want);
}

#[test]
fn inserted_text_is_marked() {
    let file = Arc::new(SourceFile::new("a.peep", "let a = 1\n"));
    let at = Span::at(9);
    let d = Diagnostic::new(code("P0002", Severity::Error), "expected `;`")
        .label(&file, at, "")
        .fix(
            "add missing `;`",
            vec![edit(&file, at, ";")],
            Confidence::Automatic,
        );
    let mut out = Vec::new();
    print(
        &mut out,
        &[d],
        &SourceMap::new(Vec::new()),
        Some(&no_tokens),
    )
    .unwrap();
    let out = String::from_utf8(out).unwrap();
    assert!(out.contains("let a = 1;\n"), "{out:?}");
    assert!(out.contains("\x1b[32m         +\x1b[0m\n"), "{out:?}");
}

#[test]
fn preview_marks_only_changed_cells_on_each_line() {
    let file = Arc::new(SourceFile::new("a.peep", "\t界 cout x y!z\n"));
    let d = Diagnostic::new(code("T0002", Severity::Error), "unknown names")
        .label(&file, span(&file, "cout"), "")
        .fix(
            "rename",
            vec![
                edit(&file, span(&file, "x y"), "a\t界"),
                edit(&file, span(&file, "!"), " "),
                edit(&file, span(&file, "cout"), "count"),
            ],
            Confidence::Manual,
        );
    let got = render(&[d]);
    let preview = "  |     界 cout x y!z
  |             - --
1 |     界 count a  界 z
  |           +  +  +++
";
    assert!(got.contains(preview), "{got}");
}

#[test]
fn order_and_summary() {
    let file = Arc::new(SourceFile::new("a.peep", "a\nb\n"));
    let late = Diagnostic::new(code("W0001", Severity::Warning), "late").label(
        &file,
        span(&file, "b"),
        "",
    );
    let early =
        Diagnostic::new(code("L0001", Severity::Error), "early").label(&file, span(&file, "a"), "");
    let nowhere = Diagnostic::new(code("M0001", Severity::Error), "no place");
    let got = render(&[late, early, nowhere]);
    let mut last = 0;
    for part in [
        "[M0001]",
        "[L0001]",
        "[W0001]",
        "Compilation failed with 2 error(s) and 1 warning(s)",
    ] {
        let at = got
            .find(part)
            .unwrap_or_else(|| panic!("{part} missing in:\n{got}"));
        assert!(at >= last, "{part} out of order in:\n{got}");
        last = at;
    }
}

#[test]
fn editor_hints_do_not_take_up_the_terminal_limit() {
    let mut found = vec![Diagnostic::new(IMPLICIT_RETURN, "hint"); MOST_WRITTEN];
    assert!(render(&found).is_empty());
    found.push(Diagnostic::new(UNDEFINED_NAME, "missing"));
    assert_eq!(render(&found), render(&found[MOST_WRITTEN..]));
}

/// Past the limit, nothing more is written but all are still counted, by
/// their severity, however far apart they are.
#[test]
fn only_the_first_diagnostics_are_written() {
    let text = "x".repeat(MOST_WRITTEN + 2);
    let file = Arc::new(SourceFile::new("a.peep", &text));
    let mut found: Vec<Diagnostic> = (0..MOST_WRITTEN + 1)
        .map(|at| {
            Diagnostic::new(code("L0001", Severity::Error), "bad").label(
                &file,
                Span::new(at, at + 1),
                "",
            )
        })
        .collect();
    found.push(
        Diagnostic::new(code("W0001", Severity::Warning), "late").label(
            &file,
            Span::new(MOST_WRITTEN + 1, MOST_WRITTEN + 2),
            "",
        ),
    );
    let got = render(&found);
    assert_eq!(got.matches("[L0001]").count(), MOST_WRITTEN, "{got}");
    assert_eq!(got.matches("[W0001]").count(), 0, "{got}");
    let end = format!(
        "2 more not shown\nCompilation failed with {} error(s) and 1 warning(s)\n",
        MOST_WRITTEN + 1
    );
    assert!(got.ends_with(&end), "{got}");
    assert_eq!(
        render(&found[..MOST_WRITTEN]).matches("not shown").count(),
        0
    );
}

#[test]
fn span_over_lines_tabs_and_wide_characters() {
    let file = Arc::new(SourceFile::new("a.peep", "\tlet 名 = (\r\n  1)\r\n"));
    let start = file.text.find('名').unwrap();
    let end = file.text.find(')').unwrap() + 1;
    let d = Diagnostic::new(code("P0003", Severity::Error), "bad").label(
        &file,
        Span::new(start, end),
        "here",
    );
    let want = "[P0003]: bad
  --> a.peep:1:6
  | 
1 |     let 名 = (
  |         ^^^^^^
2 |   1)
  | ^^^^ here

Compilation failed with 1 error(s)
";
    assert_eq!(render(&[d]), want);
}

/// A mark over several lines is drawn on its first and last: a line between
/// shows only its own marks, and one with none is left out.
#[test]
fn span_over_many_lines() {
    let file = Arc::new(SourceFile::new(
        "a.peep",
        "let x = {\n    one();\n    two();\n    three();\n    four();\n};\n",
    ));
    let block = Span::new(
        file.text.find('{').unwrap(),
        file.text.find('}').unwrap() + 1,
    );
    let d = Diagnostic::new(code("T0004", Severity::Error), "bad")
        .label(&file, block, "the block")
        .label(&file, span(&file, "three()"), "called here");
    let want = "[T0004]: bad
  --> a.peep:1:9
  |\x20
1 | let x = {
  |         ^
...
3 |     two();
4 |     three();
  |     ------- called here
5 |     four();
6 | };
  | ^ the block

Compilation failed with 1 error(s)
";
    assert_eq!(render(&[d]), want);
}

/// A message that would run into the next mark drops below it, the
/// rightmost first, so no `|` crosses a message.
#[test]
fn marks_side_by_side() {
    let file = Arc::new(SourceFile::new(
        "a.peep",
        "let n = add(width, height) + scale(depth);\n",
    ));
    let d = Diagnostic::new(code("T0001", Severity::Error), "mismatched types")
        .label(&file, span(&file, "depth"), "expected `i32`, found `bool`")
        .label(&file, span(&file, "width"), "`width` is `i32`")
        .label(&file, span(&file, "height"), "`height` is `i64`");
    let want = "[T0001]: mismatched types
  --> a.peep:1:36
  |\x20
1 | let n = add(width, height) + scale(depth);
  |             -----  ------          ^^^^^ expected `i32`, found `bool`
  |             |      |
  |             |      `height` is `i64`
  |             `width` is `i32`

Compilation failed with 1 error(s)
";
    assert_eq!(render(&[d]), want);
}

/// Each message of a mark has a row: after the mark that stays beside the
/// line, and under the `|` of one that drops.
#[test]
fn marks_with_two_messages() {
    let file = Arc::new(SourceFile::new("a.peep", "let n = add(width, height);\n"));
    let d = Diagnostic::new(code("T0001", Severity::Error), "mismatched types")
        .label(&file, span(&file, "height"), "expected `i32`, found `i64`")
        .label(
            &file,
            span(&file, "height"),
            "`height` is the second argument",
        )
        .label(&file, span(&file, "width"), "`width` is `i32`")
        .label(&file, span(&file, "width"), "`width` is the first argument");
    let want = "[T0001]: mismatched types
  --> a.peep:1:20
  |\x20
1 | let n = add(width, height);
  |             -----  ^^^^^^ expected `i32`, found `i64`
  |             |             `height` is the second argument
  |             |
  |             `width` is `i32`
  |             `width` is the first argument

Compilation failed with 1 error(s)
";
    assert_eq!(render(&[d]), want);
}

#[test]
fn fully_covered_mark_keeps_its_range_and_message() {
    let file = Arc::new(SourceFile::new("a.peep", "abcd\n"));
    let d = Diagnostic::new(code("T0001", Severity::Error), "overlap")
        .label(&file, span(&file, "abcd"), "whole expression")
        .label(&file, span(&file, "a"), "left part")
        .label(&file, span(&file, "bcd"), "right part");
    let got = render(&[d]);
    assert!(got.contains("^^^^ whole expression"), "{got}");
    assert!(got.contains("left part"), "{got}");
    assert!(got.contains("right part"), "{got}");
}

#[test]
fn different_source_spans_with_the_same_last_line_remain_distinct() {
    let file = Arc::new(SourceFile::new("a.peep", "abc\ndef\n"));
    let d = Diagnostic::new(code("T0001", Severity::Error), "overlap")
        .label(&file, span(&file, "abc\nde"), "outer span")
        .label(&file, span(&file, "c\nde"), "inner span");
    let got = render(&[d]);
    assert!(got.contains("^^ outer span"), "{got}");
    assert!(got.contains("-- inner span"), "{got}");
}

#[test]
fn never_fails_on_bad_spans() {
    let file = Arc::new(SourceFile::new("a.peep", "x\r\n"));
    for at in [Span::new(1, 99), Span::at(2)] {
        let d = Diagnostic::new(code("L0001", Severity::Error), "outside")
            .label(&file, Span::new(40, 2), "")
            .fix(
                "broken fix is not drawn",
                vec![edit(&file, at, "y")],
                Confidence::Automatic,
            );
        let got = render(&[d]);
        assert!(got.contains("[L0001]: outside"), "{got}");
        assert!(got.contains("= fix: broken fix is not drawn"), "{got}");
        assert!(!got.contains("xy"), "{got}");
    }
}

#[test]
fn marks_far_into_a_long_line() {
    let text = format!("{}x\n", " ".repeat(70_000));
    let file = Arc::new(SourceFile::new("a.peep", text));
    let d = Diagnostic::new(code("L0001", Severity::Error), "far")
        .label(&file, Span::new(70_000, 70_001), "a")
        .label(&file, Span::new(70_000, 70_001), "b");
    assert!(render(&[d]).contains("^ a\n"));
}

#[test]
fn color() {
    let file = Arc::new(SourceFile::new("a.peep", "x\n"));
    let d =
        Diagnostic::new(code("W0001", Severity::Warning), "w").label(&file, span(&file, "x"), "");
    let mut out = Vec::new();
    print(
        &mut out,
        &[d],
        &SourceMap::new(Vec::new()),
        Some(&no_tokens),
    )
    .unwrap();
    let out = String::from_utf8(out).unwrap();
    assert!(out.contains("\x1b[1;33m[W0001]\x1b[0m"), "{out:?}");
}

/// Label marks and pipes use color; explanations use the terminal foreground.
#[test]
fn labels_in_color() {
    let file = Arc::new(SourceFile::new("a.peep", "let t = d + d;\n"));
    let d = Diagnostic::new(code("T0001", Severity::Error), "bad")
        .label(&file, span(&file, "+"), "cannot add")
        .label(&file, span(&file, "t"), "the result")
        .label(&file, span(&file, "d"), "the left");
    let mut out = Vec::new();
    print(
        &mut out,
        &[d],
        &SourceMap::new(Vec::new()),
        Some(&no_tokens),
    )
    .unwrap();
    let out = String::from_utf8(out).unwrap();
    let [result, left, ..] = colors::LABEL_COLORS;
    for painted in [
        format!("{BOLD_RED}^{RESET} cannot add\n"),
        format!("{result}-{RESET}"),
        "the result\n".to_owned(),
        format!("{left}|{RESET}"),
        "the left\n".to_owned(),
    ] {
        assert!(out.contains(&painted), "{painted:?} in {out:?}");
    }
}

#[test]
fn source_lines_are_highlighted_in_color() {
    let text = "fn main() {\n    let s = \"x\" + 1; // note\n}\n";
    let file = Arc::new(SourceFile::new("a.peep", text));
    let d =
        Diagnostic::new(code("P0003", Severity::Error), "bad").label(&file, span(&file, "+"), "");
    // The lexer's pieces of `text`, comment left out as the lexer leaves it.
    let tokens = |file: &Arc<SourceFile>| {
        let mut at = 0;
        let parts = [
            ("fn", Some(Highlight::Keyword)),
            ("main", None),
            ("(", None),
            (")", None),
            ("{", None),
            ("let", Some(Highlight::Keyword)),
            ("s", None),
            ("=", None),
            ("\"x\"", Some(Highlight::Text)),
            ("+", None),
            ("1", Some(Highlight::Number)),
            (";", None),
            ("}", None),
        ];
        (parts.iter())
            .map(|&(part, highlight)| {
                let start = at + file.text[at..].find(part).unwrap();
                at = start + part.len();
                (Span::new(start, at), highlight)
            })
            .collect::<Vec<_>>()
    };
    let mut out = Vec::new();
    print(&mut out, &[d], &SourceMap::new(Vec::new()), Some(&tokens)).unwrap();
    let out = String::from_utf8(out).unwrap();
    let line = "    \x1b[35mlet\x1b[0m s = \x1b[38;5;120m\"x\"\x1b[0m + \x1b[38;5;215m1\x1b[0m; \x1b[90m// note\x1b[0m\n";
    assert!(out.contains(line), "{out:?}");
    assert!(
        out.contains("\x1b[35mfn\x1b[0m main() {\n"),
        "context line: {out:?}"
    );
    assert!(
        !render(&[
            Diagnostic::new(code("P0003", Severity::Error), "bad").label(
                &file,
                span(&file, "+"),
                ""
            )
        ])
        .contains('\x1b')
    );
}

/// The text of the layout tests: lines with many places to mark.
const MIXED: &str = "fn Mix(a: i32, b: i64, c: bool, d: &str) -> i32 {
    let total = add(a, b) + scale(c, d) * pick(a, b, c);
    let both = wrap(P::{ x = f(a), y = g(b) }, Q::{ z = h(c) });
    let cross = (a + b) * (b - c);
    if c { return a + b } else { return add(a, b) }
    let s = sum(add(a, b), add(b, a), add(a, a), add(b, b));
    let t = d + d;
}
";

/// The `nth` (from 0) `text` on line `line` (from 1) of `file`.
fn on(file: &SourceFile, line: usize, text: &str, nth: usize) -> Span {
    let mut start = 0;
    for _ in 1..line {
        start += file.text[start..].find('\n').expect("a line") + 1;
    }
    let end = start + file.text[start..].find('\n').expect("a line");
    let found = file.text[start..end]
        .match_indices(text)
        .nth(nth)
        .expect("found")
        .0
        + start;
    Span {
        start: found as u32,
        end: (found + text.len()) as u32,
    }
}

/// Five marks on one line, one inside another: the primary place hangs its
/// message from its last character, before the mark inside it.
#[test]
fn five_marks_on_one_line() {
    let file = Arc::new(SourceFile::new("main.peep", MIXED));
    let d = Diagnostic::new(code("T0001", Severity::Error), "mismatched types")
        .label(
            &file,
            on(&file, 2, "scale(c, d)", 0),
            "expected `i32`, found `bool`",
        )
        .label(&file, on(&file, 2, "add(a, b)", 0), "`add` gives `i64`")
        .label(
            &file,
            on(&file, 2, "c, d", 0),
            "these are `bool` and `&str`",
        )
        .label(
            &file,
            on(&file, 2, "pick(a, b, c)", 0),
            "`pick` gives `i32`",
        )
        .label(&file, on(&file, 2, "total", 0), "declared here");
    let want = "[T0001]: mismatched types
  --> main.peep:2:29
  |\x20
1 | fn Mix(a: i32, b: i64, c: bool, d: &str) -> i32 {
2 |     let total = add(a, b) + scale(c, d) * pick(a, b, c);
  |         -----   ---------   ^^^^^^----^   ------------- `pick` gives `i32`
  |         |       |                 |   |
  |         |       |                 |   expected `i32`, found `bool`
  |         |       |                 these are `bool` and `&str`
  |         |       `add` gives `i64`
  |         declared here

Compilation failed with 1 error(s)
";
    assert_eq!(render(&[d]), want);
}

/// Marks three deep, side by side: each cell shows the shortest mark over
/// it, and a mark that holds others is drawn with `~`.
#[test]
fn three_levels_of_marks() {
    let file = Arc::new(SourceFile::new("main.peep", MIXED));
    let d = Diagnostic::new(code("T0001", Severity::Error), "mismatched types")
        .label(
            &file,
            on(
                &file,
                3,
                "wrap(P::{ x = f(a), y = g(b) }, Q::{ z = h(c) })",
                0,
            ),
            "`wrap` takes `(P, R)`",
        )
        .label(
            &file,
            on(&file, 3, "P::{ x = f(a), y = g(b) }", 0),
            "`P` literal",
        )
        .label(
            &file,
            on(&file, 3, "Q::{ z = h(c) }", 0),
            "this is `Q`, not `R`",
        )
        .label(&file, on(&file, 3, "f(a)", 0), "`f` returns `bool`")
        .label(&file, on(&file, 3, "g(b)", 0), "`g` returns `u8`")
        .label(&file, on(&file, 3, "h(c)", 0), "`h` returns `void`");
    let want = "[T0001]: mismatched types
  --> main.peep:3:16
  |\x20
2 |     let total = add(a, b) + scale(c, d) * pick(a, b, c);
3 |     let both = wrap(P::{ x = f(a), y = g(b) }, Q::{ z = h(c) });
  |                ^^^^^~~~~~~~~~----~~~~~~----~~^^~~~~~~~~~----~~^ `wrap` takes `(P, R)`
  |                     |        |         |       |        |
  |                     |        |         |       |        `h` returns `void`
  |                     |        |         |       this is `Q`, not `R`
  |                     |        |         `g` returns `u8`
  |                     |        `f` returns `bool`
  |                     `P` literal

Compilation failed with 1 error(s)
";
    assert_eq!(render(&[d]), want);
}

/// Crossing marks have separate rows so neither loses its endpoint.
#[test]
fn crossing_marks() {
    let file = Arc::new(SourceFile::new("main.peep", MIXED));
    let d = Diagnostic::new(code("T0001", Severity::Error), "operands cross")
        .label(&file, on(&file, 4, "(a + b) * (b", 0), "first part")
        .label(&file, on(&file, 4, "b) * (b - c)", 0), "second part");
    let want = "[T0001]: operands cross
  --> main.peep:4:17
  |\x20
3 |     let both = wrap(P::{ x = f(a), y = g(b) }, Q::{ z = h(c) });
4 |     let cross = (a + b) * (b - c);
  |                 ^^^^^^^^^^^^ first part
  |                      ------------ second part

Compilation failed with 1 error(s)
";
    assert_eq!(render(&[d]), want);
}

/// Marks on lines in a row each show under their own line, so none reads
/// as a mark on the line before it.
#[test]
fn marks_on_lines_in_a_row() {
    let file = Arc::new(SourceFile::new("main.peep", MIXED));
    let d = Diagnostic::new(code("T0001", Severity::Error), "mismatched types")
        .label(
            &file,
            on(&file, 5, "return add(a, b)", 0),
            "this leaves with `i64`",
        )
        .label(&file, on(&file, 5, "add(a, b)", 0), "`add` gives `i64`")
        .label(
            &file,
            on(&file, 5, "return a + b", 0),
            "this leaves with `i64`",
        )
        .label(&file, on(&file, 5, "a + b", 0), "`a + b` is `i64`")
        .label(
            &file,
            on(&file, 4, "(a + b) * (b - c)", 0),
            "and this is `i64` too",
        )
        .label(&file, on(&file, 4, "b - c", 0), "`b - c` mixes types")
        .label(&file, on(&file, 6, "add(b, a)", 0), "`add` gives `i64`");
    let want = "[T0001]: mismatched types
  --> main.peep:5:34
  |\x20
3 |     let both = wrap(P::{ x = f(a), y = g(b) }, Q::{ z = h(c) });
4 |     let cross = (a + b) * (b - c);
  |                 ~~~~~~~~~~~-----~ and this is `i64` too
  |                            |
  |                            `b - c` mixes types
5 |     if c { return a + b } else { return add(a, b) }
  |            ------------          ^^^^^^^^^^^^^^^^ this leaves with `i64`
  |            |
  |            this leaves with `i64`
  |                   -----                 --------- `add` gives `i64`
  |                   |
  |                   `a + b` is `i64`
6 |     let s = sum(add(a, b), add(b, a), add(a, a), add(b, b));
  |                            --------- `add` gives `i64`

Compilation failed with 1 error(s)
";
    assert_eq!(render(&[d]), want);
}

/// A mark with two messages inside a longer mark: both hang under its `|`,
/// and the longer mark the row ends with writes its message after it.
#[test]
fn two_messages_inside_a_longer_mark() {
    let file = Arc::new(SourceFile::new("main.peep", MIXED));
    let d = Diagnostic::new(code("T0001", Severity::Error), "mismatched types")
        .label(
            &file,
            on(
                &file,
                6,
                "sum(add(a, b), add(b, a), add(a, a), add(b, b))",
                0,
            ),
            "`sum` takes `i32`s",
        )
        .label(&file, on(&file, 6, "add(b, a)", 0), "`add` gives `i64`")
        .label(&file, on(&file, 6, "add(b, a)", 0), "the second argument")
        .label(&file, on(&file, 6, "add(b, b)", 0), "and the fourth");
    let want = "[T0001]: mismatched types
  --> main.peep:6:13
  |\x20
5 |     if c { return a + b } else { return add(a, b) }
6 |     let s = sum(add(a, b), add(b, a), add(a, a), add(b, b));
  |             ^^^^^^^^^^^^^^^---------^^^^^^^^^^^^^---------^ `sum` takes `i32`s
  |                            |                     |
  |                            |                     and the fourth
  |                            `add` gives `i64`
  |                            the second argument

Compilation failed with 1 error(s)
";
    assert_eq!(render(&[d]), want);
}

/// A mark keeps its endpoints when shorter marks start or end at them.
#[test]
fn a_longer_mark_starting_with_a_shorter_one() {
    let file = Arc::new(SourceFile::new("main.peep", MIXED));
    let d = Diagnostic::new(code("T0001", Severity::Error), "cannot add `&str`")
        .label(&file, on(&file, 7, "d + d", 0), "cannot add `&str`")
        .label(&file, on(&file, 7, "d", 0), "the left `d`")
        .label(&file, on(&file, 7, "+", 0), "")
        .label(&file, on(&file, 7, "d", 1), "this is `&str`")
        .label(&file, on(&file, 7, "t", 1), "the result");
    let want = "[T0001]: cannot add `&str`
  --> main.peep:7:13
  |\x20
6 |     let s = sum(add(a, b), add(b, a), add(a, a), add(b, b));
7 |     let t = d + d;
  |         -   ^^-^^ cannot add `&str`
  |         |
  |         the result
  |             -   - this is `&str`
  |             |
  |             the left `d`

Compilation failed with 1 error(s)
";
    assert_eq!(render(&[d]), want);
}

/// Marks inside a mark over two lines show under their own line.
#[test]
fn marks_inside_a_mark_over_two_lines() {
    let file = Arc::new(SourceFile::new("main.peep", MIXED));
    let d = Diagnostic::new(code("T0001", Severity::Error), "mismatched types")
        .label(
            &file,
            Span {
                start: on(&file, 5, "if c", 0).start,
                end: on(&file, 6, "let s", 0).end,
            },
            "this whole part",
        )
        .label(&file, on(&file, 5, "add(a, b)", 0), "`add` gives `i64`")
        .label(&file, on(&file, 6, "add(b, a)", 0), "and so does this");
    let want = "[T0001]: mismatched types
  --> main.peep:5:5
  |\x20
4 |     let cross = (a + b) * (b - c);
5 |     if c { return a + b } else { return add(a, b) }
  |     ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^---------^^
  |                                         |
  |                                         `add` gives `i64`
6 |     let s = sum(add(a, b), add(b, a), add(a, a), add(b, b));
  | ^^^^^^^^^                  --------- and so does this
  |     |
  |     this whole part

Compilation failed with 1 error(s)
";
    assert_eq!(render(&[d]), want);
}

/// Marks that touch hang from cells a space apart: the longer one from its
/// first free character, not the cell beside the shorter one's `|`.
#[test]
fn touching_marks() {
    let file = Arc::new(SourceFile::new("main.peep", MIXED));
    let d = Diagnostic::new(code("T0037", Severity::Error), "`a` is borrowed")
        .label(&file, on(&file, 4, "b - c", 0), "borrowed here")
        .label(&file, on(&file, 4, "a", 0), "reference made here")
        .label(
            &file,
            on(&file, 4, "(a + b)", 0),
            "reference used later here",
        );
    let want = "[T0037]: `a` is borrowed
  --> main.peep:4:28
  |\x20
3 |     let both = wrap(P::{ x = f(a), y = g(b) }, Q::{ z = h(c) });
4 |     let cross = (a + b) * (b - c);
  |                 ~-~~~~~    ^^^^^ borrowed here
  |                  | |
  |                  | reference used later here
  |                  reference made here

Compilation failed with 1 error(s)
";
    assert_eq!(render(&[d]), want);
}
