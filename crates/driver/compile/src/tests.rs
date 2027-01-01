use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use super::reported;
use super::run;
use super::{CheckedFunction, Output, Results};
use check::observe::{FactKind, Observations};
use diagnostics::{Diagnostic, Severity};
use ids::{ConstArguments, ModuleId};
use model::thir::Symbol;
use source::{Owner, Span};
use source_index::Index;
use tree::ast;

/// The machine the tests check for, but where they test another.
fn x86_64() -> &'static machine::Machine {
    machine::Machine::named("x86_64-linux").unwrap()
}

/// The program of `modules`, each an import path and its text, loaded as
/// `peeper check` loads it from `app:main`, with every file given as open
/// editor text so nothing is read from disk. Loading must find no error.
fn load(modules: &[(&str, &str)]) -> model::program::Program {
    let program = load_after(modules, project::Load::Fresh);
    let reported: Vec<&str> = program
        .diagnostics
        .iter()
        .map(|diagnostic| diagnostic.message.as_str())
        .collect();
    assert!(program.checkable, "{reported:?}");
    program
}

/// The program of `modules` as `load` makes it, loaded as `load` says: as
/// an editor loads it, after the program before, it keeps that program's
/// declaration slots. It may have errors.
fn load_after(modules: &[(&str, &str)], load: project::Load) -> model::program::Program {
    let folder = |package: &str| match package {
        "core" => PathBuf::from("/peeper-build-test/libs/core/src"),
        _ => PathBuf::from("/peeper-build-test/src"),
    };
    let packages = HashMap::from([
        ("app".to_string(), folder("app")),
        ("core".to_string(), folder("core")),
    ]);
    let open_files = modules
        .iter()
        .map(|&(path, text)| {
            let (package, file) = path.split_once(':').unwrap();
            (
                folder(package).join(format!("{file}.peep")),
                text.to_string(),
            )
        })
        .collect();
    let project = project::Project {
        packages,
        entry: Some(folder("app").join("main.peep")),
        root: PathBuf::from("/peeper-build-test"),
        name: "app".to_string(),
    };
    project::load(&project, &open_files, load)
}

/// A prelude with what `print` calls, for a program that prints.
const PRINTING: (&str, &str) = (
    "core:global",
    "#[extern(\"print_text\")] fn PrintText(text: &cstr);
#[extern(\"print_bytes\")] fn PrintBytes(bytes: rawptr, length: usize);
#[extern(\"print_int\")] fn PrintInt(signed: i32, limbs: i32, number: rawptr);
#[extern(\"print_float\")] fn PrintFloat(value: f64, bits: i32);
#[extern(\"print_pointer\")] fn PrintPointer(pointer: rawptr);
#[extern(\"flush\")] fn Flush();",
);

/// Checks the program of `modules` (see `load`) and gives each
/// diagnostic as its code, message and the text of its first label.
fn diagnostics(modules: &[(&str, &str)]) -> Vec<(&'static str, String, String)> {
    let program = load(modules);
    let found = run(&program, x86_64(), Results::reusable(), false, None);
    let report = reported(&program, &found);
    report
        .diagnostics
        .into_iter()
        .map(|diagnostic| {
            let label = &diagnostic.labels[0];
            let (file, span) = report.sources.locate(&label.at);
            (
                diagnostic.code.id,
                diagnostic.message,
                file.slice(span).to_string(),
            )
        })
        .collect()
}

fn expected(expected: &[(&'static str, &str, &str)]) -> Vec<(&'static str, String, String)> {
    let owned = |&(code, message, text): &(&'static str, &str, &str)| {
        (code, message.to_string(), text.to_string())
    };
    expected.iter().map(owned).collect()
}

#[test]
fn calls() {
    let found = diagnostics(&[(
        "app:main",
        "fn main() {
                let sum: i64 = add(1, 2u8);
                let wrong = add(1);
                let extra = add(1, 2, true);
                let mismatched = add(true, 2);
                let nothing = main();
                let local = 1;
                local();
                Point(1);
                add(missing, 2);
            }
            fn add(a: i64, b: i16) -> i64 { return a + b; }
            struct Point { x: i32 }",
    )]);
    assert_eq!(
        found,
        expected(&[
            (
                "T0006",
                "`add` takes 2 arguments, but 1 was given",
                "add(1)"
            ),
            ("T0006", "`add` takes 2 arguments, but 3 were given", "true"),
            (
                "T0001",
                "mismatched types: expected `i64`, found `bool`",
                "true"
            ),
            ("T0004", "this expression has no value to bind", "main()"),
            ("T0005", "`local` is not a function", "local"),
            ("T0005", "`Point` is not a function", "Point"),
            ("T0002", "unknown name `missing`", "missing"),
        ])
    );
}

#[test]
fn other_modules() {
    let found = diagnostics(&[
        (
            "app:utils",
            "fn Add(a: i32, b: i32) -> i32 { return a + b; }
                fn hidden() {}
                const Limit: u8 = 200;",
        ),
        (
            "app:main",
            "import \"app:utils\";
                fn main() {
                    let sum = utils::Add(1, 2);
                    let wide: i16 = utils::Limit;
                    utils::hidden();
                    utils::Missing();
                    let bad: u8 = utils::Add(1, 2);
                    utils();
                }",
        ),
    ]);
    assert_eq!(
        found,
        expected(&[
            ("M0004", "`hidden` is not exported from `utils`", "hidden"),
            (
                "T0002",
                "unknown name `Missing` in module `utils`",
                "Missing"
            ),
            (
                "T0001",
                "mismatched types: expected `u8`, found `i32`",
                "utils::Add(1, 2)"
            ),
            ("T0005", "`utils` is not a function", "utils"),
        ])
    );
}

#[test]
fn module_constants() {
    let found = diagnostics(&[(
        "app:main",
        "const Three = One + 2;
            const One = 1;
            const Wide: i64 = Three;
            const Narrow: u8 = Three;
            const Zero = Three - 3;
            fn main() {
                let a = 10 / Zero;
                let b: i64 = Wide;
                let c = Missing;
            }",
    )]);
    assert_eq!(
        found,
        expected(&[
            (
                "T0001",
                "mismatched types: expected `u8`, found `i32`",
                "Three"
            ),
            ("T0004", "division by zero", "Zero"),
            ("T0002", "unknown name `Missing`", "Missing"),
        ])
    );
}

/// A constant's `false && x` and `true || x` do not run `x`, as the
/// program would not; `x` is still checked.
#[test]
fn constants_short_circuit() {
    let found = diagnostics(&[(
        "app:main",
        "fn bad() -> bool { panic \"bad\"; }
            const Skipped = false && bad() || true || bad();
            const Checked = false && 1;
            const Run = true && bad();
            fn main() {}",
    )]);
    assert_eq!(
        found,
        expected(&[
            (
                "T0001",
                "mismatched types: expected `bool`, found `i32`",
                "1"
            ),
            (
                "T0044",
                "this expression cannot be evaluated at compile time",
                "true && bad()"
            ),
        ])
    );
}

/// A long chain of constants, each naming the next, is checked, not a
/// stack overflow.
/// `print` is calls of the prelude's functions: one that lacks a function,
/// or declares it another way, is one error for the print, and the
/// program's own function of the name is not taken.
#[test]
fn print_needs_what_the_prelude_declares() {
    let text = "fn Flush() {}\nfn main() { println(1, true); }";
    assert_eq!(diagnostics(&[PRINTING, ("app:main", text)]), []);
    let lacking = PRINTING.1.rsplit_once('\n').unwrap().0;
    let differing = PRINTING
        .1
        .replace("fn PrintText(text: &cstr)", "fn PrintText(text: i32)");
    for (prelude, name) in [(lacking, "Flush"), (&*differing, "PrintText")] {
        assert_eq!(
            diagnostics(&[("core:global", prelude), ("app:main", text)]),
            expected(&[(
                "T0002",
                &format!("the `core` library does not declare `{name}` as `print` calls it"),
                "println(1, true)"
            )])
        );
    }
}

/// A `#[builtin]` function is one the compiler has, declared as the
/// compiler answers it and with no body; each other one is an error where it
/// is declared. Every module sees the prelude's, and a module's own function
/// of the name hides it.
#[test]
fn builtin_functions_are_declared_as_the_compiler_answers_them() {
    let declared = "#[builtin] fn bits_of<T>(T: type) -> usize;
#[builtin] fn is_signed<T>(T: type) -> bool;";
    let uses = "const BITS: usize = bits_of(u7);\nfn main() { let signed: bool = is_signed(i8); }";
    assert_eq!(
        diagnostics(&[("core:global", declared), ("app:main", uses)]),
        []
    );
    let own = "fn bits_of(value: i32) -> i32 { return value; }\nfn main() { let bits: i32 = bits_of(7); }";
    assert_eq!(
        diagnostics(&[("core:global", declared), ("app:main", own)]),
        []
    );
    for (prelude, message, label) in [
        (
            "#[builtin] fn kind_of<T>(T: type) -> usize;",
            "the compiler has no built-in function `kind_of`",
            "kind_of",
        ),
        (
            "#[builtin] fn bits_of<T>(T: type) -> bool;",
            "the compiler's `bits_of` is `fn bits_of<T>(T: type) -> usize`",
            "bits_of",
        ),
        (
            "#[builtin] fn is_signed<T>(T: type) -> usize;",
            "the compiler's `is_signed` is `fn is_signed<T>(T: type) -> bool`",
            "is_signed",
        ),
        (
            "#[builtin] fn is_int<T>(T: type) -> usize;",
            "the compiler's `is_int` is `fn is_int<T>(T: type) -> bool`",
            "is_int",
        ),
        (
            "#[builtin] fn size_of(value: i32) -> usize;",
            "the compiler's `size_of` is `fn size_of<T>(T: type) -> usize`",
            "size_of",
        ),
        (
            "#[builtin] fn size_of<T, U>(T: type, U: type) -> usize;",
            "the compiler's `size_of` is `fn size_of<T>(T: type) -> usize`",
            "size_of",
        ),
        (
            "#[builtin] fn align_of<T>(T: type) -> usize { return 1; }",
            "a `#[builtin]` function has no body: the compiler gives its code",
            "align_of",
        ),
    ] {
        assert_eq!(
            diagnostics(&[("core:global", prelude), ("app:main", "fn main() {}")]),
            expected(&[("P0005", message, label)]),
            "{prelude}"
        );
    }
}

#[test]
fn checks_a_long_chain_of_constants() {
    const DEPTH: usize = 5000;
    let text: String = (0..DEPTH)
        .map(|i| format!("const C{i} = C{};\n", i + 1))
        .chain([format!("const C{DEPTH} = 1;\nfn main() {{}}")])
        .collect();
    assert_eq!(diagnostics(&[("app:main", &text)]), []);
}

/// An expression nested far deeper than a thread's stack would hold is
/// checked and lowered: each walk moves to new stack segments as it needs
/// them, as the parser does.
#[test]
fn checks_deeply_nested_expressions() {
    const DEPTH: usize = 50_000;
    let operators = format!("x{}", " + x".repeat(DEPTH));
    let calls = format!("{}x{}", "id(".repeat(DEPTH), ")".repeat(DEPTH));
    let parentheses = format!("{}x{}", "(".repeat(DEPTH), " + 1)".repeat(DEPTH));
    let negations = format!("{}true", "! ".repeat(DEPTH));
    let text = format!(
        "fn id(n: i32) -> i32 {{ return n; }}
fn main() {{
    let x = 1;
    let a = {operators};
    let b = {calls};
    let c = {parentheses};
    let d = {negations};
}}"
    );
    assert_eq!(diagnostics(&[("app:main", &text)]), []);
}

/// Statements and types nested far deeper than a thread's stack would hold,
/// as the parser takes them, are checked and lowered: blocks in blocks, a
/// long `else if` chain, a long `||` chain in a condition, and references
/// and arrays written in themselves.
#[test]
fn checks_deeply_nested_statements() {
    const DEPTH: usize = 50_000;
    let blocks = format!("{}x = x + 1;{}", "{ ".repeat(DEPTH), " }".repeat(DEPTH));
    let branches = format!(
        "if x == 0 {{ }}{}",
        " else if x == 1 { x = 2; }".repeat(DEPTH)
    );
    let conditions = format!("if x == 0{} {{ x = 3; }}", " || x == 1".repeat(DEPTH));
    let text = format!(
        "fn main() {{
    let mut x = 1;
    {blocks}
    {branches}
    {conditions}
}}"
    );
    assert_eq!(diagnostics(&[("app:main", &text)]), []);
    // References and slices nest as deep as the source does; an error's type
    // text and the module's hash walk all of them.
    let types = format!(
        "fn f(a: {}i32) {{ let b: bool = a; }}\nfn main() {{}}",
        "& &[]".repeat(DEPTH / 2)
    );
    let found = diagnostics(&[("app:main", &types)]);
    let codes: Vec<&str> = found.iter().map(|&(code, ..)| code).collect();
    assert_eq!(codes, ["T0001"], "{found:?}");
    let arrays = format!(
        "fn f(a: {}i32) {{ println(a{}); }}\nfn main() {{}}",
        "[1]".repeat(DEPTH),
        "[0]".repeat(DEPTH)
    );
    assert_eq!(diagnostics(&[PRINTING, ("app:main", &arrays)]), []);
    // A pointer breaks a flat array, so an error's type text recurses.
    let pointers = format!(
        "fn f(a: {}i32) {{ let b: bool = a; }}\nfn main() {{}}",
        "[1]*".repeat(DEPTH)
    );
    let found = diagnostics(&[("app:main", &pointers)]);
    let codes: Vec<&str> = found.iter().map(|&(code, ..)| code).collect();
    assert_eq!(codes, ["T0001"], "{found:?}");
    let plain = format!(
        "fn f(a: {}i32) {{ let b: bool = a; }}\nfn main() {{}}",
        "*".repeat(DEPTH)
    );
    let found = diagnostics(&[("app:main", &plain)]);
    let codes: Vec<&str> = found.iter().map(|&(code, ..)| code).collect();
    assert_eq!(codes, ["T0001"], "{found:?}");
    // Structs in structs: `layout` once walked all of them for each one.
    let chain: String = (1..DEPTH)
        .map(|i| format!("struct S{i} {{ s: S{} }}\n", i - 1))
        .collect();
    let structs = format!("struct S0 {{ n: i32 }}\n{chain}fn main() {{}}");
    assert_eq!(diagnostics(&[("app:main", &structs)]), []);
}

/// Each struct holds the last twice, so a walk of the fields, not of the
/// structs, takes 2^40 steps. This is a short program.
#[test]
fn checks_structs_holding_structs_twice() {
    let chain: String = (1..40)
        .map(|i| format!("struct S{i} {{ a: S{0}, b: S{0} }}\n", i - 1))
        .collect();
    let leaf = ".a".repeat(39);
    let text = format!(
        "struct S0 {{ n: i32 }}\n{chain}fn show(s: &S39) {{ println(s{leaf}.n); }}
        fn same(s: S39) -> S39 {{ return s; }}
        fn replace(to: &mut S39, s: S39) {{ to.* = s; }}
        fn borrowing(s: S39) -> S39 {{ let n = 1; let r = &n; println(r); return s; }}"
    );
    assert_eq!(diagnostics(&[PRINTING, ("app:main", &text)]), []);
}

/// Each enum holds the last in both cases, so a walk of the payloads, not of
/// the enums, takes 2^40 steps when asked what loans one holds.
#[test]
fn checks_enums_holding_enums_twice() {
    let chain: String = (1..40)
        .map(|i| format!("enum E{i} {{ A: E{0}, B: E{0} }}\n", i - 1))
        .collect();
    let text = format!(
        "enum E0 {{ A: i32, B: i32 }}\n{chain}struct S {{ e: E39, o: ?E39 }}
        fn same(e: E39) -> E39 {{ return e; }}
        fn replace(to: &mut E39, e: E39) {{ to.* = e; }}
        fn borrowing(e: E39) -> ?E39 {{ let n = 1; let r = &n; println(r); return e; }}"
    );
    assert_eq!(diagnostics(&[PRINTING, ("app:main", &text)]), []);
}

/// Each struct holds the last twice, and the first a reference, so the loan
/// check would keep 2^n of them apart. `MOST_HOLDERS` is 2^12: one more level
/// is refused, once, and those that hold it are not reported again.
#[test]
fn structs_hold_a_limited_number_of_references() {
    let chain = |levels: usize| -> String {
        (1..levels)
            .map(|i| format!("struct S{i} {{ a: S{0}, b: S{0} }}\n", i - 1))
            .collect()
    };
    let last = |levels: usize| {
        let chain = chain(levels);
        format!(
            "struct S0 {{ to: &i32 }}\n{chain}fn f(s: S{0}) -> S{0} {{ return s; }}",
            levels - 1
        )
    };
    assert_eq!(diagnostics(&[("app:main", &last(13))]), []);
    let found = diagnostics(&[("app:main", &last(40))]);
    let codes: Vec<&str> = found.iter().map(|&(code, ..)| code).collect();
    assert_eq!(codes, ["P0011"], "{found:?}");
}

/// No slice is longer than the largest `usize`, `u32::MAX` on a 32-bit
/// target: a constant end past it is outside every slice, though it
/// fits a `u64`, which lowering would cut to the target's width.
#[test]
fn slice_ends_fit_the_target_usize() {
    let program = load(&[(
        "app:main",
        "fn f(s: &[]i32) {
                let fits = &s[4294967295u64..];
                let past = &s[4294967296u64..];
            }
            fn main() {}",
    )]);
    let found = run(
        &program,
        machine::Machine::named("i686-linux").unwrap(),
        Results::reusable(),
        false,
        None,
    );
    assert_eq!(
        messages(&program, &found),
        ["slice `4294967296u64..` is outside every `&[]i32`"]
    );
}

/// Asked for `main`, a program with no other error needs in its entry file a
/// `fn main()` or `fn main() -> i32` with a body, and says whether it gives
/// the exit code; an error elsewhere is reported alone.
#[test]
fn the_entry_module_needs_a_main_to_start() {
    let entry_point = |text: &str| {
        let program = load(&[("app:main", text)]);
        let (found, entry) = super::run_hosted(&program, x86_64(), false, None);
        (
            entry.map(|(_, exit_code)| exit_code),
            reported_codes(&program, &found),
        )
    };
    assert_eq!(entry_point("fn main() {}"), (Some(false), vec![]));
    assert_eq!(
        entry_point("fn main() -> i32 { return 0; }"),
        (Some(true), vec![])
    );
    assert_eq!(
        entry_point("type ExitCode = i32; fn main() -> ExitCode { return 0; }"),
        (Some(true), vec![])
    );
    assert_eq!(
        entry_point("struct App { x: i32 }\nfn App::main() {}\nfn main() -> i32 { return 0; }"),
        (Some(true), vec![])
    );
    for text in [
        "fn helper() {}",
        "const main = 4;",
        "fn main(x: i32) {}",
        "fn main() -> i64 { return 0; }",
        "#[extern(\"start\")]\nfn main();",
        "struct App { x: i32 }\nfn App::main() {}",
    ] {
        assert_eq!(entry_point(text), (None, vec!["M0006"]), "{text}");
    }
    let (found, codes) = entry_point("fn helper() { let x: i32 = true; }");
    assert!(found.is_none() && !codes.is_empty() && !codes.contains(&"M0006"));
}

#[test]
fn hosted_entry_validation_is_separate_from_lowering_and_reuse() {
    let mut program = load(&[("app:main", "fn helper() {}")]);
    let mut lowered = 0;
    // As `run_hosted` does, in a session that keeps its results.
    let mut first = run(
        &program,
        x86_64(),
        Results::reusable(),
        false,
        Some(Output::Mir(&mut |checked| {
            lowered += usize::from(checked.mir.is_some());
        })),
    );
    let entry = super::hosted_entry(&program, &mut first);
    assert_eq!(lowered, 1);
    assert!(entry.is_none());
    assert_eq!(reported_codes(&program, &first), ["M0006"]);
    program.entry = None;
    let second = run(&program, x86_64(), first, false, None);
    assert_eq!(reused_files(&second).len(), 1);
    assert!(messages(&program, &second).is_empty());
    let (library, entry) = super::run_hosted(&program, x86_64(), false, None);
    assert!(entry.is_none());
    assert!(messages(&program, &library).is_empty());
}

#[test]
fn hosted_compile_builds_main_after_its_module_moves() {
    let main = ("app:main", "fn main() -> i32 { return 7; }");
    let before = load(&[main]);
    let previous = run(&before, x86_64(), Results::reusable(), false, None);
    let program = load_after(
        &[("app:aaa", "fn Extra() {}"), main],
        project::Load::Reuse(&before),
    );
    // `main`'s module keeps its id, though another comes before it now.
    assert_eq!(program.entry, before.entry);
    assert_ne!(program.order.first(), program.entry.as_ref());
    let incremental = run(&program, x86_64(), previous, false, None);
    assert!(
        reused_files(&incremental)
            .iter()
            .any(|path| path.ends_with("/main.peep"))
    );
    assert!(messages(&program, &incremental).is_empty());

    let mut lowered_main = None;
    let (hosted, entry) = super::run_hosted(
        &program,
        x86_64(),
        false,
        Some(Output::Mir(&mut |checked| {
            if Some(checked.module) == program.entry && checked.mir.is_some() {
                lowered_main = Some(checked.function.definition);
            }
        })),
    );
    assert!(messages(&program, &hosted).is_empty());
    let (definition, exit_code) = entry.expect("the hosted build found main");
    assert_eq!(Some(definition), lowered_main);
    assert!(exit_code);
}

/// A program whose tree has a hole is checked, so an editor can ask about
/// it, but only the syntax error is reported until the hole is filled.
#[test]
fn a_tree_with_a_hole_is_checked_but_reports_only_its_syntax_error() {
    let text = "fn Half( {\n}\n\nfn main() {\n    let x: i32 = true;\n}\n";
    let program = load(&[("app:main", text)]);
    let results = run(&program, x86_64(), Results::reusable(), false, None);
    let mut found = (program.order.iter()).flat_map(|&id| results.checks(id).emitted_diagnostics());
    assert!(found.any(|diagnostic| diagnostic.code.id == "T0001"));
    let codes = reported_codes(&program, &results);
    assert!(!codes.is_empty());
    assert!(codes.iter().all(|code| code.starts_with('P')), "{codes:?}");
}

#[test]
fn incomplete_let_during_a_constant_edit() {
    let valid = [("app:main", "const X = { let a: i64 = 5; a }; fn main() {}")];
    let editing = [("app:main", "const X = { let a: i64 = ; a }; fn main() {}")];
    let found = messages_kept_as_fresh(&[&valid, &editing, &valid]);
    assert!(found[0].is_empty());
    assert_eq!(found[1], ["expected expression, found `;`"]);
    assert!(found[2].is_empty());
}

#[test]
fn incomplete_let_type_blocks_only_its_own_body() {
    let program = load(&[("app:main", "fn broken() { let a: ; } fn main() {}")]);
    let mut lowered = Vec::new();
    let results = run(
        &program,
        x86_64(),
        Results::reusable(),
        true,
        Some(Output::Mir(&mut |checked| {
            if checked.mir.is_some() {
                let (name, file) =
                    model::program::declared_name(&program.modules, checked.function.definition);
                lowered.push(name.text(file));
            }
        })),
    );
    assert_eq!(reported_codes(&program, &results), ["P0011"]);
    assert_eq!(lowered, ["main"]);
}

/// A syntax error the parser read past is the loader's, not the checker's,
/// and still leaves the program with no entry point.
#[test]
fn a_loading_error_leaves_no_entry_point() {
    let program = load(&[("app:main", "fn main() {\n    let x: i32 = 1\n}")]);
    assert!(program.diagnostics.iter().any(Diagnostic::is_error));
    let (found, entry) = super::run_hosted(&program, x86_64(), false, None);
    let shown = reported(&program, &found).diagnostics;
    assert_eq!(
        shown.len(),
        program.diagnostics.len(),
        "the checker found nothing"
    );
    assert!(entry.is_none());
}

#[test]
fn a_function_whose_path_checks_fail_gives_no_mir() {
    let program = load(&[(
        "app:main",
        "fn broken() {
            let mut x = 0;
            let r = &mut x;
            x = 1;
            r.* = 2;
        }
        fn main() {}",
    )]);
    let mut lowered = Vec::new();
    let results = run(
        &program,
        x86_64(),
        Results::reusable(),
        false,
        Some(Output::Mir(&mut |checked| {
            lowered.push(checked.mir.is_some());
        })),
    );
    let shown = messages(&program, &results);
    assert_eq!(shown.len(), 1, "{shown:?}");
    lowered.sort();
    assert_eq!(lowered, [false, true]); // `broken` has none, `main` has one
}

#[test]
fn mir_output_keeps_early_and_delayed_bodies_without_their_trees() {
    let text = "const K = Early();
        fn Early() -> i32 { return 1; }
        fn Bad(mut y: i32) -> i32 {
            let z = 0; let mut r = &z;
            Store(&mut r, &y); y = 3; return r.*;
        }
        fn main() -> i32 { return K; }
        fn Store(r: &mut &i32, v: &i32) { r.* = v; }";
    let program = load(&[("app:main", text)]);
    let mut bodies = Vec::new();
    let results = run(
        &program,
        x86_64(),
        Results::default(),
        false,
        Some(Output::Mir(&mut |checked| {
            let (name, file) =
                model::program::declared_name(&program.modules, checked.function.definition);
            assert!(checked.thir.is_none());
            bodies.push((name.text(file), checked.mir.is_some()));
        })),
    );
    assert_eq!(messages(&program, &results), [STORE_CHANGED]);
    assert_eq!(
        bodies,
        [
            ("Early", true),
            ("Bad", false),
            ("main", true),
            ("Store", true)
        ]
    );
}

#[test]
fn output_waits_for_borrow_checks_and_keeps_function_order() {
    let text = include_str!("../../../../test_programs/loans/negative_generic_store.peep");
    let safe = text.replace("slot.* = value;", "");
    let (previous, _) = recompile(&[("app:main", &safe)], Results::reusable());
    let program = load(&[("app:main", text)]);
    // Reuse needs Store's new effects before it can decide about second.
    for (previous, order) in [
        (Results::default(), ["first", "second", "main", "Store"]),
        (previous, ["first", "Store", "second", "main"]),
    ] {
        let mut bodies = Vec::new();
        let results = run(
            &program,
            x86_64(),
            previous,
            false,
            Some(Output::WithThir(&mut |checked| {
                let (name, file) =
                    model::program::declared_name(&program.modules, checked.function.definition);
                let name = name.text(file);
                assert!(checked.thir.is_some());
                assert_eq!(
                    checked.mir.is_some(),
                    matches!(name, "Store" | "main"),
                    "{name}"
                );
                bodies.push(name);
            })),
        );
        assert_eq!(messages(&program, &results), [STORE_CHANGED, STORE_CHANGED]);
        assert_eq!(bodies, order);
    }
}

/// The first expansion stops before checking Read. A constant in the
/// importer then builds it, but another cutoff interrupts the borrow check.
#[test]
fn output_waits_for_copies_built_in_a_later_module() {
    let library = "fn Start() { Down(64); }
        fn Down(const n: i32) {
            if n == 64 { Read(n); }
            if n != 0 { Down(n - 1); }
        }
        fn Read(const n: i32) -> i32 {
            let z = 0; let mut y = 2; let mut r = &z;
            Other(n, &mut r, &y);
            Store(n, &mut r, &y);
            y = 3;
            return r.*;
        }
        fn Other(const n: i32, r: &mut &i32, v: &i32) {}
        fn Store(const n: i32, r: &mut &i32, v: &i32) {
            r.* = v;
            if n != 0 { Store(n - 1, r, v); }
        }";
    let main = "import \"app:lib\";
        fn Before() { lib::Read(64); }
        const K = lib::Read(64);
        fn main() { lib::Read(64); }";
    let safe = library.replace("r.* = v;", "");
    for (text, expected, copies) in [
        (safe.as_str(), &["T0043", "T0043"][..], 1),
        (library, &["T0043", "T0037", "T0043"][..], 0),
    ] {
        let program = load(&[("app:lib", text), ("app:main", main)]);
        let mut available = 0;
        let results = run(
            &program,
            x86_64(),
            Results::default(),
            true,
            Some(Output::WithThir(&mut |checked| {
                assert!(checked.thir.is_some());
                if Some(checked.module) != program.entry {
                    return;
                }
                let calls = checked.mir.iter().flat_map(|body| body.named_functions());
                available += calls
                    .filter(|&called| {
                        let (name, file) =
                            model::program::declared_name(&program.modules, called.definition);
                        name.text(file) == "Read" && (checked.imported_mir)(called).is_some()
                    })
                    .count();
            })),
        );
        assert_eq!(reported_codes(&program, &results), expected);
        assert_eq!(available, copies);
    }
}

#[test]
fn a_skipped_call_keeps_the_callers_own_errors_after_edits() {
    let text = include_str!("../../../../test_programs/constants/negative_skipped_call.peep");
    let (caller, broken) = text.split_at(text.find("fn Broken").unwrap());
    let moved = format!("{broken}\n{caller}");
    let fixed = format!("{caller}\nfn Broken() {{}}");
    let executed = text.replace("if false", "if true");
    let original = [("app:main", text)];
    let found = messages_kept_as_fresh(&[
        &original,
        &[("app:main", &moved)],
        &[("app:main", &fixed)],
        &original,
        &[("app:main", &executed)],
        &original,
    ]);
    let mismatch = "mismatched types: expected `bool`, found `i32`";
    assert_eq!(found[0], [STORE_CHANGED, mismatch]);
    assert_eq!(found[1], [mismatch, STORE_CHANGED]);
    assert_eq!(found[2], [STORE_CHANGED]);
    assert_eq!(found[3], found[0]);
    assert_eq!(found[4], [mismatch]);
    assert_eq!(found[5], found[0]);
}

#[test]
fn a_failed_unused_constant_blocks_its_body_in_either_order() {
    let broken = "fn Broken() { let b: bool = 1; }";
    let caller = "fn Caller() -> i32 { const X = { if true { Broken(); } 1 }; return 1; }";
    for pair in [format!("{broken}\n{caller}"), format!("{caller}\n{broken}")] {
        let text = format!("{pair}\nconst D = 1 / (Caller() - 1);\nfn main() {{}}");
        let program = load(&[("app:main", &text)]);
        let mut bodies = Vec::new();
        let results = run(
            &program,
            x86_64(),
            Results::reusable(),
            false,
            Some(Output::WithThir(&mut |checked| {
                let (name, file) =
                    model::program::declared_name(&program.modules, checked.function.definition);
                bodies.push((
                    name.text(file),
                    checked.thir.unwrap().has_errors,
                    checked.mir.is_some(),
                ));
            })),
        );
        bodies.sort();
        assert_eq!(
            bodies,
            [
                ("Broken", true, false),
                ("Caller", true, false),
                ("main", false, true),
            ]
        );
        assert_eq!(
            messages(&program, &results),
            ["mismatched types: expected `bool`, found `i32`"]
        );
    }
}

#[test]
fn an_imported_copy_checks_its_own_errors_before_evaluation_and_lowering() {
    for statement in ["Hidden();", "const X = 1 / (Hidden() - n);"] {
        let lib = format!(
            "unsafe fn Hidden() -> i32 {{ return 1; }}
             fn F(const n: i32) -> i32 {{ {statement} return n; }}"
        );
        let program = load(&[
            ("app:lib", &lib),
            ("app:main", "import \"app:lib\";\nfn main() { lib::F(1); }"),
        ]);
        let mut copies = Vec::new();
        let results = run(
            &program,
            x86_64(),
            Results::reusable(),
            false,
            Some(Output::WithThir(&mut |checked| {
                if checked.function.arguments != ConstArguments::NONE {
                    assert_eq!(Some(checked.module), program.entry);
                    copies.push((checked.thir.unwrap().has_errors, checked.mir.is_some()));
                }
            })),
        );
        assert_eq!(copies, [(true, false)], "{statement}");
        assert_eq!(
            messages(&program, &results),
            ["calling `Hidden` is allowed only in `unsafe` code"]
        );
    }
}

/// A cycle gets one error with a place for each step, however often it
/// is closed (`A + A` closes it twice); a figure 8 is two cycles.
#[test]
fn a_cycle_is_reported_once_with_its_path() {
    let program = load(&[(
        "app:main",
        "const A = A + A;
            const B = C + D;
            const C = B;
            const D = B;
            struct Point { x: i32 }
            const E = Point::E();
            fn Point::E() -> i32 { return E; }
            fn main() { let x = A + B + E; }",
    )]);
    let found = run(&program, x86_64(), Results::reusable(), false, None);
    let report = reported(&program, &found);
    let errors: Vec<(String, Vec<(String, String)>)> = report
        .diagnostics
        .iter()
        .map(|diagnostic| {
            let labels = diagnostic.labels.iter();
            let label = |label: &diagnostics::Label| {
                let (file, span) = report.sources.locate(&label.at);
                (file.slice(span).to_string(), label.message.clone())
            };
            (diagnostic.message.clone(), labels.map(label).collect())
        })
        .collect();
    let error = |message: &str, labels: &[(&str, &str)]| {
        let labels = labels
            .iter()
            .map(|&(text, label)| (text.to_string(), label.to_string()));
        (message.to_string(), labels.collect::<Vec<_>>())
    };
    assert_eq!(
        errors,
        [
            error(
                "`A` depends on itself",
                &[
                    ("A", "`A` is defined here"),
                    ("A", "`A` uses `A`, closing the cycle"),
                ]
            ),
            error(
                "`B` depends on itself",
                &[
                    ("B", "`B` is defined here"),
                    ("C", "`B` uses `C`"),
                    ("B", "`C` uses `B`, closing the cycle"),
                ]
            ),
            error(
                "`B` depends on itself",
                &[
                    ("B", "`B` is defined here"),
                    ("D", "`B` uses `D`"),
                    ("B", "`D` uses `B`, closing the cycle"),
                ]
            ),
            // A type's function is named with its type.
            error(
                "`E` depends on itself",
                &[
                    ("E", "`E` is defined here"),
                    ("Point::E()", "`E` uses `Point::E`"),
                    ("E", "`Point::E` uses `E`, closing the cycle"),
                ]
            ),
        ]
    );
}

#[test]
fn a_constant_cycle_survives_an_unrelated_edit() {
    let text =
        include_str!("../../../../test_programs/constants/negative_check_constant_cycle.peep");
    let main = ("app:main", text);
    let broken = ("app:side", "fn Side() { let wrong: bool = 1; }");
    let fixed = ("app:side", "fn Side() {}");
    let reader = format!("const Reader = K;\n{text}");
    let repaired = reader.replace("return K;", "return 1;");
    let found = messages_kept_as_fresh(&[
        &[main, broken],
        &[main, fixed],
        &[main],
        &[("app:main", &reader)],
        &[("app:main", &repaired)],
        &[("app:main", &reader)],
        &[main],
    ]);
    assert_eq!(found[0].len(), 4);
    assert_eq!(
        found[1],
        [
            "`First` depends on itself",
            "`Active` depends on itself",
            "`Earlier` depends on itself",
        ]
    );
    assert_eq!(found[2], found[1]);
    assert_eq!(found[3][1], "`K` depends on itself");
    assert_eq!(found[4].len(), 2);
    assert_eq!(found[5], found[3]);
    assert_eq!(found[6], found[1]);
}

#[test]
fn adding_or_reordering_a_skipped_call_matches_a_fresh_check() {
    let read = "fn Read() -> i32 { return K; }";
    let pick = "fn Pick(go: bool) -> i32 { if go { return Read(); } return 2; }";
    let before = format!("{read} const K = Pick(false); {pick} fn main() {{}}");
    let after = format!("const K = Pick(false); {read} {pick} fn main() {{}}");
    let executed = after.replace("false", "true");
    let independent = format!("fn Read() -> i32 {{ return 1; }} {pick} fn main() {{}}");
    let original = [("app:main", independent.as_str())];
    let body_first = [("app:main", before.as_str())];
    let constant_first = [("app:main", after.as_str())];
    let found = messages_kept_as_fresh(&[
        &body_first,
        &constant_first,
        &original,
        &constant_first,
        &[("app:main", &executed)],
        &constant_first,
        &body_first,
    ]);
    assert!(found[..4].iter().all(Vec::is_empty), "{found:?}");
    assert_eq!(found[4], ["`K` depends on itself"]);
    assert!(found[5..].iter().all(Vec::is_empty), "{found:?}");
}

#[test]
fn two_copies_closing_the_same_cycle_report_it_once() {
    let text = "fn CallsBack<T>(T: type) -> bool { return Loop::<T>() == 1; }
fn Loop<T>() -> i32 where T: CallsBack { return 0; }
fn main() { Loop::<i32>(); Loop::<bool>(); }";
    let one = text.replace("Loop::<i32>();", "");
    let both = [("app:main", text)];
    let found = messages_kept_as_fresh(&[&both, &[("app:main", &one)], &both]);
    for messages in found {
        assert_eq!(messages, ["`Loop` depends on itself"]);
    }
}

#[test]
fn module_constants_cannot_be_assigned() {
    let modules = [
        ("core:global", "const Stdout: i32 = 1;"),
        (
            "app:main",
            "const Limit: i32 = 1;\nfn main() { Limit = 2; Stdout = 3; main = 4; }",
        ),
    ];
    // Each constant is shown where it is declared, in its own module.
    let program = load(&modules);
    let found = run(&program, x86_64(), Results::reusable(), false, None);
    let report = reported(&program, &found);
    let declared: Vec<(&str, &str)> = (report.diagnostics.iter())
        .filter_map(|diagnostic| diagnostic.labels.get(1))
        .map(|label| {
            let (file, span) = report.sources.locate(&label.at);
            (file.slice(span), label.message.as_str())
        })
        .collect();
    assert_eq!(
        declared,
        [
            ("Limit", "declared as a constant here"),
            ("Stdout", "declared as a constant here"),
        ]
    );
    let found = diagnostics(&modules);
    assert_eq!(
        found,
        expected(&[
            ("T0018", "cannot assign to constant `Limit`", "Limit"),
            ("T0018", "cannot assign to constant `Stdout`", "Stdout"),
            (
                "T0007",
                "cannot assign to `main`, which is not a variable",
                "main"
            ),
        ])
    );
}

/// The prelude's exported names are in every module's scope; its private
/// names are not, unqualified or through an import.
#[test]
fn the_prelude_exports_only_upper_case_names() {
    let found = diagnostics(&[
            (
                "core:global",
                "const Stdout: i32 = 1;
                const hidden: i32 = 2;
                #[extern(\"peeper_rt_v1_exit\")]
                fn Exit(code: i32);",
            ),
            (
                "app:main",
                "import \"core:global\";
                fn main() { unsafe Exit(Stdout); unsafe global::Exit(global::Stdout); let Exit = hidden; global::hidden; }",
            ),
        ]);
    assert_eq!(
        found,
        expected(&[
            (
                "S0004",
                "`core:global` is imported automatically",
                "import \"core:global\";"
            ),
            ("T0002", "unknown name `hidden`", "hidden"),
            ("M0004", "`hidden` is not exported from `global`", "hidden"),
        ])
    );
}

/// A struct declared in another module, here the prelude, has the field
/// names of its own module's tree.
#[test]
fn a_prelude_struct_has_its_own_fields() {
    let found = diagnostics(&[
        (
            "core:global",
            "const Stdout: i32 = 1;\nstruct Pair { first: i32, second: i64 }",
        ),
        (
            "app:main",
            "fn main() {
                    let pair = Pair::{ second = 2, first = 1 };
                    let second: i64 = pair.second;
                    let wrong = pair.secnd;
                }",
        ),
    ]);
    assert_eq!(
        found,
        expected(&[("T0010", "`Pair` has no field `secnd`", "secnd")])
    );
}

/// A struct with a field of no type, and a function with a malformed
/// `extern`, are invalid, so no function using them is lowered for a
/// backend to lay out or name.
#[test]
fn an_invalid_declaration_lowers_nothing_using_it() {
    let program = load(&[(
        "app:main",
        "struct S { x: Missing }
            fn f(s: S) {}
            #[extern(1)]
            fn Puts(code: i32) -> i32;
            fn g() -> i32 { return Puts(1); }
            fn main() {}",
    )]);
    let mut lowered = 0;
    let found = run(
        &program,
        x86_64(),
        Results::reusable(),
        false,
        Some(Output::Mir(&mut |checked| {
            lowered += usize::from(checked.mir.is_some());
        })),
    );
    let extern_shape = "write `#[extern(\"name\")]` once, with the C function's name";
    assert_eq!(
        messages(&program, &found),
        ["unknown type `Missing`", extern_shape]
    );
    assert_eq!(lowered, 1, "only `main` is lowered");
}

/// Compiles the program of `modules` (see `load`) after `previous`;
/// gives what it found and the paths of the modules whose bodies were
/// checked, which every module of these tests has.
fn recompile(modules: &[(&str, &str)], previous: Results) -> (Results, Vec<String>) {
    checked_modules(&load(modules), previous)
}

/// Compiles `loaded` after `previous`, as `recompile` does.
fn checked_modules<O: Observations>(
    loaded: &model::program::Program,
    previous: Results<O>,
) -> (Results<O>, Vec<String>) {
    let mut checked: Vec<String> = Vec::new();
    let results = run(
        loaded,
        x86_64(),
        previous,
        false,
        Some(Output::Mir(&mut |CheckedFunction { module, .. }| {
            let path = &loaded.modules[module.index()].path;
            if !checked.contains(path) {
                checked.push(path.clone());
            }
        })),
    );
    (results, checked)
}

/// The files holding a result `results` reused, each once, in module order.
fn reused_files<O>(results: &Results<O>) -> Vec<String> {
    let mut modules: Vec<ModuleId> = results
        .reused()
        .map(|definition| definition.module)
        .collect();
    modules.sort_by_key(|module| module.index());
    modules.dedup();
    (modules.iter())
        .map(|&module| source::path_text(results.checks(module).file.disk_path()))
        .collect()
}

fn reported_codes<O>(program: &model::program::Program, results: &Results<O>) -> Vec<&'static str> {
    let report = reported(program, results);
    report.diagnostics.iter().map(|d| d.code.id).collect()
}

fn full_messages<O>(program: &model::program::Program, results: &Results<O>) -> Vec<String> {
    let report = reported(program, results);
    report
        .diagnostics
        .iter()
        .map(Diagnostic::full_message)
        .collect()
}

fn messages<O>(program: &model::program::Program, results: &Results<O>) -> Vec<String> {
    reported(program, results)
        .diagnostics
        .into_iter()
        .map(|diagnostic| diagnostic.message)
        .collect()
}

/// The messages of a first compile of `program` for the machine named
/// `target`.
fn messages_on(program: &model::program::Program, target: &str) -> Vec<String> {
    let target = machine::Machine::named(target).unwrap();
    let found = run(program, target, Results::reusable(), false, None);
    messages(program, &found)
}

const UTILS: (&str, &str) = (
    "app:utils",
    "fn Add(a: i32, b: i32) -> i32 { return a + b; }",
);
const OTHER: (&str, &str) = ("app:other", "fn Other() {}");
const MAIN: (&str, &str) = (
    "app:main",
    "import \"app:utils\";
        import \"app:other\";
        fn main() { let sum = utils::Add(1, 2); }
        fn wrong() { let flag: bool = 1; }",
);

/// A checker error inside a declaration is owned by it, so it can follow
/// the declaration when the file changes around it; its place is the same.
#[test]
fn an_error_in_a_declaration_is_owned_by_it() {
    let text = "fn helper() {}\nfn main() { let flag: bool = 1; }";
    let program = load(&[("app:main", text)]);
    let results = run(&program, x86_64(), Results::reusable(), false, None);
    let report = reported(&program, &results);
    let label = &report.diagnostics.first().expect("one error").labels[0];
    let Owner::Declaration(definition) = label.at.owner else {
        panic!("owned by its file: {label:?}");
    };
    assert_eq!(
        model::program::declared_path(&program.modules, definition),
        "main"
    );
    let (file, span) = report.sources.locate(&label.at);
    assert_eq!(file.slice(span), "1");
}

#[test]
fn an_unchanged_program_is_not_checked_again() {
    let (first, checked) = recompile(&[UTILS, OTHER, MAIN], Results::reusable());
    assert_eq!(checked, ["app:other", "app:utils", "app:main"]);
    let program = load(&[UTILS, OTHER, MAIN]);
    let found = messages(&program, &first);
    assert_eq!(found, ["mismatched types: expected `bool`, found `i32`"]);
    let (second, checked) = recompile(&[UTILS, OTHER, MAIN], first);
    assert!(checked.is_empty(), "{checked:?}");
    assert_eq!(messages(&program, &second), found);
}

#[test]
fn saving_an_unchanged_program_keeps_the_whole_check() {
    let main = ("app:main", "fn main() {}");
    let side = (
        "app:side",
        "fn Active() -> i32 { return K; } const K = Active();",
    );
    let files = [main, side];
    let first = load(&files);
    let (results, _) = checked_modules(&first, Results::reusable());
    assert_eq!(reported_codes(&first, &results), ["T0013"]);
    let found = described(&first, &results);

    let saved = load_after(&files, project::Load::VerifyDisk(&first));
    let (results, checked) = checked_modules(&saved, results);
    assert_eq!(described(&saved, &results), found);
    assert!(checked.is_empty());
    assert_eq!(reused_files(&results).len(), 2);

    // Closing the other file keeps both trees but changes which one is checked.
    let closed = load_after(&[main], project::Load::Reuse(&saved));
    let (results, _) = checked_modules(&closed, results);
    assert_eq!(reused_files(&results), ["/peeper-build-test/src/main.peep"]);
    assert!(messages(&closed, &results).is_empty());
}

#[test]
fn a_body_edit_checks_only_its_module() {
    let (first, _) = recompile(&[UTILS, OTHER, MAIN], Results::reusable());
    let utils = (
        "app:utils",
        "fn Add(a: i32, b: i32) -> i32 { return b + a; }",
    );
    let (second, checked) = recompile(&[utils, OTHER, MAIN], first);
    assert_eq!(checked, ["app:utils"]);
    // The edited module also keeps Add's signature.
    assert_eq!(
        reused_files(&second),
        [
            "/peeper-build-test/src/other.peep",
            "/peeper-build-test/src/utils.peep",
            "/peeper-build-test/src/main.peep"
        ]
    );
}

/// Compiles `modules` after `previous`, as `recompile` does, and gives the
/// functions it checked again, by name.
fn rechecked_functions(modules: &[(&str, &str)], previous: Results) -> (Results, Vec<String>) {
    let program = load(modules);
    let mut checked: Vec<String> = Vec::new();
    let results = run(
        &program,
        x86_64(),
        previous,
        false,
        Some(Output::Mir(&mut |CheckedFunction { function, .. }| {
            checked.push(model::program::declared_path(
                &program.modules,
                function.definition,
            ));
        })),
    );
    (results, checked)
}

/// The functions of the per-declaration tests: three independent bodies.
fn three_functions(add: &str, between: &str, sub: &str) -> String {
    format!(
        "fn Add(a: i32, b: i32) -> i32 {{ {add} }}\n{between}fn Sub(a: i32, b: i32) -> i32 {{ {sub} }}\nfn Mul(a: i32, b: i32) -> i32 {{ return a * b; }}"
    )
}

#[test]
fn a_body_edit_checks_only_its_declaration() {
    let first = three_functions("return a + b;", "", "return a - b;");
    let (results, _) = rechecked_functions(&[("app:main", &first)], Results::reusable());
    let edited = three_functions("return b + a;", "", "return a - b;");
    let (_, checked) = rechecked_functions(&[("app:main", &edited)], results);
    assert_eq!(checked, ["Add"]);
}

#[test]
fn a_body_edit_preserves_callers_in_either_order() {
    let callers = "fn First() -> i32 { return Next(); }
                   fn Next() -> i32 { return Common(); }
                   fn Other() -> i32 { return Common(); }";
    let common = "fn Common() -> i32 { return 1; } fn Id<T>(v: T) -> T { return v; }";
    for text in [format!("{callers} {common}"), format!("{common} {callers}")] {
        let (before, _) = rechecked_functions(&[("app:main", &text)], Results::reusable());
        let edited = text.replace("return 1;", "return 2;");
        let (after, checked) = rechecked_functions(&[("app:main", &edited)], before);
        assert_eq!(checked, ["Common"]);
        let nested = edited.replace("return 2;", "return Id(2);");
        let (after_copy, checked) = rechecked_functions(&[("app:main", &nested)], after);
        assert_eq!(checked, ["Common", "Id"]);
        let changed = edited.replace("i32 { return 2;", "bool { return true;");
        let files = [("app:main", changed.as_str())];
        let program = load(&files);
        let (invalid, _) = checked_modules(&program, after_copy);
        let (fresh, _) = checked_modules(&program, Results::reusable());
        assert_eq!(described(&program, &invalid), described(&program, &fresh));
        assert_eq!(messages(&program, &invalid).len(), 2);
    }
}

#[test]
fn a_constant_builds_a_waiting_caller_before_reuse_resumes() {
    let source = "fn Width() -> i32 { return Count(); }
                  const K = Width();
                  fn Count() -> i32 { return 2; }
                  fn main() { let xs: [2]i32 = [(0..K)...]; }";
    let (before, _) = rechecked_functions(&[("app:main", source)], Results::reusable());
    let edited = source.replace("return 2;", "return 3;");
    let files = [("app:main", edited.as_str())];
    let (after, checked) = rechecked_functions(&files, before);
    assert_eq!(checked, ["Width", "Count", "main"]);
    assert_eq!(
        messages(&load(&files), &after),
        ["`[2]i32` needs 2 values, found 3"]
    );
}

#[test]
fn earlier_callers_wait_for_the_new_store() {
    let original = "fn main() {
        let z = 0; let mut y = 2; let mut r = &z;
        Forward(&mut r, &y); y = 3; let read = r.*;
    }
    const K = Middle();
    fn Middle() -> i32 { return 1; }
    fn Forward(r: &mut &i32, y: &i32) { Store(r, y); }
    fn Store(r: &mut &i32, y: &i32) {}";
    let moved = format!("// before main\n{original}");
    let same = moved.replace("{}", "{ let v = y; }");
    // The constant builds Middle between two callers waiting for Store.
    let interleaved = moved.replace("return 1;", "return 2;");
    let store = moved.replace("{}", "{ r.* = y; }");
    let all = &["main", "Middle", "Forward", "Store"][..];
    let mut results = Results::reusable();
    for (text, rebuilt, expected) in [
        (original, all, &[][..]),
        (moved.as_str(), &[], &[]),
        (same.as_str(), &["Store"], &[]),
        (interleaved.as_str(), &["Middle", "Store"], &[]),
        (store.as_str(), all, &[STORE_CHANGED]),
        (original, &["main", "Forward", "Store"], &[]),
    ] {
        let files = [("app:main", text)];
        let (next, checked) = rechecked_functions(&files, results);
        assert_eq!(checked, rebuilt, "{text}");
        let program = load(&files);
        let (fresh, _) = checked_modules(&program, Results::reusable());
        assert_eq!(messages(&program, &next), expected);
        assert_eq!(described(&program, &next), described(&program, &fresh));
        results = next;
    }
}

#[test]
fn a_comment_between_declarations_checks_none() {
    let first = three_functions("return a + b;", "", "return a - b;");
    let (results, _) = rechecked_functions(&[("app:main", &first)], Results::reusable());
    let edited = three_functions("return a + b;", "// a note\n", "return a - b;");
    let (_, checked) = rechecked_functions(&[("app:main", &edited)], results);
    assert!(checked.is_empty(), "{checked:?}");
}

#[test]
fn a_comment_inside_a_body_checks_that_declaration() {
    let first = three_functions("return a + b;", "", "return a - b;");
    let (results, _) = rechecked_functions(&[("app:main", &first)], Results::reusable());
    let edited = three_functions("return a + b;", "", "// a note\n return a - b;");
    let (_, checked) = rechecked_functions(&[("app:main", &edited)], results);
    assert_eq!(checked, ["Sub"]);
}

/// A reused declaration's error moves with it: a line added above shows it
/// on its new line, where a fresh compile shows it.
#[test]
fn a_moved_declarations_error_is_shown_where_it_now_is() {
    let first = three_functions("return a + b;", "", "let wrong: bool = 1; return a - b;");
    let (results, _) = rechecked_functions(&[("app:main", &first)], Results::reusable());
    let edited = format!("// a line above\n{first}");
    let program = load(&[("app:main", &edited)]);
    let (reused, checked) = rechecked_functions(&[("app:main", &edited)], results);
    assert!(checked.is_empty(), "{checked:?}");
    let fresh = run(&program, x86_64(), Results::reusable(), false, None);
    let place = |results: &Results| -> Vec<(usize, usize)> {
        let report = reported(&program, results);
        (report.diagnostics.iter())
            .map(|diagnostic| {
                let (file, span) = report.sources.locate(&diagnostic.labels[0].at);
                file.position(span.start as usize)
            })
            .collect()
    };
    // `Sub` was on line 2; the line added above moves it to line 3.
    assert_eq!(place(&reused)[0].0, 3);
    assert_eq!(place(&reused), place(&fresh));
}

/// The modules of the copy tests: `left` and `right` both call `Wrap(300)`.
fn wrapping(wrap_body: &str) -> [(&'static str, String); 3] {
    [
        (
            "app:boxes",
            format!(
                "struct Box<T> {{ value: T }}\nfn Wrap<T>(value: T) -> Box<T> {{ {wrap_body} }}"
            ),
        ),
        (
            "app:left",
            "import \"app:boxes\";\nfn Left() -> i32 { return boxes::Wrap(300).value; }"
                .to_string(),
        ),
        (
            "app:right",
            "import \"app:boxes\";\nfn Right() -> i32 { return boxes::Wrap(300).value; }"
                .to_string(),
        ),
    ]
}

/// Two modules call one copy. Only the builder receives it, but the other
/// module can look up the same body, including after editing just that caller.
#[test]
fn a_copy_used_by_two_modules_is_made_once() {
    let modules = wrapping("return .{ value = value };");
    let mut files: Vec<(&str, &str)> = modules
        .iter()
        .map(|(path, text)| (*path, text.as_str()))
        .collect();
    files.push(("app:main", "fn main() {}"));
    let mut results = Results::reusable();
    let mut checked = Vec::new();
    for right in [&modules[2].1, &modules[2].1.replace("300", "301")] {
        files[2].1 = right;
        let program = load(&files);
        let mut imported = Vec::new();
        results = run(
            &program,
            x86_64(),
            results,
            false,
            Some(Output::WithThir(&mut |function| {
                assert!(function.thir.is_some());
                let body = function.mir.unwrap();
                if function.function.arguments == ConstArguments::NONE {
                    let bodies = body.named_functions().filter_map(function.imported_mir);
                    imported.extend(bodies.cloned());
                } else {
                    checked.push(body);
                }
            })),
        );
        let found = messages(&program, &results);
        assert!(found.is_empty(), "{found:?}");
        assert_eq!(checked.len(), 1, "`Wrap<i32>` is checked once");
        assert_eq!(imported.len(), 1);
        assert!(Arc::ptr_eq(&checked[0], &imported[0]));
    }
}

/// Editing a generic's body checks its copy again, not the modules that
/// call it, whose reads of the copy's type are the same, but for the first:
/// settling makes no copy, so the first caller is checked again and makes
/// it, which the second then reuses.
#[test]
fn a_generic_body_edit_checks_its_copies_not_their_users() {
    let first = wrapping("return .{ value = value };");
    let first: Vec<(&str, &str)> = first
        .iter()
        .map(|(path, text)| (*path, text.as_str()))
        .collect();
    let (results, _) = rechecked_functions(&first, Results::reusable());
    let edited = wrapping("let kept = value; return .{ value = kept };");
    let edited: Vec<(&str, &str)> = edited
        .iter()
        .map(|(path, text)| (*path, text.as_str()))
        .collect();
    let (_, checked) = rechecked_functions(&edited, results);
    assert_eq!(
        checked,
        ["Left", "Wrap"],
        "the first caller, then `Wrap<i32>`"
    );
}

#[test]
fn a_run_of_a_reused_body_checks_nothing_again() {
    let utils = ("app:utils", "fn Twice(n: i32) -> i32 { return n * 2; }");
    let main = |given: i32| {
        format!(
            "import \"app:utils\";\nconst Width: i32 = utils::Twice({given});\nfn main() {{ let w: [6]i32 = [(0..Width)...]; }}"
        )
    };
    let first = main(3);
    let (results, _) = rechecked_functions(&[utils, ("app:main", &first)], Results::reusable());
    // `Width` is checked again and runs `Twice`, whose body is reused.
    let edited = main(4);
    let (reused, checked) = rechecked_functions(&[utils, ("app:main", &edited)], results);
    assert!(!checked.contains(&"Twice".to_string()), "{checked:?}");
    let (fresh, _) = rechecked_functions(&[utils, ("app:main", &edited)], Results::reusable());
    let program = load(&[utils, ("app:main", &edited)]);
    let shown = messages(&program, &reused);
    assert_eq!(shown, messages(&program, &fresh));
    assert_eq!(shown, ["`[6]i32` needs 6 values, found 8"]);
}

/// The modules of the slot tests: `user` reads `lib::Two` alone.
const LIB: (&str, &str) = (
    "app:lib",
    "fn Ten() -> i32 { return 10; }\nfn Two() -> i32 { return 2; }",
);
const USER: (&str, &str) = (
    "app:user",
    "import \"app:lib\";\nfn Use() -> i32 { return lib::Two(); }",
);
const USES: (&str, &str) = (
    "app:main",
    "import \"app:user\";\nfn main() { let x = user::Use(); }",
);

/// A declaration keeps its slot when another is written above it, so a
/// module that reads it is not checked again: only its own module is.
#[test]
fn a_declaration_moved_down_keeps_its_readers() {
    let first = load(&[LIB, USER, USES]);
    let (results, _) = checked_modules(&first, Results::reusable());
    let lib = (
        "app:lib",
        "fn Zero() -> i32 { return 0; }\nfn Ten() -> i32 { return 10; }\nfn Two() -> i32 { return 2; }",
    );
    let second = load_after(&[lib, USER, USES], project::Load::Reuse(&first));
    let (results, checked) = checked_modules(&second, results);
    assert_eq!(checked, ["app:lib"]);
    let shown = messages(&second, &results);
    assert!(shown.is_empty(), "{shown:?}");
}

/// A declaration removed, across a load that is not checked, and written
/// again takes its slot back: what was found before still holds, so the
/// program, as it was, is not checked again.
#[test]
fn a_declaration_written_again_keeps_its_slot() {
    let first = load(&[LIB, USER, USES]);
    let (results, _) = checked_modules(&first, Results::reusable());
    let lib = (
        "app:lib",
        "import \"app:missing\";\nfn Ten() -> i32 { return 10; }",
    );
    let unchecked = load_after(&[lib, USER, USES], project::Load::Reuse(&first));
    assert!(!unchecked.checkable);
    let third = load_after(&[LIB, USER, USES], project::Load::Reuse(&unchecked));
    let (results, checked) = checked_modules(&third, results);
    assert!(checked.is_empty(), "{checked:?}");
    let shown = messages(&third, &results);
    assert!(shown.is_empty(), "{shown:?}");
}

/// A name declared twice keeps its first declaration, so a module that
/// reads it is not checked again when a second one is written: only the
/// module that declares both is, and reports it.
#[test]
fn a_second_declaration_of_a_name_keeps_its_readers() {
    let first = load(&[LIB, USER, USES]);
    let (results, _) = checked_modules(&first, Results::reusable());
    let lib = (
        "app:lib",
        "fn Ten() -> i32 { return 10; }\nfn Two() -> i32 { return 2; }\nfn Two() -> i32 { return 3; }",
    );
    let second = load_after(&[lib, USER, USES], project::Load::Reuse(&first));
    let (results, checked) = checked_modules(&second, results);
    assert_eq!(checked, ["app:lib"]);
    let reused: Vec<String> = reused_files(&results);
    assert!(
        reused.iter().any(|path| path.ends_with("user.peep")),
        "{reused:?}"
    );
    let (fresh, _) = checked_modules(&second, Results::reusable());
    assert_eq!(messages(&second, &results), messages(&second, &fresh));
}

/// An alias given another type checks again a module that reads a
/// signature naming it, though the signature's text is the same, as a
/// fresh compile does.
#[test]
fn an_alias_edit_checks_readers_of_a_signature_naming_it() {
    let lib = ("app:lib", "type M = i32;\nfn F() -> M { return 1; }");
    let main = (
        "app:main",
        "import \"app:lib\";\nfn main() { let a: i32 = lib::F(); }",
    );
    let (first, _) = recompile(&[lib, main], Results::reusable());
    assert_eq!(messages(&load(&[lib, main]), &first), Vec::<String>::new());
    let edited = ("app:lib", "type M = i64;\nfn F() -> M { return 1; }");
    let (second, checked) = recompile(&[edited, main], first);
    assert_eq!(checked, ["app:lib", "app:main"]);
    let (fresh, _) = recompile(&[edited, main], Results::reusable());
    let program = load(&[edited, main]);
    assert_eq!(messages(&program, &second), messages(&program, &fresh));
}

/// An edit of the alias a `const` value's type names reaches the calls
/// and the body of its function, as a fresh compile does.
#[test]
fn an_alias_edit_reaches_calls_through_a_const_value_type() {
    let lib =
        |alias: &str| format!("type M = {alias};\nfn F(const n: M) -> i32 {{\n    return n;\n}}");
    let main = (
        "app:main",
        "import \"app:lib\";\nfn main() {\n    let a = lib::F(true);\n}",
    );
    let first = lib("i32");
    let (results, _) = recompile(&[("app:lib", &first), main], Results::reusable());
    let edited = lib("bool");
    let edited = [("app:lib", edited.as_str()), main];
    let (second, _) = recompile(&edited, results);
    let (fresh, _) = recompile(&edited, Results::reusable());
    let program = load(&edited);
    let wanted = ["mismatched types: expected `i32`, found `M (aka bool)`"];
    assert_eq!(messages(&program, &fresh), wanted);
    assert_eq!(messages(&program, &second), wanted);
}

/// A generic body's calls check each copy's signature; a later call of
/// another copy still takes the `const` value's own type, `T`, not an
/// earlier copy's.
#[test]
fn each_copy_takes_the_written_const_value_type() {
    let found = diagnostics(&[(
        "app:main",
        "fn F<T>(const n: T) -> T {
    return n;
}

fn G<U>() -> bool {
    let a: i32 = F::<i32>(1);
    return F::<bool>(true);
}

fn main() {
    let b: bool = G::<u8>();
    let c: i32 = F::<i32>(5);
}",
    )]);
    assert_eq!(found, expected(&[]));
}

/// A constraint that fails in the function's own check still lets its
/// body be checked, its `const` value of the type written.
#[test]
fn a_failed_constraint_checks_a_body_with_a_const_value() {
    let found = diagnostics(&[(
        "app:main",
        "fn F(const n: i32)
where
    n: Absent
{
    let y: bool = n;
}",
    )]);
    let wanted = [
        ("T0002", "unknown name `Absent`", "Absent"),
        (
            "T0001",
            "mismatched types: expected `bool`, found `i32`",
            "n",
        ),
    ];
    assert_eq!(found, expected(&wanted));
}

/// A compile for another target reuses nothing of one before: its type
/// table lays types out for the target it was made for.
#[test]
fn a_compile_for_another_target_reuses_nothing() {
    let main = (
        "app:main",
        "struct P { x: usize }\nfn main() { let p = P::{ x = 1 }; }",
    );
    let loaded = load(&[main]);
    let (first, _) = checked_modules(&loaded, Results::reusable());
    let i686 = machine::Machine::named("i686-linux").unwrap();
    let mut checked = Vec::new();
    run(
        &loaded,
        i686,
        first,
        false,
        Some(Output::Mir(&mut |CheckedFunction { module, .. }| {
            checked.push(loaded.modules[module.index()].path.clone());
        })),
    );
    assert_eq!(checked, ["app:main"]);
}

#[test]
fn call_labels_follow_names_inside_an_imported_signature() {
    let main = (
        "app:main",
        "import \"app:lib\";
         fn valid() { lib::Take(1); }
         fn extra() { lib::Take(1, 2); }
         fn main() { lib::Take(true); }",
    );
    let old = ("app:lib", "fn Take(n: i32) {}");
    let (mut results, _) = rechecked_functions(&[old, main], Results::reusable());
    for (text, parameter, expected) in [
        (
            "fn    Take(n: i32) {}",
            "n: i32",
            &["Take", "extra", "main"][..],
        ),
        ("\n\nfn    Take(n: i32) {}", "n: i32", &[]),
        ("\n\nfn    Take(n: i32) { let x = n; }", "n: i32", &["Take"]),
        (
            "\n\nfn    Take(longer_name: i32) { let x = longer_name; }",
            "longer_name: i32",
            &["Take", "extra", "main"],
        ),
        (
            "fn    Take(longer_name: i32) { let x = longer_name; }",
            "longer_name: i32",
            &[],
        ),
    ] {
        let files = [("app:lib", text), main];
        let (next, checked) = rechecked_functions(&files, results);
        let report = reported(&load(&files), &next);
        let labels: Vec<_> = report
            .diagnostics
            .iter()
            .flat_map(|d| &d.labels[1..])
            .map(|label| {
                let (file, span) = report.sources.locate(&label.at);
                file.slice(span)
            })
            .collect();
        assert_eq!(labels, ["Take", parameter], "{text}");
        assert_eq!(checked, expected, "{text}");
        results = next;
    }
}

#[test]
fn a_spread_cannot_fill_a_missing_fixed_argument() {
    let source = |args: &str| {
        format!("fn take(a: i32, b: bool, rest: ...i32) {{}} fn main() {{ take({args}); }}")
    };
    let short = source("true, [1]...");
    let full = source("1, true, [1]...");
    let edits = messages_kept_as_fresh(&[
        &[("app:main", &short)],
        &[("app:main", &full)],
        &[("app:main", &source("true, [1]..., 2, [3]..."))],
        &[("app:main", &short)],
    ]);
    assert_eq!(
        edits[0],
        ["`take` takes at least 2 arguments, but 1 was given before the spread"]
    );
    assert!(edits[1].is_empty(), "{edits:?}");
    assert_eq!(edits[2], edits[0]);
    assert_eq!(edits[3], edits[0]);
}

#[test]
fn swapping_spreads_keeps_the_range_constraint_until_the_call_is_complete() {
    let source = |args: &str| {
        format!(
            "fn take<T>(a: T, b: bool, rest: ...T) {{}} \
             fn test(n: i64, flags: [1]bool) {{ take(n, {args}); }}"
        )
    };
    let first = source("(0..3)..., flags...");
    let mut edits = messages_kept_as_fresh(&[
        &[("app:main", &first)],
        &[("app:main", &source("flags..., (0..3)..."))],
        &[("app:main", &source("true, [n]..., (0..3)..."))],
        &[("app:main", &first)],
    ]);
    // The label on flags moves across the missing argument.
    for messages in &mut edits {
        messages.sort_unstable();
    }
    assert_eq!(
        edits[0],
        [
            "`take` takes at least 2 arguments, but 1 was given before the spread",
            "a range supplies integers, but this spread supplies `bool`",
        ]
    );
    assert_eq!(edits[1], edits[0]);
    assert!(edits[2].is_empty(), "{edits:?}");
    assert_eq!(edits[3], edits[0]);
}

#[test]
fn missing_arguments_are_examples_only_and_follow_the_call() {
    let lib = ("app:lib", "fn Take(a: i32, b: bool, c: i32) {}");
    let mut results = Results::reusable();
    for space in ["", "\n\n", ""] {
        let text = format!("import \"app:lib\";{space}fn main() {{ lib::Take(true); }}");
        let files = [lib, ("app:main", &text)];
        (results, _) = rechecked_functions(&files, results);
        let report = reported(&load(&files), &results);
        let [error] = report.diagnostics.as_slice() else {
            panic!("{:?}", report.diagnostics);
        };
        let labels: Vec<_> = error
            .labels
            .iter()
            .map(|label| {
                let (file, span) = report.sources.locate(&label.at);
                file.slice(span)
            })
            .collect();
        assert_eq!(labels, ["true", "a: i32", "c: i32"]);
        let [example] = error.notes.as_slice() else {
            panic!("{:?}", error.notes);
        };
        assert!(example.fixes().is_empty());
        let [before, after] = example.shown_edits.as_slice() else {
            panic!("{example:?}");
        };
        assert_eq!(before.new_text, "/* i32 */, ");
        assert_eq!(after.new_text, ", /* i32 */");
        let at = text.find("true").unwrap();
        assert_eq!(report.sources.locate(&before.at).1, source::Span::at(at));
        assert_eq!(report.sources.locate(&after.at).1, source::Span::at(at + 4));
    }
}

#[test]
fn a_signature_edit_checks_its_importers() {
    let (first, _) = recompile(&[UTILS, OTHER, MAIN], Results::reusable());
    let utils = (
        "app:utils",
        "fn Add(a: i64, b: i64) -> i64 { return a + b; }",
    );
    let (_, checked) = recompile(&[utils, OTHER, MAIN], first);
    assert_eq!(checked, ["app:utils", "app:main"]);
}

/// A type's function moved to another type is a new name for its importers.
#[test]
fn a_function_moved_to_another_type_checks_its_importers() {
    let utils = |owner: &str| {
        format!("struct Point {{ x: i32 }}\nstruct Line {{ x: i32 }}\nfn {owner}::Make() {{}}")
    };
    let (point, line) = (utils("Point"), utils("Line"));
    let main = (
        "app:main",
        "import \"app:utils\";\nfn main() { utils::Point::Make(); }",
    );
    let (first, _) = recompile(&[("app:utils", &point), main], Results::reusable());
    let (second, checked) = recompile(&[("app:utils", &line), main], first);
    assert_eq!(checked, ["app:utils", "app:main"]);
    let program = load(&[("app:utils", &line), main]);
    assert_eq!(
        messages(&program, &second),
        ["unknown name `Make` in type `Point`"]
    );
}

#[test]
fn reused_failures_keep_the_signature_private_to_its_body() {
    let original = "const K = MissingValue;
fn Read(n: i32) -> i32 where n: MissingBound { return K; }
fn main() { let b: bool = Read(1); }";
    let caller = original.replace("Read(1)", "Read(2); let v = K");
    let repaired = caller.replace("MissingValue", "true");
    let missing = ["unknown name `MissingValue`", "unknown name `MissingBound`"];
    let mut previous = Results::reusable();
    for (source, errors) in [
        (original, missing),
        (&caller, missing),
        (
            &repaired,
            [
                "unknown name `MissingBound`",
                "mismatched types: expected `i32`, found `bool`",
            ],
        ),
    ] {
        let program = load(&[("app:main", source)]);
        (previous, _) = checked_modules(&program, previous);
        // Reporting merges duplicates. A failed constant must be checked only once.
        assert_eq!(
            previous
                .checks(program.entry.unwrap())
                .emitted_diagnostics()
                .len(),
            errors.len()
        );
        assert_eq!(messages(&program, &previous), errors);
    }
}

#[test]
fn a_failed_constraint_cannot_give_an_external_function_a_body() {
    let found = diagnostics(&[(
        "app:main",
        "#[extern(\"read\")]
         fn Read(n: i32) -> i32 where n: Missing { return true; }
         fn main() {}",
    )]);
    assert_eq!(
        found,
        expected(&[("T0002", "unknown name `Missing`", "Missing")])
    );
}

#[test]
fn a_struct_edit_rechecks_a_body_with_a_failed_constraint() {
    let text = "struct Point { x: i32 }
fn Read(point: Point) -> i32 where point: Missing { return point.x; }
fn Other() {}";
    let original = [("app:main", text)];
    let (first, _) = rechecked_functions(&original, Results::reusable());
    let (same, checked) = rechecked_functions(&original, first);
    assert!(checked.is_empty());

    let edited = text.replace("x: i32", "x: bool");
    let changed = [("app:main", edited.as_str())];
    let (results, checked) = rechecked_functions(&changed, same);
    assert_eq!(checked, ["Read"]);
    assert_eq!(
        messages(&load(&changed), &results),
        [
            "unknown name `Missing`",
            "mismatched types: expected `i32`, found `bool`"
        ]
    );
}

#[test]
fn a_struct_field_edit_checks_its_importers() {
    let utils = |point: &str| format!("fn Add(a: i32, b: i32) -> i32 {{ return a + b; }}\n{point}");
    let (start, retyped, renamed) = (
        utils("struct Point { x: i32 }"),
        utils("struct Point { x: i64 }"),
        utils("struct Point { y: i64 }"),
    );
    let main = (
        "app:main",
        "import \"app:utils\";\nfn main(point: utils::Point) {}",
    );
    let (first, _) = recompile(&[("app:utils", &start), main], Results::reusable());
    let (second, checked) = recompile(&[("app:utils", &retyped), main], first);
    // `Add` reads nothing of `Point`, so it is reused.
    assert_eq!(checked, ["app:main"], "a field's type");
    let (_, checked) = recompile(&[("app:utils", &renamed), main], second);
    assert_eq!(checked, ["app:main"], "a field's name");
}

/// The old function had no dependency on the struct. Its new field access
/// can be checked before the edit to the struct has been processed.
#[test]
fn a_new_field_read_uses_the_current_declaration() {
    let before = [(
        "app:main",
        "fn Enabled() {} struct User { active: bool } fn main() {}",
    )];
    let text = include_str!("../../../../test_programs/structs/negative_forward_field.peep");
    let edited = [("app:main", text)];
    let fixed = text.replace("active: i32", "active: bool");
    let found = messages_kept_as_fresh(&[&before, &edited, &edited, &[("app:main", &fixed)]]);
    assert!(found[0].is_empty());
    assert_eq!(found[1], ["mismatched types: expected `bool`, found `i32`"]);
    assert_eq!(found[2], found[1]);
    assert!(found[3].is_empty());
}

/// A field's or a payload's type edited to one of the same size and
/// alignment keeps its type's layout, but a reader of it is checked again.
#[test]
fn a_part_edit_keeping_the_layout_checks_its_readers() {
    let cases = [
        (
            "struct Point { x: TYPE }",
            "fn Read(point: utils::Point) -> i32 {\n    return point.x;\n}",
        ),
        (
            "enum Shape { Circle: TYPE }",
            "fn Read(shape: utils::Shape) -> i32 {
    match shape {
        utils::Shape::Circle::(radius) => {
            return radius;
        }
    }
}",
        ),
    ];
    for (utils, read) in cases {
        let main_text = format!("import \"app:utils\";\n{read}");
        let main = ("app:main", main_text.as_str());
        let start = utils.replace("TYPE", "i32");
        let retyped = utils.replace("TYPE", "u32");
        let (first, _) = recompile(&[("app:utils", &start), main], Results::reusable());
        let edited = [("app:utils", retyped.as_str()), main];
        let (second, checked) = recompile(&edited, first);
        assert_eq!(checked, ["app:main"], "{utils}");
        let program = load(&edited);
        assert_eq!(
            messages(&program, &second),
            ["mismatched types: expected `i32`, found `u32`"],
            "{utils}"
        );
    }
}

/// Each compile of `declarations`, kept from one to the next, reports what
/// a fresh compile does. Given a size, `C` has it: `1 / (N - size)` divides
/// by zero only then. Given none, `C` is invalid: an unknown type in it.
fn assert_sizes_of_c(compiles: &[(&str, Option<u64>)]) {
    let core = (
        "core:global",
        "#[builtin]\nfn size_of<T>(T: type) -> usize;",
    );
    let mut results = Results::reusable();
    for &(declarations, size) in compiles {
        let check = size.map_or(String::new(), |size| {
            format!("const N: usize = size_of(C);\nconst Z: usize = 1 / (N - {size});\n")
        });
        let text = format!("{declarations}\n{check}fn main(c: C) {{}}");
        let files = [core, ("app:main", text.as_str())];
        (results, _) = recompile(&files, results);
        let (fresh, _) = recompile(&files, Results::reusable());
        let program = load(&files);
        let expected = messages(&program, &fresh);
        let divides_by_zero = (expected.iter()).any(|message| message.contains("division by zero"));
        assert_eq!(divides_by_zero, size.is_some(), "{text}: {expected:?}");
        let unknown = (expected.iter()).any(|message| message.starts_with("unknown type"));
        assert_eq!(unknown, size.is_none(), "{text}: {expected:?}");
        assert_eq!(messages(&program, &results), expected, "{text}");
    }
}

/// A struct whose field changes type but keeps its placement still lays
/// out again what was made from it while it was being checked: the tuple
/// `(A, B<i32>)` loses its layout when `B<i32>` shrinks inside `A`'s check.
#[test]
fn a_field_edit_keeping_the_placement_lays_out_what_holds_it() {
    assert_sizes_of_c(&[
        (
            "struct A { x: i32 }\nstruct B<T> { y: A, z: T }\nstruct C { pair: (A, B<i32>) }",
            Some(12),
        ),
        (
            "struct A { x: B<i32> }\nstruct B<T> { z: T }\nstruct C { pair: (A, B<i32>) }",
            Some(8),
        ),
    ]);
}

/// A struct that fails in one compile and is restored with its earlier
/// fields in the next lays out again what was made from it meanwhile.
#[test]
fn a_struct_restored_after_a_failure_lays_out_what_holds_it() {
    let holds = "struct C { pair: (A, B) }";
    assert_sizes_of_c(&[
        (
            &format!("struct A {{ x: i32 }}\nstruct B {{ y: i32 }}\n{holds}"),
            Some(8),
        ),
        (
            &format!("struct A {{ x: Missing }}\nstruct B {{ y: i64 }}\n{holds}"),
            None,
        ),
        (
            &format!("struct A {{ x: i32 }}\nstruct B {{ y: i64 }}\n{holds}"),
            Some(16),
        ),
    ]);
}

#[test]
fn a_deleted_tuple_needs_no_layout_when_its_parts_change() {
    let before = [(
        "app:main",
        "struct A { x: i32 } struct B { y: i32 } struct C { pair: ([2]A, B) } fn main() {}",
    )];
    let edited = [(
        "app:main",
        "struct A { x: Missing } struct B { y: i64 } fn main() {}",
    )];
    let found = messages_kept_as_fresh(&[&before, &edited, &before]);
    assert!(found[0].is_empty());
    assert_eq!(found[1], ["unknown type `Missing`"]);
    assert!(found[2].is_empty());
}

/// Compare messages, labelled source locations and suggested edits. The
/// same mismatch can survive an edit while the suggested type name changes.
fn described<O>(program: &model::program::Program, results: &Results<O>) -> Vec<String> {
    let report = reported(program, results);
    let label = |label: &diagnostics::Label| {
        let (file, span) = report.sources.locate(&label.at);
        format!(
            "`{}` at {}:{}: {}",
            file.slice(span),
            source::path_text(file.disk_path()),
            span.start,
            label.message
        )
    };
    (report.diagnostics.iter())
        .map(|diagnostic| {
            let labels = diagnostic.labels.iter().map(label);
            let edits = diagnostic.notes.iter().flat_map(|note| note.fixes());
            std::iter::once(diagnostic.message.clone())
                .chain(labels)
                .chain(edits.map(|edit| edit.new_text.clone()))
                .collect::<Vec<_>>()
                .join(" | ")
        })
        .collect()
}

/// Each program of `steps`, compiled in turn with what the one before
/// kept, reports what a fresh compile of it does, labels too; their
/// messages.
fn messages_kept_as_fresh(steps: &[&[(&str, &str)]]) -> Vec<Vec<String>> {
    let mut results = Results::reusable();
    let mut previous: Option<model::program::Program> = None;
    let mut all = Vec::new();
    for files in steps {
        // As an editor loads it: after the program before, keeping its
        // declarations' slots.
        let program = match &previous {
            Some(before) => load_after(files, project::Load::Reuse(before)),
            None => load(files),
        };
        (results, _) = checked_modules(&program, results);
        let fresh_program = load(files);
        let (fresh, _) = checked_modules(&fresh_program, Results::default());
        let expected = described(&fresh_program, &fresh);
        assert_eq!(described(&program, &results), expected, "{files:?}");
        all.push(messages(&fresh_program, &fresh));
        previous = Some(program);
    }
    all
}

#[test]
fn editing_a_nested_constant_argument_keeps_both_call_errors() {
    let complete = "fn same(const a: i32, const b: i32) {}
        fn f(a: i32) -> i32 { return a; }
        fn main() { same(-f(1), 2); }";
    let short = complete.replace("f(1), 2", "f()");
    let valid = [("app:main", complete)];
    let broken = [("app:main", short.as_str())];
    let edits = messages_kept_as_fresh(&[&valid, &broken, &valid, &broken]);
    assert!(edits[0].is_empty(), "{edits:?}");
    assert_eq!(
        edits[1],
        [
            "`same` takes 2 arguments, but 1 was given",
            "`f` takes 1 argument, but 0 were given",
        ]
    );
    assert!(edits[2].is_empty(), "{edits:?}");
    assert_eq!(edits[3], edits[1]);
}

#[test]
fn editing_a_missing_argument_keeps_only_certain_traps() {
    let short = "fn need(const a: u8, const b: i64) {}
        fn main() { need(1 / (1u8 - 1u8)); }";
    let valid = short.replace("1u8 - 1u8", "0u8 - 1u8");
    let broken = [("app:main", short)];
    let fixed = [("app:main", valid.as_str())];
    let edits = messages_kept_as_fresh(&[&broken, &fixed, &broken]);
    let count = "`need` takes 2 arguments, but 1 was given";
    assert_eq!(edits[0], [count, "division by zero"]);
    assert_eq!(edits[1], [count]);
    assert_eq!(edits[2], edits[0]);
}

#[test]
fn editing_a_literal_changes_the_nested_operator_type() {
    let source = "fn need(a: u8, b: u8) {} fn main() { need(1 + { 1 / 0 }); }";
    let changed = source.replace("1 +", "1.0 +");
    let integer = [("app:main", source)];
    let float = [("app:main", changed.as_str())];
    let edits = messages_kept_as_fresh(&[&integer, &float, &integer]);
    let count = "`need` takes 2 arguments, but 1 was given";
    assert_eq!(edits[0], [count, "division by zero"]);
    assert_eq!(edits[1], [count, "no parameter of `need` takes `f64`"]);
    assert_eq!(edits[2], edits[0]);
}

#[test]
fn missing_arguments_keep_errors_shared_by_both_positions() {
    for (ty, bad, good, error) in [
        (
            "f32",
            "1 + { 1 << 8 }",
            "1 + { 1 + 8 }",
            "mismatched types: expected `f32`, found `i32`",
        ),
        (
            "f32",
            "1.0 + { 1 << 8 }",
            "1.0 + { 1 + 8 }",
            "mismatched types: expected `f32`, found `i32`",
        ),
        (
            "u8",
            "{ 1 } + 1.5",
            "{ 1 } + 1",
            "mismatched types: expected `u8`, found `f64`",
        ),
    ] {
        let source =
            |args: &str| format!("fn need(a: {ty}, b: {ty}) {{}} fn main() {{ need({args}); }}");
        let short = source(bad);
        let first = source(&format!("{bad}, 0"));
        let second = source(&format!("0, {bad}"));
        let fixed = source(&format!("0, {good}"));
        let edits = messages_kept_as_fresh(&[
            &[("app:main", &short)],
            &[("app:main", &first)],
            &[("app:main", &second)],
            &[("app:main", &fixed)],
            &[("app:main", &short)],
        ]);
        assert_eq!(
            edits[0],
            ["`need` takes 2 arguments, but 1 was given", error]
        );
        assert_eq!(edits[1], [error]);
        assert_eq!(edits[2], [error]);
        assert!(edits[3].is_empty(), "{edits:?}");
        assert_eq!(edits[4], edits[0]);
    }
}

#[test]
fn grouping_and_parameter_order_keep_the_operand_mismatch() {
    let count = "`need` takes 2 arguments, but 1 was given";
    let mismatch = "mismatched types: expected a floating-point value, found `i32`";
    for (a, b) in [("f32", "f64"), ("f64", "f32")] {
        let source = |left: &str| {
            format!("fn need(a: {a}, b: {b}) {{}} fn main() {{ need({left} + {{ 1 << 8 }}); }}")
        };
        let edits = messages_kept_as_fresh(&[
            &[("app:main", &source("1"))],
            &[("app:main", &source("(1)"))],
            &[("app:main", &source("{ 1 }"))],
            &[("app:main", &source("unsafe { 1 }"))],
        ]);
        for errors in edits {
            assert_eq!(errors, [count, mismatch]);
        }
    }
}

#[test]
fn editing_a_missing_argument_keeps_the_selected_match_arm() {
    let open = "fn need(const a: i32, const b: i64) {}
        fn g(n: i32) { need(match true { true => 7, false => n }); }";
    let fixed = open.replace("const a: i32", "flag: bool");
    let reads = fixed.replace("match true", "match false");
    let open_reads = open.replace("match true", "match false");
    let ambiguous = [("app:main", open)];
    let skipped = [("app:main", fixed.as_str())];
    let required = [("app:main", reads.as_str())];
    let selected = [("app:main", open_reads.as_str())];
    let edits = messages_kept_as_fresh(&[&ambiguous, &skipped, &required, &selected, &ambiguous]);
    let count = "`need` takes 2 arguments, but 1 was given";
    assert_eq!(edits[0], [count]);
    assert_eq!(edits[1], [count]);
    assert_eq!(
        edits[2],
        [
            count,
            "the value of a constant must be known at compile time"
        ]
    );
    assert_eq!(edits[3], edits[2]);
    assert_eq!(edits[4], edits[0]);
}

#[test]
fn editing_a_missing_argument_changes_when_interface_methods_are_needed() {
    let short = "fn No<T>(T: type) -> bool { return false; }
        struct B<T> { x: T }
        iface I { fn a(&self) -> i32, fn b(&self) -> i32, }
        fn B<T>::a(&self) -> i32 where T: No { return 1; }
        fn B<T>::b(&self) -> i32 where T: No { return 2; }
        fn read(v: &I) -> i32 { return v.a(); }
        fn need(flag: bool, const n: i32) {}
        fn unused<U>(x: &B<bool>) { need(read(x) as i32); }";
    let full = short.replace("need(read", "need(true, read");
    let mixed = short.replace("flag: bool", "flag: i32");
    let twice = short.replace("read(x)", "(read(x) + read(x))");
    let missing = short.replace("::b(", "::other(");
    let missing_full = full.replace("::b(", "::other(");
    let range = missing.replace("need(read(x) as i32)", "let a = [(0..read(x))...]");
    let required = [("app:main", short)];
    let complete = [("app:main", full.as_str())];
    let ambiguous = [("app:main", mixed.as_str())];
    let separate = [("app:main", twice.as_str())];
    let incomplete = [("app:main", missing.as_str())];
    let incomplete_full = [("app:main", missing_full.as_str())];
    let forced = [("app:main", range.as_str())];
    let edits = messages_kept_as_fresh(&[
        &required,
        &complete,
        &ambiguous,
        &separate,
        &forced,
        &incomplete,
        &incomplete_full,
        &complete,
        &required,
    ]);
    let count = "`need` takes 2 arguments, but 1 was given";
    let constraint = "`T: No` is false for `B::a<bool>`";
    assert_eq!(edits[0], [count, constraint]);
    assert_eq!(edits[1], [constraint]);
    assert_eq!(edits[2], [count]);
    assert_eq!(edits[3], [count, constraint, constraint]);
    let missing_method = "`B<bool>` does not implement `I`: it has no method `b`";
    assert_eq!(edits[4], [missing_method]);
    assert_eq!(edits[5], [count, missing_method]);
    assert_eq!(edits[6], edits[4]);
    assert_eq!(edits[7], edits[1]);
    assert_eq!(edits[8], edits[0]);
}

#[test]
fn changing_a_type_argument_can_require_a_constant() {
    let ordinary = "fn need<T>(T: type, x: T, const count: i32) {}
        fn id<T>(x: T) -> T { return x; }
        fn g(n: i32) { need(i32, id(n)); }";
    let constant = ordinary.replace("need(i32", "need(bool");
    let mixed = [("app:main", ordinary)];
    let forced = [("app:main", constant.as_str())];
    let edits = messages_kept_as_fresh(&[&mixed, &forced, &mixed]);
    let count = "`need` takes 3 arguments, but 2 were given";
    assert_eq!(edits[0], [count]);
    assert_eq!(
        edits[1],
        [
            count,
            "the value of a constant must be known at compile time"
        ]
    );
    assert_eq!(edits[2], edits[0]);
}

#[test]
fn a_shifted_type_argument_still_depends_on_its_declaration() {
    let main = (
        "app:main",
        "import \"app:lib\";
        fn take<T, U>(flag: bool, T: type, n: T, U: type) {}
        fn main() { take(lib::Number, 300); }",
    );
    let narrow = [("app:lib", "type Number = u8;"), main];
    let wide = [("app:lib", "type Number = i32;"), main];
    let edits = messages_kept_as_fresh(&[&narrow, &wide, &narrow]);
    let count = "`take` takes 4 arguments, but 2 were given";
    assert_eq!(
        edits[0],
        [count, "literal `300` does not fit `Number (aka u8)`"]
    );
    assert_eq!(edits[1], [count]);
    assert_eq!(edits[2], edits[0]);
}

#[test]
fn reordering_imports_keeps_the_same_cast_edit_as_a_fresh_check() {
    let lib = ("app:lib", "type UserId u64; fn Take(id: UserId) {}");
    let main = |first, second| {
        format!(
            "import \"app:lib\" as {first}; import \"app:lib\" as {second};
             fn main() {{ geo::Take(42u64); }}"
        )
    };
    let before = [lib, ("app:main", &main("geo", "ids"))];
    let swapped = [lib, ("app:main", &main("ids", "geo"))];
    let renamed = [lib, ("app:main", &main("alt", "geo"))];
    for errors in messages_kept_as_fresh(&[&before, &swapped, &renamed, &before]) {
        assert_eq!(errors, ["mismatched types: expected `UserId`, found `u64`"]);
    }
}

/// A copy's layout reaches what holds it, through a struct and an array:
/// `B`'s field made a reference gives `W<i32>` a loan, which a raw pointer
/// to `C` may not hold and 4097 of which no array may.
#[test]
fn a_copy_layout_edit_reaches_what_holds_it() {
    let lib = |x: &str| {
        format!(
            "struct B<T> {{ x: {x}, y: T }}\ntype BI = B<i32>;\nstruct W<T> {{ b: BI, y: T }}\ntype WI = W<i32>;"
        )
    };
    let (plain, loan) = (lib("i64"), lib("&i32"));
    let main = "import \"app:lib\";\nstruct C { w: lib::W<i32> }\nstruct Many { w: [4097]lib::W<i32> }\nfn Closed(mut c: C) {\n    let p = @c;\n}\nfn main() {}";
    let steps: [&[(&str, &str)]; 3] = [
        &[("app:lib", &plain), ("app:main", main)],
        &[("app:lib", &loan), ("app:main", main)],
        &[("app:lib", &plain), ("app:main", main)],
    ];
    let found = messages_kept_as_fresh(&steps);
    assert!(found[0].is_empty(), "{:?}", found[0]);
    assert_eq!(found[1].len(), 2, "{:?}", found[1]);
    assert!(found[2].is_empty(), "{:?}", found[2]);
}

/// The layout of what a function copy returns reaches each caller: the
/// enum `E<i32>` gains a loan when `X` becomes a reference.
#[test]
fn a_returned_copy_layout_edit_reaches_each_caller() {
    let program = |x: &str| {
        format!(
            "type X = {x};\nenum E<T> {{ One: T, Other: X }}\nfn Make<T>(v: T) -> E<T> {{\n    return E::<T>::One::(v);\n}}\nfn A() {{\n    let mut e = Make::<i32>(1);\n    let p = @e;\n}}\nfn B() {{\n    let mut e = Make::<i32>(2);\n    let p = @e;\n}}\nfn main() {{}}"
        )
    };
    let (plain, loan) = (program("i64"), program("&i32"));
    let steps: [&[(&str, &str)]; 3] = [
        &[("app:main", &plain)],
        &[("app:main", &loan)],
        &[("app:main", &plain)],
    ];
    let found = messages_kept_as_fresh(&steps);
    assert!(found[0].is_empty(), "{:?}", found[0]);
    assert_eq!(found[1].len(), 2, "{:?}", found[1]);
    assert!(found[2].is_empty(), "{:?}", found[2]);
}

/// A call can be open while its result needs a new copy of a type whose
/// name survived an edit. The old field list must not serve the new reader.
#[test]
fn a_generic_call_reads_the_current_copy_of_its_result() {
    let program = |fields: &str, user: &str| {
        format!(
            "struct Box<T> {{ {fields} }}\nfn Get<T, V>(v: V, x: T) -> Box<T> {{ panic \"stop\"; }}\n{user}\nfn main() {{}}"
        )
    };
    let prime = program("value: T", "fn Prime(b: Box<i32>) {}");
    let reader = "fn Reader<U>(u: U) -> i32 { return Get::<i32, U>(u, 1).value; }";
    let moved = program("first: i32, value: T", reader);
    let changed = program("value: bool, extra: T", reader);
    let found = messages_kept_as_fresh(&[
        &[("app:main", &prime)],
        &[("app:main", &moved)],
        &[("app:main", &prime)],
        &[("app:main", &changed)],
        &[("app:main", &moved)],
    ]);
    assert_eq!(found[3], ["mismatched types: expected `i32`, found `bool`"]);
    for step in [0, 1, 2, 4] {
        assert!(found[step].is_empty(), "{:?}", found[step]);
    }
}

/// A call can make a field or payload invalid without ever selecting it.
#[test]
fn an_open_result_tracks_edits_to_its_parts() {
    let caller = (
        "app:main",
        "import \"app:lib\";\nfn F<U>() { lib::Make::<&i32, U>(); }\nfn main() {}",
    );
    for declaration in [
        "struct Box<A,B> { x: [4096]A, y: B }",
        "enum Box<A,B> { Empty, X: [4096]A, Y: B }",
        "type Box<A,B> [4096]A;",
        "struct Inner<A,B> { x: [4096]A, y: B }\nstruct Box<A,B> { x: Inner<A,B> }",
    ] {
        let good = format!("{declaration}\nfn Make<A,B>() -> Box<A,B> {{ panic \"unused\"; }}");
        let bad = good.replace("4096", "4097");
        let valid = [("app:lib", good.as_str()), caller];
        let invalid = [("app:lib", bad.as_str()), caller];
        let found = messages_kept_as_fresh(&[&valid, &invalid, &valid]);
        assert!(found[0].is_empty(), "{found:?}");
        assert_eq!(
            found[1],
            ["`[4097]&i32` holds more than 4096 references and slices"]
        );
        assert!(found[2].is_empty(), "{found:?}");
    }
}

/// Indexing either unknown type gives the same undecided argument. Both calls
/// therefore use one invalid Box, whose error follows the first surviving call.
#[test]
fn an_open_result_reports_at_its_first_remaining_call() {
    let both = "struct Box<A,B> { x: [4097]A, y: B }
fn Make<A,B>(a: A, b: B) -> Box<A,B> { panic \"unused\"; }
fn F<U>(x: U, n: &i32) { Make(n, x[0]); }
fn G<V>(y: V, n: &i32) { Make(n, y[0]); }
fn main() {}";
    let second = both.replace("Make(n, x[0]);", "");
    let neither = second.replace("Make(n, y[0]);", "");
    let found = messages_kept_as_fresh(&[
        &[("app:main", both)],
        &[("app:main", &second)],
        &[("app:main", both)],
        &[("app:main", &neither)],
    ]);
    for errors in &found[..3] {
        assert_eq!(
            errors,
            &["`[4097]&i32` holds more than 4096 references and slices"]
        );
    }
    assert!(found[3].is_empty(), "{found:?}");
}

#[test]
fn an_edited_generic_interface_is_still_its_own_declaration() {
    let before = [(
        "app:main",
        "iface Holder<T> { fn held(&self) -> T, }\nfn main() {}",
    )];
    let after = [(
        "app:main",
        "iface Holder<T> { fn renamed(&self) -> T, }\nfn main() {}",
    )];
    for errors in messages_kept_as_fresh(&[&before, &after, &before]) {
        assert!(errors.is_empty(), "{errors:?}");
    }
}

/// An open use's field type read from a cache still reads the alias in it.
#[test]
fn an_alias_edit_reaches_an_open_field_read() {
    let program = |x: &str| {
        format!(
            "type X = {x};\nstruct B<T> {{ x: [1]X, y: T }}\nfn Read<U>(b: B<U>) -> i32 {{\n    return b.x[0];\n}}\nfn main() {{}}"
        )
    };
    let (first, edited) = (program("i32"), program("u32"));
    let found = messages_kept_as_fresh(&[&[("app:main", &first)], &[("app:main", &edited)]]);
    assert_eq!(found[1], ["mismatched types: expected `i32`, found `u32`"]);
}

/// An edit of a generic struct's field reaches a reader of one of its
/// copies, as an edit of a struct's field does.
#[test]
fn a_generic_struct_field_edit_reaches_readers_of_its_copy() {
    let main = (
        "app:main",
        "import \"app:utils\";\nfn Read(b: utils::B<i32>) -> i32 {\n    return b.x;\n}",
    );
    let start = ("app:utils", "struct B<T> { x: i32, y: T }");
    let edited = ("app:utils", "struct B<T> { x: u32, y: T }");
    let found = messages_kept_as_fresh(&[&[start, main], &[edited, main], &[start, main]]);
    assert!(found[0].is_empty(), "{:?}", found[0]);
    assert_eq!(found[1], ["mismatched types: expected `i32`, found `u32`"]);
    assert!(found[2].is_empty(), "{:?}", found[2]);
}

/// A copy named only behind a pointer before it is made is read again once
/// a call's result is laid out from it.
#[test]
fn a_copy_named_before_it_is_made_is_read_when_used() {
    let lib = |x: &str, prime: &str| {
        format!(
            "type X = {x};\nenum E<T> {{ One: T, Other: X }}\nfn Make<T>(v: T) -> E<T> {{\n    return E::<T>::One::(v);\n}}\nfn Prime() {{\n{prime}}}"
        )
    };
    let main = "import \"app:lib\";\nfn A(p: *lib::E<i32>) {\n    let mut e = lib::Make::<i32>(1);\n    let q = @e;\n}\nfn main() {}";
    let (plain, loan) = (lib("i64", ""), lib("&i32", "    let m = Make::<i32>(2);\n"));
    let found = messages_kept_as_fresh(&[
        &[("app:lib", &plain), ("app:main", main)],
        &[("app:lib", &loan), ("app:main", main)],
        &[("app:lib", &plain), ("app:main", main)],
    ]);
    assert!(found[0].is_empty(), "{:?}", found[0]);
    assert_eq!(found[1].len(), 1, "{:?}", found[1]);
    assert!(found[2].is_empty(), "{:?}", found[2]);
}

/// A payload a pattern binds reads its type: swapping what two payload
/// structs hold keeps the enum's layout but not theirs.
#[test]
fn a_payload_type_edit_reaches_its_binding() {
    let lib = |a: &str, b: &str| {
        format!(
            "struct A {{ x: {a} }}\nstruct B {{ x: {b} }}\nenum E<T> {{ One: A, Two: B, Other: T }}\ntype EI = E<i32>;"
        )
    };
    let main = "import \"app:lib\";\nfn f() {\n    let e = lib::E::<i32>::Other::(0);\n    match e {\n        lib::E::<i32>::One::(v) => {\n            let mut w = v;\n            let p = @w;\n        }\n        _ => {}\n    }\n}\nfn main() {}";
    let (plain, loan) = (lib("i64", "&i32"), lib("&i32", "i64"));
    let found = messages_kept_as_fresh(&[
        &[("app:lib", &plain), ("app:main", main)],
        &[("app:lib", &loan), ("app:main", main)],
        &[("app:lib", &plain), ("app:main", main)],
    ]);
    assert!(found[0].is_empty(), "{:?}", found[0]);
    assert_eq!(found[1].len(), 1, "{:?}", found[1]);
    assert!(found[2].is_empty(), "{:?}", found[2]);
}

/// A field taken reads its own type: a struct's layout counts what its
/// fields hold, so swapping what two of them hold keeps it.
#[test]
fn a_field_type_edit_reaches_its_reader() {
    let lib = |a: &str, b: &str| {
        format!(
            "struct A {{ x: {a} }}\nstruct B {{ x: {b} }}\nstruct W<T> {{ a: ?A, b: ?B, z: T }}\ntype WI = W<i32>;"
        )
    };
    let main = "import \"app:lib\";\nfn f() {\n    let mut w: lib::W<i32> = .{ a = none, b = none, z = 0 };\n    let p = @w.a;\n}\nfn main() {}";
    let (plain, loan) = (lib("i64", "&i32"), lib("&i32", "i64"));
    let found = messages_kept_as_fresh(&[
        &[("app:lib", &plain), ("app:main", main)],
        &[("app:lib", &loan), ("app:main", main)],
        &[("app:lib", &plain), ("app:main", main)],
    ]);
    assert!(found[0].is_empty(), "{:?}", found[0]);
    assert_eq!(found[1].len(), 1, "{:?}", found[1]);
    assert!(found[2].is_empty(), "{:?}", found[2]);
}

/// A case of an enum made generic needs the enum's type arguments, in a
/// compile that keeps the enum's old type too.
#[test]
fn a_case_of_an_enum_made_generic_needs_its_arguments() {
    let plain =
        "enum Maybe { Some: i32, None }\nfn f() {\n    let n = Maybe::None;\n}\nfn main() {}";
    let generic =
        "enum Maybe<T> { Some: T, None }\nfn f() {\n    let n = Maybe::None;\n}\nfn main() {}";
    let found = messages_kept_as_fresh(&[
        &[("app:main", plain)],
        &[("app:main", generic)],
        &[("app:main", plain)],
    ]);
    assert!(found[0].is_empty(), "{:?}", found[0]);
    assert_eq!(
        found[1],
        ["`Maybe` takes 1 type argument, but 0 were given"]
    );
    assert!(found[2].is_empty(), "{:?}", found[2]);
}

/// A case of an imported generic enum with an error still needs the
/// enum's type arguments.
#[test]
fn a_case_of_a_broken_generic_enum_needs_its_arguments() {
    let lib = ("app:lib", "enum E<T> { A, Bad: Missing }");
    let main = (
        "app:main",
        "import \"app:lib\";\nfn f() {\n    let e = lib::E::A;\n}\nfn main() {}",
    );
    let found = messages_kept_as_fresh(&[&[lib, main]]);
    assert_eq!(
        found[0],
        [
            "unknown type `Missing`",
            "`E` takes 1 type argument, but 0 were given"
        ]
    );
}

/// A generic interface named as a bound needs type arguments, which a
/// bound cannot give.
#[test]
fn a_generic_interface_bound_needs_its_arguments() {
    let text = "iface I<T> { fn m(&self) -> i32, }\nstruct S {}\nfn f()\nwhere\n    S: I\n{}\nfn main() {}";
    let found = messages_kept_as_fresh(&[&[("app:main", text)]]);
    assert_eq!(found[0], ["`I` takes 1 type argument, but 0 were given"]);
}

/// A copy a concrete conversion makes is labeled there, whatever order a
/// generic function's conversion of the same type comes in.
#[test]
fn a_conversion_copy_is_labeled_at_its_concrete_use() {
    let text = |first: &str, second: &str| {
        format!(
            "struct B<T> {{ x: T }}\niface I {{ fn m(&self) -> i32, }}\nfn B<T>::m(&self) -> i32 {{\n    return self.x;\n}}\n{first}{second}fn main() {{}}"
        )
    };
    let concrete = "fn c(x: &B<bool>) {\n    let i: &I = x;\n}\n";
    let generic = "fn g<U>(y: &B<bool>) {\n    let i: &I = y;\n}\n";
    let (before, after) = (text(concrete, generic), text(generic, concrete));
    let deferred = text(generic, "");
    let errors = messages_kept_as_fresh(&[
        &[("app:main", &before)],
        &[("app:main", &after)],
        &[("app:main", &deferred)],
        &[("app:main", &before)],
    ]);
    assert!(errors[2].is_empty(), "{errors:?}");
    let program = load(&[("app:main", &after)]);
    let (fresh, _) = checked_modules(&program, Results::reusable());
    let [error] = described(&program, &fresh).try_into().expect("one error");
    assert!(error.contains("| `x` at"), "{error}");
}

#[test]
fn adding_and_removing_a_method_hides_and_restores_the_interface_method() {
    let main = (
        "app:main",
        "import \"app:views\";
        fn Get(v: views::View) -> i32 { return v.Read(); }
        fn main() {}",
    );
    let views = "iface Source { fn Read(&self) -> i32, } type View &Source;";
    let added = format!("{views}\nfn View::Read(self, n: i32) -> i32 {{ return n; }}");
    let inherited = [main, ("app:views", views)];
    let shadowed = [main, ("app:views", added.as_str())];
    let edits = messages_kept_as_fresh(&[&inherited, &shadowed, &inherited]);
    assert!(edits[0].is_empty(), "{edits:?}");
    assert_eq!(edits[1], ["`v.Read` takes 1 argument, but 0 were given"]);
    assert!(edits[2].is_empty(), "{edits:?}");
}

#[test]
fn changing_only_self_changes_the_suggested_method() {
    let mut results = Results::reusable();
    let missing = "unknown name `Tae` in interface `I`";
    let hint = format!("{missing}\nhelp: did you mean `Tape`?");
    // Two callable spellings at equal distance leave no unique fix.
    for (receiver, expected) in [("self", hint.as_str()), ("&self", missing), ("self", &hint)] {
        let methods = format!("iface I {{ fn Take({receiver}), fn Tape(&self), }}");
        let program = load(&[
            ("app:api", &methods),
            (
                "app:main",
                "import \"app:api\"; fn f(i: &api::I) { i.Tae(); } fn main() {}",
            ),
        ]);
        (results, _) = checked_modules(&program, results);
        assert_eq!(full_messages(&program, &results), [expected]);
    }
}

#[test]
fn editing_an_interface_rechecks_its_by_value_receiver() {
    let mut results = Results::reusable();
    for (method, errors) in [
        ("fn Read(&self) -> i32", &[][..]),
        ("fn Read(&self) -> Missing", &["unknown type `Missing`"]),
        ("fn Read(&self) -> i32", &[]),
        ("fn Take(self, other: I)", &["`I` holds itself"]),
        ("fn Take(self)", &[]),
    ] {
        let text = format!("iface I {{ {method} }} fn I::Own(self) {{}} fn main() {{}}");
        let program = load(&[("app:main", &text)]);
        let mut lowered = None;
        results = run(
            &program,
            x86_64(),
            results,
            false,
            Some(Output::Mir(&mut |checked| {
                let (name, file) =
                    model::program::declared_name(&program.modules, checked.function.definition);
                if name.text(file) == "Own" {
                    lowered = Some(checked.mir.is_some());
                }
            })),
        );
        assert_eq!(lowered, Some(errors.is_empty()), "{text}");
        assert_eq!(messages(&program, &results), errors);
    }
}

#[test]
fn interface_conversion_tracks_self_even_when_the_parameter_type_is_unchanged() {
    let main = (
        "app:main",
        "import \"app:api\";
         iface Read { fn Get(&self) -> i32 }
         fn use_it(p: &api::Point) { let r: &Read = p; }
         fn main() {}",
    );
    let method = "struct Point {} fn Point::Get(&self) -> i32 { return 1; }";
    let associated = method.replace("&self", "other: &Point");
    let good = [main, ("app:api", method)];
    let bad = [main, ("app:api", associated.as_str())];
    let edits = messages_kept_as_fresh(&[&good, &bad, &good]);
    assert!(edits[0].is_empty(), "{edits:?}");
    assert_eq!(
        edits[1],
        ["`Point` does not implement `Read`: `Get` takes no `self`"]
    );
    assert!(edits[2].is_empty(), "{edits:?}");
}

#[test]
fn a_matched_method_tracks_imports_and_concrete_parameter_types() {
    let first = ("app:first", "type Answer = i32;");
    let second = ("app:second", "type Answer = bool;");
    let text = "import \"app:first\" as pick;
        import \"app:second\" as spare;
        struct Box<T> { n: i32, value: T }
        struct Arg<T> { x: T }
        iface I { fn get(&self, a: Arg<i32>, b: i32) -> &i32, }
        fn Box<T>::get(&self, a: Arg<T>, b: pick::Answer) -> &i32 { return &self.n; }
        fn use_it(x: &Box<i32>) { let i: &I = x; }
        fn main() {}";
    let borrowed = text.replace("x: T", "x: &T");
    let rebound = text
        .replace("as pick", "as other")
        .replace("as spare", "as pick");
    let original = [first, second, ("app:main", text)];
    let edits = messages_kept_as_fresh(&[
        &original,
        &[first, second, ("app:main", &borrowed)],
        &original,
        &[first, second, ("app:main", &rebound)],
        &original,
    ]);
    assert_eq!(
        edits.iter().map(Vec::len).collect::<Vec<_>>(),
        [0, 0, 0, 1, 0]
    );
}

/// A `where` false for a method copy is reported once, at the conversion
/// that makes the copy, whatever order a generic function's conversion
/// comes in.
#[test]
fn a_false_where_of_a_conversion_is_reported_once() {
    let program = |first: &str, second: &str| {
        format!(
            "fn No<T>(T: type) -> bool {{\n    return false;\n}}\nstruct B<T> {{ x: T }}\niface I {{ fn m(&self) -> i32, }}\nfn B<T>::m(&self) -> i32\nwhere\n    T: No\n{{\n    return 1;\n}}\n{first}{second}fn main() {{}}"
        )
    };
    let concrete = "fn c(x: &B<bool>) {\n    let i: &I = x;\n}\n";
    let generic = "fn g<U>(y: &B<bool>) {\n    let i: &I = y;\n}\n";
    for text in [program(concrete, generic), program(generic, concrete)] {
        let found = messages_kept_as_fresh(&[&[("app:main", &text)], &[("app:main", &text)]]);
        assert_eq!(found[0], ["`T: No` is false for `B::m<bool>`"]);
    }
}

/// Which parameters a generic function's result borrows from reaches a
/// signature-only use in a generic function, whichever caller comes
/// first: its own signature does not show an `in` naming a parameter of
/// open type, or leaving one out, so readers read what is written.
#[test]
fn an_in_edit_of_a_generic_function_reaches_its_generic_callers() {
    let method = |result: &str, first: &str, second: &str| {
        format!(
            "struct B<T> {{ n: i32, v: T }}\niface I {{ fn m(&self, x: &i32) -> &i32, }}\nfn B<T>::m(&self, x: T) -> {result} {{\n    return &self.n;\n}}\n{first}{second}fn main() {{}}"
        )
    };
    let concrete = "fn c(b: &B<&i32>, x: &i32) {\n    let p = b.m(x);\n}\n";
    let generic = "fn g<U>(b: &B<&i32>) {\n    let i: &I = b;\n}\n";
    let function = |result: &str, first: &str, second: &str| {
        format!(
            "fn F<T>(a: &i32, x: T) -> {result} {{\n    return a;\n}}\n{first}{second}fn main() {{}}"
        )
    };
    let call = "fn c(a: &i32) {\n    let p = F::<&i32>(a, a);\n}\n";
    let deferred = "fn G<U>(a: &i32) {\n    let p = F::<i32>(a, 1);\n}\n";
    reaches(method, "&i32 in self", concrete, generic);
    reaches(function, "&i32 in (a, x)", call, deferred);
}

/// Editing the result `&i32` of `program` to `edited` and back is seen in
/// both orders of its two callers.
fn reaches(program: impl Fn(&str, &str, &str) -> String, edited: &str, one: &str, other: &str) {
    for (first, second) in [(one, other), (other, one)] {
        let (plain, changed) = (
            program("&i32", first, second),
            program(edited, first, second),
        );
        let found = messages_kept_as_fresh(&[
            &[("app:main", &plain)],
            &[("app:main", &changed)],
            &[("app:main", &plain)],
        ]);
        assert!(found[0].is_empty(), "{:?}", found[0]);
        assert_eq!(found[1].len(), 1, "{:?}", found[1]);
        assert!(found[2].is_empty(), "{:?}", found[2]);
    }
}

/// Where a generic function's signature error sits reaches its generic
/// callers' labels, an edit before its name too.
#[test]
fn a_moved_generic_signature_error_moves_its_callers_labels() {
    let text = |space: &str| {
        format!(
            "fn{space}F<T>(a: &i32, x: T) -> &i32 in (a, x) {{\n    return a;\n}}\nfn G<U>(a: &i32) {{\n    let p = F::<i32>(a, 1);\n}}\nfn main() {{}}"
        )
    };
    let (one, two) = (text(" "), text("  "));
    let found = messages_kept_as_fresh(&[&[("app:main", &one)], &[("app:main", &two)]]);
    assert_eq!(found[1].len(), 1, "{:?}", found[1]);
}

/// A signature with an invalid part, worked out for a call in a generic
/// function, is not kept for the next one: that one reads what failed
/// itself, so removing the first leaves its error, whatever the order.
#[test]
fn a_failed_signature_is_worked_out_by_each_generic_caller() {
    let call = "    F::<bool>(true);\n";
    let concrete = "fn c() {\n    F::<bool>(true);\n}\n";
    for parameter in [
        "range[T]",
        "Bad<T>",
        "&Bad<T>",
        "?Bad<T>",
        "[2]Bad<T>",
        "(Bad<T>, i32)",
    ] {
        let text = |before: &str, a: &str, after: &str| {
            format!(
                "struct Bad<T> {{ r: range[T] }}\nfn F<T>(x: {parameter}) {{}}\n{before}fn A<U>() {{\n{a}}}\nfn B<U>() {{\n{call}}}\n{after}fn main() {{}}"
            )
        };
        for (before, after) in [(concrete, ""), ("", concrete), ("", "")] {
            let (both, one) = (text(before, call, after), text(before, "", after));
            messages_kept_as_fresh(&[&[("app:main", &both)], &[("app:main", &one)]]);
        }
    }
}

/// The first use and the next both know the second parameter's type.
#[test]
fn a_failed_copy_is_labeled_at_the_same_use_in_any_order() {
    let signature = "struct Bad<T> { r: range[T] }\nfn F<T>(x: Bad<T>, y: i32) {}";
    let a = "fn A<U>() { F::<bool>(true, true); }";
    let b = "fn B<U>() { F::<bool>(true, 1); }";
    let text = |calls: &str| format!("{signature}\n{calls}\nfn main() {{}}");
    let ab = text(&format!("{a}\n{b}"));
    let ba = text(&format!("{b}\n{a}"));
    let found = messages_kept_as_fresh(&[
        &[("app:main", &text(b))],
        &[("app:main", &ab)],
        &[("app:main", &ba)],
        &[("app:main", &text(a))],
    ]);
    assert_eq!(found.iter().map(Vec::len).collect::<Vec<_>>(), [1, 2, 2, 2]);
}

#[test]
fn a_failed_signature_cannot_run_even_when_the_result_type_matches() {
    let lib = "struct Bad<T> { r: range[T] }
        fn F<T>(x: Bad<T>, y: i32) -> bool { return false; }";
    let main = "import \"app:lib\";
        fn Bounds(x: bool) -> range[i32] { return 0..1; }
        fn Direct() { let x: bool = lib::F::<bool>(true, 1); }
        fn Skipped() { const X = false && lib::F::<bool>(true, 1); }
        fn Nested() { const X = [Bounds(lib::F::<bool>(true, 1))...]; }
        fn main() { lib::F::<i32>(lib::Bad::<i32>::{ r = 0..1 }, 1); }";
    let program = load(&[("app:lib", lib), ("app:main", main)]);
    let mut bodies = Vec::new();
    let results = run(
        &program,
        x86_64(),
        Results::reusable(),
        false,
        Some(Output::WithThir(&mut |checked| {
            let (name, file) =
                model::program::declared_name(&program.modules, checked.function.definition);
            assert_eq!(checked.thir.unwrap().has_errors, checked.mir.is_none());
            bodies.push((name.text(file), checked.mir.is_some()));
        })),
    );
    bodies.sort();
    assert_eq!(
        bodies,
        [
            ("Bounds", true),
            ("Direct", false),
            ("F", true),
            ("Nested", false),
            ("Skipped", false),
            ("main", true),
        ]
    );
    assert_eq!(
        messages(&program, &results),
        ["a range's values must be integers, found `bool`"]
    );
}

#[test]
fn a_failed_const_argument_keeps_independent_types_across_imports_and_edits() {
    let function = "fn F(const x: *Bad, y: i32) -> bool { return false; }";
    let named = format!("struct Bad {{ x: Missing }}\n{function}");
    let alias = format!("type Bad = Missing;\n{function}");
    let imported = "import \"app:lib\";\nfn main() { let n: i32 = lib::F(1, true); }";
    let local = format!("{named}\nfn main() {{ let n: i32 = F(1, true); }}");
    let found = messages_kept_as_fresh(&[
        &[("app:lib", &named), ("app:main", imported)],
        &[("app:lib", &alias), ("app:main", imported)],
        &[("app:lib", &named), ("app:main", imported)],
        &[("app:main", &local)],
    ]);
    assert_eq!(found[0], found[2]);
    assert_eq!(found[0], found[3]);
    assert_eq!(found[0].len(), 4, "{found:?}");
    assert_eq!(found[1].len(), 3, "{found:?}");
}

#[test]
fn failed_calls_check_the_supplied_arguments_in_their_written_roles() {
    let text = "fn Bound<T>(T: type) where T: Missing {}
        unsafe fn Take(const x: i32, y: i32) -> bool { return false; }
        fn main() { Bound(i32); let n: i32 = Take(absent); }";
    assert_eq!(
        diagnostics(&[("app:main", text)]),
        expected(&[
            ("T0002", "unknown name `Missing`", "Missing"),
            (
                "T0045",
                "calling `Take` is allowed only in `unsafe` code",
                "Take"
            ),
            (
                "T0001",
                "mismatched types: expected `i32`, found `bool`",
                "Take(absent)"
            ),
            (
                "T0006",
                "`Take` takes 2 arguments, but 1 was given",
                "Take(absent)"
            ),
            ("T0002", "unknown name `absent`", "absent"),
        ])
    );
}

#[test]
fn a_skipped_call_with_a_failed_operand_gives_no_constant() {
    let text = "const Bad = Missing;
        fn Id(b: bool) -> bool { return b; }
        const X = false && Id(Bad);
        fn Watch(b: bool) -> i32 { if b { return 1; } panic \"accepted X\"; }
        const Probe = Watch(X);
        fn main() {}";
    assert_eq!(messages_of(text), ["unknown name `Missing`"]);
}

/// A case named through an alias of a generic enum's copy has its type
/// arguments.
#[test]
fn a_case_through_an_alias_has_its_arguments() {
    let text = "enum Maybe<T> { Some: T, None }\ntype MI = Maybe<i32>;\nfn f() {\n    let n = MI::None;\n}\nfn main() {}";
    let found = messages_kept_as_fresh(&[&[("app:main", text)]]);
    assert!(found[0].is_empty(), "{:?}", found[0]);
}

/// A signature worked out for a generic caller, kept for the next call,
/// reads on that call what it read on the first.
#[test]
fn a_cached_signature_reads_its_types() {
    let program = |x: &str| {
        format!(
            "type X = {x};\nenum E<T> {{ One: T, Other: X }}\nfn Make<T>(v: T) -> E<T> {{\n    return E::<T>::One::(v);\n}}\nfn A<U>() {{\n    let mut e = Make::<i32>(1);\n    let p = @e;\n}}\nfn B<U>() {{\n    let mut e = Make::<i32>(2);\n    let p = @e;\n}}\nfn main() {{}}"
        )
    };
    let (plain, loan) = (program("i64"), program("&i32"));
    let found = messages_kept_as_fresh(&[
        &[("app:main", &plain)],
        &[("app:main", &loan)],
        &[("app:main", &plain)],
    ]);
    assert!(found[0].is_empty(), "{:?}", found[0]);
    assert_eq!(found[1].len(), 2, "{:?}", found[1]);
    assert!(found[2].is_empty(), "{:?}", found[2]);
}

/// A signature kept for a generic caller adds no read a recompile without
/// an edit would find changed: the `where` error stays one, at its call.
#[test]
fn a_cached_signature_keeps_an_unchanged_compile_unchanged() {
    let program = "fn No<T>(T: type) -> bool { return false; }
fn F<T>(x: T) where T: No {}
fn A<U>() { F::<bool>(true); }
fn Z() { F::<bool>(true); }
fn B(const n: i32) { F::<bool>(false); }
fn main() {}";
    let found = messages_kept_as_fresh(&[&[("app:main", program)], &[("app:main", program)]]);
    assert_eq!(found[1], ["`T: No` is false for `F<bool>`"]);
}

/// Each use of a copy with a false `where` reports it with the
/// constraint's current text.
#[test]
fn a_false_constraint_edit_reaches_each_use() {
    let program = |bound: &str| {
        format!(
            "fn NoA<T>(T: type) -> bool {{\n    return false;\n}}\nfn NoB<T>(T: type) -> bool {{\n    return false;\n}}\nfn F<T>(x: T)\nwhere\n    T: {bound}\n{{}}\nfn A() {{\n    F::<bool>(true);\n}}\nfn B() {{\n    F::<bool>(false);\n}}\nfn main() {{}}"
        )
    };
    let (first, edited) = (program("NoA"), program("NoB"));
    let found = messages_kept_as_fresh(&[&[("app:main", &first)], &[("app:main", &edited)]]);
    assert_eq!(found[1], ["`T: NoB` is false for `F<bool>`"; 2]);
}

/// A `match` over an imported enum is checked again when a case is added,
/// as it no longer handles every case, and when cases change order, as
/// each case's number does.
#[test]
fn an_enum_case_edit_checks_its_importers() {
    let main = (
        "app:main",
        "import \"app:utils\";
fn Number(shape: utils::Shape) -> i32 {
    match shape {
        utils::Shape::Empty => {
            return 0;
        }
        utils::Shape::Circle::(radius) => {
            return radius;
        }
    }
}",
    );
    let start = ("app:utils", "enum Shape { Empty, Circle: i32 }");
    let added = (
        "app:utils",
        "enum Shape { Empty, Circle: i32, Square: i32 }",
    );
    let reordered = ("app:utils", "enum Shape { Circle: i32, Empty }");
    let (first, _) = recompile(&[start, main], Results::reusable());
    let (second, checked) = recompile(&[added, main], first);
    assert_eq!(checked, ["app:main"], "a case added");
    let fresh = recompile(&[added, main], Results::reusable()).0;
    let program = load(&[added, main]);
    assert_eq!(messages(&program, &second), messages(&program, &fresh));
    assert_eq!(
        messages(&program, &second),
        ["`match` does not handle `Shape::Square`"]
    );
    let (third, checked) = recompile(&[reordered, main], second);
    assert_eq!(checked, ["app:main"], "cases reordered");
    assert!(messages(&load(&[reordered, main]), &third).is_empty());
}

/// `main` names `utils` nowhere, but holds its struct through `other`'s, so
/// a field's edit reaches it; an edit of a body does not.
#[test]
fn a_struct_field_edit_reaches_importers_through_a_struct() {
    let utils =
        |field: &str, body: &str| format!("struct Item {{ {field} }}\nfn Used() {{ {body} }}");
    let (start, retyped, rebuilt) = (
        utils("x: i32", ""),
        utils("x: i64", ""),
        utils("x: i64", "let a = 1;"),
    );
    let other = (
        "app:other",
        "import \"app:utils\";
        struct Holder { item: utils::Item }
        fn Other() {}",
    );
    let main = (
        "app:main",
        "import \"app:other\";
        fn main(held: other::Holder) {}",
    );
    let (first, _) = recompile(&[("app:utils", &start), other, main], Results::reusable());
    let (second, checked) = recompile(&[("app:utils", &retyped), other, main], first);
    assert_eq!(checked, ["app:main"]);
    let (_, checked) = recompile(&[("app:utils", &rebuilt), other, main], second);
    assert_eq!(checked, ["app:utils"]);
}

/// Marking a function `unsafe` makes each call of it outside `unsafe` code
/// an error, in a module that imports it too, after an edit as well.
#[test]
fn marking_a_function_unsafe_reaches_its_callers() {
    let utils = |mark: &str| format!("{mark}fn Run() {{}}");
    let (safe, marked) = (utils(""), utils("unsafe "));
    let main = (
        "app:main",
        "import \"app:utils\";\nfn main() { utils::Run(); unsafe utils::Run(); }",
    );
    let (first, _) = recompile(&[("app:utils", &safe), main], Results::reusable());
    let program = load(&[("app:utils", &safe), main]);
    assert_eq!(messages(&program, &first), [] as [&str; 0]);
    let (second, checked) = recompile(&[("app:utils", &marked), main], first);
    assert_eq!(checked, ["app:utils", "app:main"]);
    let program = load(&[("app:utils", &marked), main]);
    assert_eq!(
        messages(&program, &second),
        ["calling `utils::Run` is allowed only in `unsafe` code"]
    );
}

/// `main` reads a field of a struct it never names, which points to itself,
/// through the pointer `other`'s function gives, so a field's edit reaches
/// it: a new type, and a new name, which is an error in `main`.
#[test]
fn a_struct_field_edit_reaches_importers_through_a_pointer() {
    let utils = |field: &str| format!("struct Item {{ next: *Item, {field} }}\nfn Used() {{}}");
    let (start, retyped, renamed) = (utils("x: i32"), utils("x: i64"), utils("y: i64"));
    let other = (
        "app:other",
        "import \"app:utils\";
        fn First() -> *utils::Item { return none; }",
    );
    let main = (
        "app:main",
        "import \"app:other\";
        fn main() { unsafe println(other::First().*.x); }",
    );
    let (first, _) = recompile(
        &[PRINTING, ("app:utils", &start), other, main],
        Results::reusable(),
    );
    let program = load(&[PRINTING, ("app:utils", &start), other, main]);
    assert_eq!(messages(&program, &first), [] as [&str; 0]);
    let (second, checked) = recompile(&[PRINTING, ("app:utils", &retyped), other, main], first);
    assert_eq!(checked, ["app:other", "app:main"]);
    let (third, checked) = recompile(&[PRINTING, ("app:utils", &renamed), other, main], second);
    assert_eq!(checked, ["app:other", "app:main"]);
    let program = load(&[PRINTING, ("app:utils", &renamed), other, main]);
    assert_eq!(messages(&program, &third), ["`Item` has no field `x`"]);
}

/// `main` reads the struct `maker::Make()` gives, which `point` declares and
/// `main` never names, and its field and method. An edit of `point` that
/// changes none of what a module read reuses that module; one that does
/// checks it again, finding what a fresh compile finds.
#[test]
fn an_importer_is_checked_again_only_for_what_it_read() {
    let point = |fields: &str, made: &str, get: &str, extra: &str| {
        format!(
            "struct Point {{ {fields} }}
            fn New() -> Point {{ return Point::{{ {made} }}; }}
            {get}
            {extra}"
        )
    };
    let get = "fn Point::Get(&self) -> i32 { return self.y; }";
    let start = point("x: i32, y: i32", "x = 1, y = 2", get, "");
    let added = point("x: i32, y: i32", "x = 1, y = 2", get, "fn Unused() {}");
    let retyped = point("x: i64, y: i32", "x = 1, y = 2", get, "");
    let deleted = point("y: i32", "y = 2", get, "");
    let static_get = "fn Point::Get(p: &Point) -> i32 { return p.y; }";
    let made_static = point("x: i32, y: i32", "x = 1, y = 2", static_get, "");
    let maker = (
        "app:maker",
        "import \"app:point\";\nfn Make() -> point::Point { return point::New(); }",
    );
    let main = (
        "app:main",
        "import \"app:maker\";\nfn main() { let p = maker::Make(); let x = p.x; let got = p.Get(); }",
    );
    let edits = [
        (&added, vec!["app:point"]),
        (&retyped, vec!["app:point", "app:maker", "app:main"]),
        (&deleted, vec!["app:point", "app:maker", "app:main"]),
        (&made_static, vec!["app:point", "app:main"]),
    ];
    for (edited, expected) in edits {
        let (first, _) = recompile(&[("app:point", &start), maker, main], Results::reusable());
        let program = [("app:point", edited.as_str()), maker, main];
        let (second, checked) = recompile(&program, first);
        assert_eq!(checked, expected, "{edited}");
        let (fresh, _) = recompile(&program, Results::reusable());
        assert_eq!(
            messages(&load(&program), &second),
            messages(&load(&program), &fresh),
            "{edited}"
        );
    }
}

/// A module keeps another module's declarations by their slots (a `DefId`
/// in its type table, an editor's facts). A program loaded afresh gives
/// slots in source order, so a module is checked again when a declaration
/// it read moves, though nothing else of it changed; a body edit or a
/// declaration added after it keeps the slots. A load after the program
/// before keeps them anyway (`a_declaration_moved_down_keeps_its_readers`).
#[test]
fn a_module_is_checked_again_when_a_declaration_it_read_moves() {
    let main = (
        "app:main",
        "import \"app:utils\";\nfn main(point: utils::Point) {}",
    );
    let start = ("app:utils", "struct Point { x: i32 }\nfn Other() {}");
    let body = (
        "app:utils",
        "struct Point { x: i32 }\nfn Other() { let a = 1; }",
    );
    let before = (
        "app:utils",
        "fn Added() {}\nstruct Point { x: i32 }\nfn Other() {}",
    );
    let after = (
        "app:utils",
        "struct Point { x: i32 }\nfn Other() {}\nfn Added() {}",
    );
    for (edited, expected) in [
        (before, vec!["app:utils", "app:main"]),
        (body, vec!["app:utils"]),
        (after, vec!["app:utils"]),
    ] {
        let (first, _) = recompile(&[start, main], Results::reusable());
        let (_, checked) = recompile(&[edited, main], first);
        assert_eq!(checked, expected, "{edited:?}");
    }
}

/// A name another module looks up and misses, and the list of names its
/// "did you mean" reads, are what it read too: a name added checks it again.
#[test]
fn a_name_added_checks_the_modules_that_missed_it() {
    let main = (
        "app:main",
        "import \"app:utils\";\nfn main() { utils::Later(); utils::Zzzzzzzz(); }",
    );
    let start = ("app:utils", "fn Other() {}");
    let added = (
        "app:utils",
        "fn Other() {}\nfn Later() {}\nfn Zzzzzzzy() {}",
    );
    let (first, _) = recompile(&[start, main], Results::reusable());
    let (second, checked) = recompile(&[added, main], first);
    assert_eq!(checked, ["app:utils", "app:main"]);
    let (fresh, _) = recompile(&[added, main], Results::reusable());
    let program = load(&[added, main]);
    assert_eq!(
        full_messages(&program, &second),
        full_messages(&program, &fresh)
    );
}

#[test]
fn errors_come_and_go_with_edits() {
    let (first, _) = recompile(&[UTILS, OTHER, MAIN], Results::reusable());
    let broken = (
        "app:utils",
        "fn Add(a: i32, b: i32) -> i32 { let c: bool = a; return a + b; }",
    );
    // `utils` is checked and `Add` has an error, so it has no loan summary
    // and `main`, which calls it, is checked again and keeps its own error.
    let (second, checked) = recompile(&[broken, OTHER, MAIN], first);
    assert_eq!(checked, ["app:utils", "app:main"]);
    let mismatch = |found: &str| format!("mismatched types: expected `bool`, found `{found}`");
    assert_eq!(
        messages(&load(&[broken, OTHER, MAIN]), &second),
        [mismatch("i32"), mismatch("i32")]
    );
    let (third, checked) = recompile(&[UTILS, OTHER, MAIN], second);
    assert_eq!(checked, ["app:utils", "app:main"]);
    assert_eq!(
        messages(&load(&[UTILS, OTHER, MAIN]), &third),
        [mismatch("i32")]
    );
}

/// A constant's value from a call depends on the called body, which no
/// interface holds: an edit of it checks the constant's module again.
#[test]
fn a_body_edit_checks_the_modules_whose_constants_ran_it() {
    let main = (
        "app:main",
        "import \"app:utils\";
            const DIVISOR = utils::Divisor();
            fn main() { let half = 1 / DIVISOR; }",
    );
    let zero = ("app:utils", "fn Divisor() -> i32 { return 0; }");
    let (first, _) = recompile(&[zero, main], Results::reusable());
    assert_eq!(messages(&load(&[zero, main]), &first), ["division by zero"]);
    let two = ("app:utils", "fn Divisor() -> i32 { return 2; }");
    let (second, checked) = recompile(&[two, main], first);
    assert_eq!(checked, ["app:utils", "app:main"]);
    assert!(
        messages(&load(&[two, main]), &second).is_empty(),
        "{:?}",
        messages(&load(&[two, main]), &second)
    );
}

#[test]
fn an_inferred_length_depends_on_the_body_that_supplies_it() {
    let main = (
        "app:main",
        "import \"app:lib\";
        fn sizes<U>(n: i32) {
            let inferred = [n, (0..lib::Pick(3, n))...];
            let fixed: [3]i32 = [(0..lib::Pick(3, n))...];
        }
        fn main() {}",
    );
    let first = [
        ("app:lib", "fn Pick<T>(x: T, y: T) -> T { return x; }"),
        main,
    ];
    let last = [
        ("app:lib", "fn Pick<T>(x: T, y: T) -> T { return y; }"),
        main,
    ];
    let edits = messages_kept_as_fresh(&[&first, &last, &first]);
    assert!(edits[0].is_empty(), "{edits:?}");
    assert_eq!(
        edits[1],
        ["the value of a constant must be known at compile time"]
    );
    assert_eq!(edits[2], edits[0]);
}

#[test]
fn a_callee_edit_can_make_a_constant_need_a_runtime_argument() {
    let main = (
        "app:main",
        "import \"app:lib\";
        fn Forward(x: i32) -> i32 { return lib::Pick(x); }
        fn Run(x: i32) -> i32 { const K = Forward(x); return K; }
        fn main() { Run(4); }",
    );
    let ignores = ("app:lib", "fn Pick(x: i32) -> i32 { return 7; }");
    let reads = ("app:lib", "fn Pick(x: i32) -> i32 { return x; }");
    let errors = messages_kept_as_fresh(&[&[ignores, main], &[reads, main], &[ignores, main]]);
    assert!(errors[0].is_empty(), "{errors:?}");
    assert_eq!(
        errors[1],
        ["the value of a constant must be known at compile time"]
    );
    assert!(errors[2].is_empty(), "{errors:?}");
}

#[test]
fn an_edited_index_changes_which_element_a_constant_reads() {
    let main = (
        "app:main",
        "import \"app:lib\";
        fn Skip(x: i32) -> i32 { return 7; }
        fn Run() -> i32 {
            let mut a = [1, 2];
            let r = &mut a[0];
            const K = Skip(a[lib::Index()]);
            return r.* + K;
        }
        fn main() { Run(); }",
    );
    let other = ("app:lib", "fn Index() -> usize { return 1; }");
    let same = ("app:lib", "fn Index() -> usize { return 0; }");
    let errors = messages_kept_as_fresh(&[&[other, main], &[same, main], &[other, main]]);
    assert!(errors[0].is_empty(), "{errors:?}");
    assert_eq!(
        errors[1],
        ["`a` is read while a `&mut` reference to it is still in use"]
    );
    assert!(errors[2].is_empty(), "{errors:?}");
}

#[test]
fn a_constant_checks_only_the_path_selected_by_an_edited_callee() {
    let main = (
        "app:main",
        "import \"app:lib\";
        fn main() {
            const K = {
                let x: i32;
                if lib::Set() { x = 1; }
                x = 2;
                x
            };
        }",
    );
    let off = ("app:lib", "fn Set() -> bool { return false; }");
    let on = ("app:lib", "fn Set() -> bool { return true; }");
    let errors = messages_kept_as_fresh(&[&[off, main], &[on, main], &[off, main]]);
    assert!(errors[0].is_empty(), "{errors:?}");
    assert_eq!(errors[1], ["cannot assign twice to immutable `x`"]);
    assert!(errors[2].is_empty(), "{errors:?}");
}

#[test]
fn a_constant_checks_uses_in_execution_order() {
    for (body, expected) in [
        ("Take(item); Take(item); Stop()", &["T0034"][..]),
        ("Stop(); Take(item); Take(item); 7", &["T0044"]),
        ("let a: i32; let b: i32; a + b; Stop()", &["T0039", "T0039"]),
        ("let a: i32; let b: i32; a + b", &["T0039", "T0039"]),
        ("let a: i32; Stop(); a", &["T0044"]),
        ("let k = 1; Both(&mut x, k, &x)", &["T0037"]),
        ("Stop(); Both(&mut x, 1, &x)", &["T0044"]),
        ("Both(&mut x, 1, &y)", &["T0004"]),
        ("let mut n = 0; Both(&mut n, y + 1, &n)", &["T0004"]),
        ("let mut n = 0; Both(&mut n, 1, &n)", &["T0037"]),
        (
            "let v = Item::{ n = 1 }; let r = &v; if Off() { Take(v); }
             if v.n == 1 && r.n == 1 { Take(v); } 7",
            &[],
        ),
        (
            "let v = Item::{ n = 1 }; let r = &v; if Off() { Take(v); }
             if v.n == 1 && r.n == 1 { Take(v); } r.n",
            &["T0037"],
        ),
    ] {
        let text = format!(
            "struct Item {{ n: i32 }}
            fn Take(item: Item) -> i32 {{ return 1; }}
            fn Off() -> bool {{ return false; }}
            fn Stop() -> i32 {{ panic \"stopped\"; }}
            fn Both(a: &mut i32, k: i32, b: &i32) -> i32 {{ return k; }}
            fn main() {{
                let item = Item::{{ n = 1 }};
                let mut x = 0;
                let y = 1;
                const K = {{ {body} }};
            }}"
        );
        let errors = diagnostics(&[("app:main", &text)]);
        let codes: Vec<_> = errors.iter().map(|error| error.0).collect();
        assert_eq!(codes, expected, "{body}: {errors:?}");
    }
}

/// The same through a function of another module that the call reaches.
#[test]
fn a_body_edit_checks_constants_that_reach_it_through_others() {
    let utils = (
        "app:utils",
        "import \"app:other\";\nfn Divisor() -> i32 { return other::Value(); }",
    );
    let main = (
        "app:main",
        "import \"app:utils\";
            const DIVISOR = utils::Divisor();
            fn main() { let half = 1 / DIVISOR; }",
    );
    let zero = ("app:other", "fn Value() -> i32 { return 0; }");
    let (first, _) = recompile(&[zero, utils, main], Results::reusable());
    assert_eq!(
        messages(&load(&[zero, utils, main]), &first),
        ["division by zero"]
    );
    let two = ("app:other", "fn Value() -> i32 { return 2; }");
    let (second, checked) = recompile(&[two, utils, main], first);
    assert_eq!(checked, ["app:other", "app:main"]);
    assert!(
        messages(&load(&[two, utils, main]), &second).is_empty(),
        "{:?}",
        messages(&load(&[two, utils, main]), &second)
    );
}

#[test]
fn an_edited_callee_changes_the_runtime_value_of_an_aggregate_constant() {
    let main = (
        "app:main",
        "import \"app:utils\";
         const Values = utils::Values();
         fn main() -> i32 { return Values[1]; }",
    );
    let before = ("app:utils", "fn Values() -> [2]i32 { return [1, 2]; }");
    let after = ("app:utils", "fn Values() -> [2]i32 { return [1, 7]; }");
    let compile_and_run = |provider, previous| {
        let program = load(&[provider, main]);
        let mut mir = None;
        let results = run(
            &program,
            x86_64(),
            previous,
            false,
            Some(Output::Mir(&mut |checked| {
                if model::program::declared_path(&program.modules, checked.function.definition)
                    == "main"
                {
                    mir = checked.mir;
                }
            })),
        );
        assert!(
            messages(&program, &results).is_empty(),
            "{:?}",
            messages(&program, &results)
        );
        let mir = mir.expect("the changed constant invalidates main's MIR");
        let outcome = eval::interpreter::program::run(&mir, x86_64(), &mut |_| None);
        (
            results,
            outcome.ending.expect("main returns its projected value"),
        )
    };
    let (previous, old) = compile_and_run(before, Results::reusable());
    let (_, incremental) = compile_and_run(after, previous);
    let (_, fresh) = compile_and_run(after, Results::reusable());
    assert_eq!((old, incremental, fresh), (2, 7, 7));
}

#[test]
fn an_edited_const_callee_invalidates_the_table_that_built_the_generic_copy() {
    let generic = (
        "app:generic",
        "import \"app:provider\";
         fn Divide(const N: i32) -> i32 {
             const D = provider::Values(N)[1];
             return 10 / D;
         }",
    );
    let main = (
        "app:main",
        "import \"app:generic\";\nfn main() { generic::Divide(2); }",
    );
    let before = (
        "app:provider",
        "fn Values(n: i32) -> [2]i32 { return [n, 2]; }",
    );
    let after = (
        "app:provider",
        "fn Values(n: i32) -> [2]i32 { return [n, 0]; }",
    );
    let (previous, _) = recompile(&[before, generic, main], Results::reusable());
    assert_eq!(
        messages(&load(&[before, generic, main]), &previous),
        Vec::<String>::new()
    );
    let (incremental, _) = recompile(&[after, generic, main], previous);
    let (fresh, _) = recompile(&[after, generic, main], Results::reusable());
    assert_eq!(
        messages(&load(&[after, generic, main]), &fresh),
        ["division by zero"]
    );
    assert_eq!(
        messages(&load(&[after, generic, main]), &incremental),
        messages(&load(&[after, generic, main]), &fresh)
    );
}

/// A length is any number, so it must not read as the kind of the type after
/// it: one of these lengths is `Type::Range`'s place in the enum, which
/// `[2][length]i32` and `[2]range[i32]` would then share.
#[test]
fn an_array_length_does_not_read_as_a_type() {
    let main = (
        "app:main",
        "import \"app:utils\";\nfn main() { }\nfn Use(a: [2]range[i32]) { utils::Take(a); }",
    );
    let range = ("app:utils", "fn Take(a: [2]range[i32]) { }");
    for length in 0..32 {
        let lengths = format!("fn Take(a: [2][{length}]i32) {{ }}");
        let (first, _) = recompile(&[("app:utils", &lengths), main], Results::reusable());
        let (second, checked) = recompile(&[range, main], first);
        assert_eq!(checked, ["app:utils", "app:main"], "{length}");
        assert!(
            messages(&load(&[range, main]), &second).is_empty(),
            "{:?}",
            messages(&load(&[range, main]), &second)
        );
    }
}

#[test]
fn a_reused_module_reports_its_errors_once() {
    let utils = (
        "app:utils",
        "fn Bad(x: Missing) {}
            fn Good() {}",
    );
    let main = (
        "app:main",
        "import \"app:utils\";\nfn main() { utils::Bad(1); }\nfn clean() {}",
    );
    let (first, _) = recompile(&[utils, main], Results::reusable());
    let found = messages(&load(&[utils, main]), &first);
    assert_eq!(found, ["unknown type `Missing`"]);
    let edited = (
        "app:main",
        "import \"app:utils\";\nfn main() { utils::Bad(2); }\nfn clean() {}",
    );
    let (second, checked) = recompile(&[utils, edited], first);
    assert_eq!(checked, ["app:main"]);
    assert_eq!(messages(&load(&[utils, edited]), &second), found);
}

const STORE_CALLER: (&str, &str) = (
    "app:main",
    "import \"app:utils\";
        fn main() { let z = 0; let mut y = 2; let mut r = &z; utils::Store(&mut r, &y); y = 3; let read = r.*; }",
);

const STORE_CHANGED: &str = "`y` is changed while a reference to it is still in use";

fn assert_store_reaches_both_callers(before: &[(&str, &str)], after: &[(&str, &str)]) {
    let found = messages_kept_as_fresh(&[before, after, before]);
    assert!(found[0].is_empty(), "{:?}", found[0]);
    assert_eq!(found[1], [STORE_CHANGED, STORE_CHANGED]);
    assert!(found[2].is_empty(), "{:?}", found[2]);
}

/// Later callers in the same module need the new summary to decide reuse.
#[test]
fn a_generic_body_edit_reaches_its_callers_loans() {
    let stores = include_str!("../../../../test_programs/loans/negative_generic_store.peep");
    let keeps = stores.replace("slot.* = value;", "");
    assert_store_reaches_both_callers(&[("app:main", &keeps)], &[("app:main", stores)]);

    let equivalent = stores.replace("slot.* = value;", "let v = value; slot.* = v;");
    let (kept, _) = rechecked_functions(&[("app:main", stores)], Results::reusable());
    let (reused, checked) = rechecked_functions(&[("app:main", &equivalent)], kept);
    assert_eq!(checked, ["first", "Store"]);
    assert_eq!(
        messages(&load(&[("app:main", &equivalent)]), &reused),
        [STORE_CHANGED, STORE_CHANGED]
    );

    // The reused error must still depend on Store when the store is removed.
    let (cleared, _) = recompile(&[("app:main", &keeps)], reused);
    assert!(messages(&load(&[("app:main", &keeps)]), &cleared).is_empty());
}

/// A constant needs its callees' final effects. A rejected callee cannot
/// run, even if its loan check had to wait for another body.
#[test]
fn a_generic_body_edit_reaches_constants_before_they_run() {
    let stores = include_str!("../../../../test_programs/loans/negative_const_store.peep");
    let keeps = stores.replace("slot.* = value;", "");
    let edited = keeps.replace("fn Inner<T>() {}", "fn Inner<T>() { let x = 0; }");
    let initial = [("app:main", edited.as_str())];
    let rejected = [("app:main", stores)];
    let runnable = [("app:main", keeps.as_str())];
    let found = messages_kept_as_fresh(&[&initial, &rejected, &runnable, &rejected]);
    assert_eq!(
        found[0],
        ["this expression cannot be evaluated at compile time"]
    );
    assert_eq!(found[1], [STORE_CHANGED, STORE_CHANGED]);
    assert_eq!(found[2..], found[..2]);
}

#[test]
fn pending_store_follows_the_selected_copy_across_edits() {
    let text = include_str!("../../../../test_programs/loans/negative_pending_store.peep");
    let safe = text.replace("X == 0", "X != 0");
    let empty = text.replace("out.* = other;", "");
    let rejected = [("app:main", text)];
    let accepted = [("app:main", safe.as_str())];
    let edited = [("app:main", empty.as_str())];
    let found = messages_kept_as_fresh(&[&accepted, &rejected, &edited, &rejected, &accepted]);
    assert_eq!(found[1], [STORE_CHANGED]);
    assert_eq!(found[3], found[1]);
    for index in [0, 2, 4] {
        assert!(found[index].is_empty(), "{found:?}");
    }
}

#[test]
fn a_pending_constant_never_publishes_a_rejected_value() {
    let text = include_str!("../../../../test_programs/loans/negative_pending_store.peep");
    let broken = include_str!("../../../../test_programs/loans/negative_pending_calculation.peep");
    let module = include_str!("../../../../test_programs/loans/run_pending_module.peep")
        .replace("X != 7", "X == 7");
    let shared =
        format!("{text}fn Other(out: &mut &i32, v: &i32) {{ MaybeStore(true, out, v); }}\n");
    for source in [text, &shared, broken, &module] {
        let program = load(&[("app:main", source)]);
        let mut bodies = Vec::new();
        let results = run(
            &program,
            x86_64(),
            Results::reusable(),
            false,
            Some(Output::WithThir(&mut |checked| {
                let (name, file) =
                    model::program::declared_name(&program.modules, checked.function.definition);
                let name = name.text(file);
                if name == "Active" && source != module {
                    let constants = &checked.thir.unwrap().constants;
                    assert!(constants[constants.ids().next().unwrap()].value.is_none());
                }
                bodies.push((name, checked.mir.is_some()));
            })),
        );
        assert_eq!(messages(&program, &results), [STORE_CHANGED]);
        let mut expected = vec![("Active", false), ("Put", true), ("main", source != module)];
        if source == shared {
            expected.extend([("Other", true), ("MaybeStore", true)]);
        }
        assert_eq!(bodies, expected);
    }
}

#[test]
fn pending_store_preserves_other_flow_errors() {
    let text = include_str!("../../../../test_programs/loans/negative_pending_store.peep");
    let unset = text.replace("return X;", "let k: i32; return k + X;");
    let safe = unset.replace("X == 0", "X != 0");
    let found = messages_kept_as_fresh(&[&[("app:main", &safe)], &[("app:main", &unset)]]);
    let missing = "`k` is used before it is set";
    assert_eq!(found[0], [missing]);
    assert_eq!(found[1], [STORE_CHANGED, missing]);
    let module = include_str!("../../../../test_programs/loans/run_pending_module.peep")
        .replace("X != 7", "X == 7")
        .replacen("return X;", "let k: i32; return k + X;", 1);
    assert_eq!(messages_of(&module), [STORE_CHANGED, missing]);
}

#[test]
fn pending_store_survives_a_failed_calculation_in_either_order() {
    let text = include_str!("../../../../test_programs/loans/negative_pending_calculation.peep");
    let other = text
        .replace("    const D = 1 / X;\n", "")
        .replace("return D;", "const D = 1 / X; return D;");
    let division = "division by zero";
    for source in [text, &other] {
        let safe = source.replace("X == 0", "X != 0");
        let unknown = source.replace("X == 0", "D == 0");
        let independent = source.replace("1 / X", "1 / 0");
        let bad = [("app:main", source)];
        let found = messages_kept_as_fresh(&[
            &bad,
            &[("app:main", &safe)],
            &[("app:main", &independent)],
            &bad,
        ]);
        assert_eq!(found[0], [STORE_CHANGED]);
        assert_eq!(found[1], [division]);
        assert_eq!(found[2], [STORE_CHANGED, division]);
        assert_eq!(found[3], found[0]);
        if source == text {
            assert_eq!(messages_of(&unknown), [division]);
        }
    }
    let nested = text
        .replace("const D", "if X == 0 { const D")
        .replace("return D;", "return D; } return X;");
    assert_eq!(messages_of(&nested), [STORE_CHANGED]);
    let initializer = text
        .replace("const D", "let a = { const D")
        .replace("return D;", "D }; return X;");
    assert_eq!(messages_of(&initializer), [STORE_CHANGED]);
    assert_eq!(
        messages_of(&initializer.replace("let a =", "return")),
        [STORE_CHANGED]
    );
    let pick = include_str!("../../../../test_programs/loans/run_pending_return.peep");
    let broken = pick.replacen("return a;", "const D = 1 / (X - 7); return a;", 1);
    assert_eq!(messages_of(&broken), [division]);
}

#[test]
fn pending_module_constant_follows_the_chosen_call_in_either_order() {
    let text = include_str!("../../../../test_programs/loans/run_pending_module.peep");
    let (constant, rest) = text[text.find("const X").unwrap()..]
        .split_once("fn Active")
        .unwrap();
    let last = format!("fn Active{rest}\n{constant}");
    for source in [text, &last] {
        let bad = source.replace("X != 7", "X == 7");
        let cycle = source.replace("&y, false", "&y, true");
        let changed = bad.replace("out.* = other;", "");
        let accepted = [("app:main", source)];
        let rejected = [("app:main", bad.as_str())];
        let found = messages_kept_as_fresh(&[
            &accepted,
            &rejected,
            &[("app:main", &changed)],
            &rejected,
            &[("app:main", &cycle)],
            &accepted,
        ]);
        assert!(found[0].is_empty(), "{found:?}");
        assert_eq!(found[1], [STORE_CHANGED]);
        assert!(found[2].is_empty(), "{found:?}");
        assert_eq!(found[3], found[1]);
        assert_eq!(found[4].len(), 1);
        assert!(found[4][0].ends_with("depends on itself"), "{found:?}");
        assert_eq!(found[5], found[0]);
    }
}

#[test]
fn pending_module_constant_waits_for_its_readers() {
    let text = include_str!("../../../../test_programs/loans/run_pending_module.peep");
    for (reader, value) in [
        ("const W = V; const V = X;", "W"),
        ("fn Read() -> i32 { return X; }", "Read()"),
    ] {
        let safe = format!("{reader}\n{text}").replace("X != 7", &format!("{value} != 7"));
        let bad = safe.replace("!= 7", "== 7");
        let before = [("app:main", safe.as_str())];
        let found = messages_kept_as_fresh(&[&before, &[("app:main", &bad)], &before]);
        assert!(found[0].is_empty(), "{found:?}");
        assert_eq!(found[1], [STORE_CHANGED]);
        assert_eq!(found[2], found[0]);
    }
    let failed = format!("const D = 1 / (X - 7);\n{text}").replacen("return X;", "return D;", 1);
    assert_eq!(messages_of(&failed), ["division by zero"]);
    assert_eq!(
        messages_of(&failed.replace("!= 7", "== 7")),
        [STORE_CHANGED]
    );
    let bad = text.replace("!= 7", "== 7");
    let broken = format!("const Y = {{ let q: bool = 1; X }};\n{bad}");
    assert_eq!(
        messages_of(&broken),
        [
            "mismatched types: expected `bool`, found `i32`",
            STORE_CHANGED
        ]
    );
    let open = format!("fn Unused<T>(x: T) -> i32 {{ return X; }}\n{bad}");
    assert_eq!(messages_of(&open), [STORE_CHANGED]);
}

#[test]
fn tracking_a_type_for_reuse_does_not_read_its_method_constraints() {
    let text = include_str!("../../../../test_programs/loans/negative_pending_interface.peep");
    let call = text.replace("let ignored = Give();", "Give().f();");
    let named = [("app:main", text)];
    let found = messages_kept_as_fresh(&[&named, &[("app:main", &call)], &named]);
    assert_eq!(found[0], [STORE_CHANGED, "division by zero"]);
    assert_eq!(found[1], [STORE_CHANGED]);
    assert_eq!(found[2], found[0]);
}

#[test]
fn pending_reads_reach_constraints_and_failed_calls() {
    let text = include_str!("../../../../test_programs/loans/run_pending_module.peep");
    for (reader, error) in [
        (
            "fn Gate() where X: Reject {}\nfn Reject(n: i32) -> bool { return n != 7; }",
            "`X: Reject` is false",
        ),
        (
            "const D = 1 / (Read() - 7);\nfn Read() -> i32 { return X; }",
            "this expression cannot be evaluated at compile time",
        ),
        (
            "fn Call() { Gate(3); }
             fn Gate(const n: i32) where n: Above(X) {}
             fn Above(const n: i32, const limit: i32) -> bool { return n > limit; }",
            "`n: Above(X)` is false for `Gate<3>`",
        ),
        (
            "fn D() { let unused = X; const Q = 1 / (Y - 7); }\nconst Y = X;",
            "division by zero",
        ),
    ] {
        let safe = format!("{reader}\n{text}");
        let bad = text.replace("X != 7", "X == 7");
        let first = format!("{reader}\n{bad}");
        let last = format!("{bad}\n{reader}");
        let accepted = [("app:main", safe.as_str())];
        let found = messages_kept_as_fresh(&[
            &accepted,
            &[("app:main", &first)],
            &[("app:main", &last)],
            &accepted,
        ]);
        assert_eq!(found[0], [error]);
        assert_eq!(found[1], [STORE_CHANGED]);
        assert_eq!(found[2], found[1]);
        assert_eq!(found[3], found[0]);
    }
}

#[test]
fn pending_reader_loses_only_errors_from_the_rejected_value() {
    let text = include_str!("../../../../test_programs/loans/negative_pending_reader.peep");
    let (reader, rest) = text.split_once("const X").unwrap();
    let last = format!("const X{rest}\n{reader}");
    let other = text.replace("y = 7;", "y = 8;");
    let found = messages_kept_as_fresh(&[
        &[("app:main", text)],
        &[("app:main", &other)],
        &[("app:main", text)],
        &[("app:main", &last)],
    ]);
    for errors in found {
        assert_eq!(errors, [STORE_CHANGED]);
    }
    let independent = text.replace("X == 7", "true");
    assert_eq!(
        messages_of(&independent),
        [
            "`b` is changed while a reference to it is still in use",
            STORE_CHANGED
        ]
    );
}

#[test]
fn pending_reader_checks_the_surviving_path_after_a_skipped_call() {
    let text = include_str!("../../../../test_programs/loans/negative_pending_reader.peep");
    let skipped = text.replace("&b, true", "&b, false");
    let recursive = skipped
        .replace("let z = 5;", "let z = 7;")
        .replace("Set(&mut r, &y);", "Pass(&mut r, &y, false);");
    for source in [skipped, recursive] {
        let source = format!("{source}\nconst Q = 1 / (Y - 9);");
        assert_eq!(messages_of(&source), [STORE_CHANGED, "division by zero"]);
    }
}

#[test]
fn pending_path_keeps_earlier_conflicts_when_execution_stops() {
    let text = include_str!("../../../../test_programs/loans/negative_pending_path.peep");
    let (constant, rest) = text.split_once("fn Put").unwrap();
    for source in [text, &format!("fn Put{rest}\n{constant}")] {
        assert_eq!(messages_of(source), [STORE_CHANGED]);
        let unset = source.replace("1 / (a - 3)", "let q: i32; a + q");
        assert_eq!(
            messages_of(&unset),
            [STORE_CHANGED, "`q` is used before it is set"]
        );
        let halted = format!("{source}\nfn Fail(n: i32) -> i32 {{ return 1 / n; }}");
        assert_eq!(
            messages_of(&halted.replace("1 / (a - 3)", "Fail(a - 3)")),
            [STORE_CHANGED]
        );
        let before_read =
            halted.replace("let a = r.*;\n    1 / (a - 3)", "let unused = Fail(0); r.*");
        assert_eq!(
            messages_of(&before_read),
            ["this expression cannot be evaluated at compile time"]
        );
    }
}

#[test]
fn pending_store_discards_only_the_dependent_conflict() {
    let text = include_str!("../../../../test_programs/loans/negative_pending_store.peep");
    let used = text.replace(
        "MaybeStore(X == 0, out, other);",
        "out.* = other;
         let l = 1; let mut s = &l; let mut k = 2;
         MaybeStore(X == 0, &mut s, &k); k = 4; let value = s.*;",
    );
    assert_eq!(messages_of(&used), [STORE_CHANGED]);
    let independent = used.replace("X == 0", "true");
    assert_eq!(
        messages_of(&independent),
        [
            STORE_CHANGED,
            "`k` is changed while a reference to it is still in use"
        ]
    );
}

#[test]
fn pending_return_uses_only_the_parameters_that_can_reach_it() {
    let text = include_str!("../../../../test_programs/loans/run_pending_return.peep");
    let second = text.replacen("return a;", "return b;", 1);
    let cycle = text.replace("&y, false", "&y, true");
    let first = [("app:main", text)];
    let found = messages_kept_as_fresh(&[
        &first,
        &[("app:main", &second)],
        &[("app:main", &cycle)],
        &first,
    ]);
    assert!(found[0].is_empty(), "{found:?}");
    assert_eq!(found[1], [STORE_CHANGED]);
    assert_eq!(found[2], ["`First` depends on itself"]);
    assert_eq!(found[3], found[0]);
}

/// Store is still used by Live. Only calling Wrap again should expose its error.
#[test]
fn a_generic_body_edit_does_not_rebuild_an_unused_caller() {
    let unused = include_str!("../../../../test_programs/loans/unused_generic_store.peep");
    let called = unused.replace("fn main() {}", "fn main() { Wrap::<bool>(); }");
    let before = called.replace("slot.* = value;", "");
    let removed = unused.replace("slot.* = value;", "");
    let (first, _) = rechecked_functions(&[("app:main", &before)], Results::reusable());
    let (kept, _) = rechecked_functions(&[("app:main", &removed)], first);
    let files = [("app:main", unused)];
    let (changed, checked) = rechecked_functions(&files, kept);
    assert_eq!(checked, ["Live", "Store"]);
    assert!(messages(&load(&files), &changed).is_empty());

    let files = [("app:main", called.as_str())];
    let (next, _) = rechecked_functions(&files, changed);
    assert_eq!(messages(&load(&files), &next), [STORE_CHANGED]);
}

/// A copy made in the first caller's module also lends to the second.
#[test]
fn a_generic_body_edit_reaches_callers_in_other_modules() {
    let left = ("app:left", STORE_CALLER.1);
    let keeps = ("app:utils", "fn Store<T>(r: &mut &T, v: &T) {}");
    let stores = ("app:utils", "fn Store<T>(r: &mut &T, v: &T) { r.* = v; }");
    assert_store_reaches_both_callers(&[keeps, left, STORE_CALLER], &[stores, left, STORE_CALLER]);
}

#[test]
fn a_spread_fix_depends_on_the_current_callees_loans() {
    let main = (
        "app:main",
        "import \"app:utils\";
        fn bump(values: ...mut i32) {}
        fn main() {
            let mut data = [1, 2];
            let other = 0;
            let mut held = &other;
            utils::Store(&mut held, &data[0]);
            bump(data);
            let used = held.*;
        }",
    );
    let keeps = ("app:utils", "fn Store<T>(r: &mut &T, v: &T) {}");
    let stores = ("app:utils", "fn Store<T>(r: &mut &T, v: &T) { r.* = v; }");
    let mut results = Results::reusable();
    for (callee, safe) in [(keeps, true), (stores, false), (keeps, true)] {
        let program = load(&[callee, main]);
        results = run(&program, x86_64(), results, false, None);
        let report = reported(&program, &results);
        let [error] = &report.diagnostics[..] else {
            panic!("{:?}", report.diagnostics)
        };
        assert_eq!(error.code.id, "T0001");
        let edit = error
            .notes
            .iter()
            .find(|note| !note.fixes().is_empty())
            .unwrap();
        assert_eq!(edit.has_sure_fix(), safe, "{error:?}");
    }
}

/// A body that starts storing a reference through a parameter changes its
/// loan summary, so its unchanged callers are checked again.
#[test]
fn a_store_added_to_a_body_checks_its_callers() {
    let keeps = ("app:utils", "fn Store(r: &mut &i32, v: &i32) {}");
    let (first, _) = recompile(&[keeps, STORE_CALLER], Results::reusable());
    assert!(
        messages(&load(&[keeps, STORE_CALLER]), &first).is_empty(),
        "{:?}",
        messages(&load(&[keeps, STORE_CALLER]), &first)
    );
    let stores = ("app:utils", "fn Store(r: &mut &i32, v: &i32) { r.* = v; }");
    let (second, checked) = recompile(&[stores, STORE_CALLER], first);
    assert_eq!(checked, ["app:utils", "app:main"]);
    assert_eq!(
        messages(&load(&[stores, STORE_CALLER]), &second),
        [STORE_CHANGED]
    );
}

/// A reused module's bodies are not checked, so the loan summaries of its
/// functions come from the compile that checked them.
#[test]
fn a_reused_module_keeps_its_loan_summaries() {
    let stores = ("app:utils", "fn Store(r: &mut &i32, v: &i32) { r.* = v; }");
    let (first, _) = recompile(&[stores, STORE_CALLER], Results::reusable());
    assert_eq!(
        messages(&load(&[stores, STORE_CALLER]), &first),
        [STORE_CHANGED]
    );
    let edited = (
        "app:main",
        "import \"app:utils\";
        fn main() { let z = 0; let mut y = 2; let mut r = &z; utils::Store(&mut r, &y); y = 4; let read = r.*; }",
    );
    let (second, checked) = recompile(&[stores, edited], first);
    assert_eq!(checked, ["app:main"]);
    assert_eq!(messages(&load(&[stores, edited]), &second), [STORE_CHANGED]);
}

/// An array's length must fit the target's `usize`, which its `len` is:
/// 2^32 does on a 64-bit target, not on a 32-bit one, where 2^32 - 1
/// still does.
#[test]
fn array_lengths_fit_the_target_usize() {
    let program = load(&[(
        "app:main",
        // Of values that take no bytes, so only the length is too big.
        "struct Empty {}
            fn main() { let a: [4294967296]Empty; let b: [4294967295]Empty; }",
    )]);
    let at = |target| messages_on(&program, target);
    assert_eq!(
        at("i686-linux"),
        ["an array length must fit `usize`, of 32 bits"]
    );
    assert!(at("x86_64-linux").is_empty(), "{:?}", at("x86_64-linux"));
}

/// A value must take at most `isize::MAX` bytes of the target, as LLVM
/// counts the bytes of a copy as signed.
#[test]
fn values_fit_the_target() {
    let program = load(&[(
        "app:main",
        "struct Halves { a: [1073741824]u8, b: [1073741824]u8 }
            fn main() { let fits: [2147483647]u8; let over: [2147483648]u8; }",
    )]);
    let at = |target| messages_on(&program, target);
    let too_big = |text| {
        format!("`{text}` is too big for i686-linux, where a value takes at most 2147483647 bytes")
    };
    assert_eq!(
        at("i686-linux"),
        [too_big("Halves"), too_big("[2147483648]u8")]
    );
    assert!(at("x86_64-linux").is_empty(), "{:?}", at("x86_64-linux"));
}

/// An `extern` integer must be one C has on the target: at most 128 bits
/// on AArch64.
#[test]
fn extern_integers_are_ones_c_has() {
    let program = load(&[(
        "app:main",
        "#[extern(\"c_wide\")]\nfn wide(a: i128, b: i129) -> i200;",
    )]);
    let at = |target| messages_on(&program, target);
    let none =
        |text| format!("C has no `{text}` on aarch64-linux, whose integers have at most 128 bits");
    assert_eq!(at("aarch64-linux"), [none("i129"), none("i200")]);
    assert!(at("x86_64-linux").is_empty(), "{:?}", at("x86_64-linux"));
}

/// A diagnostic may point into another module's file, here where the type
/// a local is named after is declared. A comment that moves that
/// declaration changes nothing either reads, so nothing is checked again,
/// and the label moves with the type.
#[test]
fn a_label_in_another_file_follows_its_edit() {
    let main = ("app:main", "fn main() { let Point = 1; }");
    let prelude = ("core:global", "struct Point {}");
    let (first, _) = recompile(&[prelude, main], Results::reusable());
    let moved = ("core:global", "// moved down\nstruct Point {}");
    let program = load(&[moved, main]);
    let (second, checked) = checked_modules(&program, first);
    assert!(checked.is_empty(), "{checked:?}");
    let report = reported(&program, &second);
    let labels: Vec<(String, u32)> = (report.diagnostics.iter())
        .flat_map(|diagnostic| &diagnostic.labels)
        .map(|label| {
            let (file, span) = report.sources.locate(&label.at);
            (source::path_text(file.disk_path()), span.start)
        })
        .collect();
    let declared = (
        "/peeper-build-test/libs/core/src/global.peep".to_owned(),
        21,
    );
    assert!(labels.contains(&declared), "{labels:?}");
}

#[test]
fn a_local_name_can_shadow_a_prelude_hit_after_an_edit() {
    let prelude = ("core:global", "const Count: i32 = 1;");
    let source = "fn Size() -> i32 { return Count; } fn Other() -> i32 { return 0; }";
    let original = [prelude, ("app:main", source)];
    let (before, _) = rechecked_functions(&original, Results::reusable());
    assert!(messages(&load(&original), &before).is_empty());

    let shadow = format!("{source} const Count: bool = true;");
    let edited = [prelude, ("app:main", shadow.as_str())];
    let (after, checked) = rechecked_functions(&edited, before);
    assert_eq!(checked, ["Size"]);
    let (fresh, _) = recompile(&edited, Results::reusable());
    let program = load(&edited);
    let expected = full_messages(&program, &fresh);
    assert_eq!(expected.len(), 1, "{expected:?}");
    assert_eq!(full_messages(&program, &after), expected);

    let (restored, checked) = rechecked_functions(&original, after);
    assert_eq!(checked, ["Size"]);
    assert!(messages(&load(&original), &restored).is_empty());
}

#[test]
fn a_prelude_edit_checks_what_it_changes() {
    let prelude = ("core:global", "const Stdout: i32 = 1;\nfn Helper() {}");
    let main = ("app:main", "fn main() { let out = Stdout; }");
    let (first, _) = recompile(&[prelude, main], Results::reusable());
    let body = (
        "core:global",
        "const Stdout: i32 = 1;\nfn Helper() { let a = 1; }",
    );
    let (second, checked) = recompile(&[body, main], first);
    assert_eq!(checked, ["core:global"]);
    let value = (
        "core:global",
        "const Stdout: i32 = 2;\nfn Helper() { let a = 1; }",
    );
    let (third, checked) = recompile(&[value, main], second);
    assert_eq!(checked, ["app:main"]);
    assert!(
        messages(&load(&[value, main]), &third).is_empty(),
        "{:?}",
        messages(&load(&[value, main]), &third)
    );
}

/// What each name stands for is part of a module's list of names: the
/// suggestion for an unknown type reads only the types in it, so a
/// function that becomes a type of the same name is suggested after the
/// edit as by a fresh compile.
#[test]
fn a_name_that_changes_kind_changes_the_suggestions() {
    let function = ("core:global", "fn Pointy() {}");
    let main = ("app:main", "fn main() { let p: Pointx = 1; }");
    let (first, _) = recompile(&[function, main], Results::reusable());
    assert_eq!(
        messages(&load(&[function, main]), &first),
        ["unknown type `Pointx`"]
    );
    let type_named = ("core:global", "struct Pointy {}");
    let (second, _) = recompile(&[type_named, main], first);
    let (fresh, _) = recompile(&[type_named, main], Results::reusable());
    let program = load(&[type_named, main]);
    let expected = full_messages(&program, &fresh);
    assert!(expected[0].contains("`Pointy`"), "{expected:?}");
    assert_eq!(full_messages(&program, &second), expected);
}

/// A reused module's kept table names declarations by their places, so one
/// that moved is not read through it: `maker` is checked again, and
/// `user`, checked again for its own edit, finds `Point`, not what took
/// `Point`'s place.
#[test]
fn a_kept_table_names_no_declaration_that_moved() {
    let point = ("app:point", "struct Point { x: i32 }");
    let maker = (
        "app:maker",
        "import \"app:point\";\nfn Make() -> point::Point { return point::Point::{ x = 1 }; }",
    );
    let user = |text: &'static str| ("app:user", text);
    let main = ("app:main", "import \"app:user\";\nfn main() {}");
    let using = "import \"app:maker\";\nfn Use() { let wrong: i32 = maker::Make(); }";
    let (first, _) = recompile(&[point, maker, user(using), main], Results::reusable());
    let moved = (
        "app:point",
        "struct Other { y: bool }\nstruct Point { x: i32 }",
    );
    let edited = "import \"app:maker\";\nfn Use() { let wrong: i32 = maker::Make();  }";
    let program = [moved, maker, user(edited), main];
    let (second, checked) = recompile(&program, first);
    assert_eq!(checked, ["app:maker", "app:user"]);
    let (fresh, _) = recompile(&program, Results::reusable());
    assert_eq!(
        messages(&load(&program), &second),
        messages(&load(&program), &fresh)
    );
    assert!(
        messages(&load(&program), &second)[0].contains("Point"),
        "{:?}",
        messages(&load(&program), &second)
    );
}

/// A module an import adds before others takes a new id, so the others
/// keep theirs and their tables: `maker` is reused, and so is `main`'s
/// function, which the new import line moves but does not change.
#[test]
fn a_module_added_before_others_keeps_their_tables() {
    let point = ("app:point", "struct Point { x: i32 }");
    let maker = (
        "app:maker",
        "import \"app:point\";\nfn Make() -> point::Point { return point::Point::{ x = 1 }; }",
    );
    let main = (
        "app:main",
        "import \"app:maker\";\nfn main() { let wrong: i32 = maker::Make(); }",
    );
    let before = load(&[point, maker, main]);
    let (first, _) = checked_modules(&before, Results::reusable().observe::<Index>());
    let added = ("app:added", "struct Other { y: bool }");
    let importing = (
        "app:main",
        "import \"app:added\";\nimport \"app:maker\";\nfn main() { let wrong: i32 = maker::Make(); }",
    );
    let program = [added, point, maker, importing];
    let after = load_after(&program, project::Load::Reuse(&before));
    let (second, checked) = checked_modules(&after, first);
    assert!(checked.is_empty(), "{checked:?}");
    let imports = second
        .observer()
        .facts(after.entry)
        .filter_map(|(_, fact)| match fact.kind {
            FactKind::Name(Symbol::Module(id)) => id.resolve(&after.modules).name(),
            _ => None,
        });
    assert_eq!(imports.collect::<Vec<_>>(), ["maker"]);
    let reused: Vec<String> = reused_files(&second);
    assert_eq!(
        reused,
        [
            "/peeper-build-test/src/point.peep",
            "/peeper-build-test/src/maker.peep",
            "/peeper-build-test/src/main.peep"
        ]
    );
    let (fresh, _) = recompile(&program, Results::reusable());
    assert_eq!(messages(&after, &second), messages(&load(&program), &fresh));
    assert!(
        messages(&after, &second)[0].contains("Point"),
        "{:?}",
        messages(&after, &second)
    );
}

/// A program loaded afresh, whose ids are not the ones a previous compile
/// named modules by, reuses none of that compile's results: here `a` and `b`
/// swap ids, and `main`, whose text is as it was, would read one as the other.
#[test]
fn a_program_loaded_afresh_with_other_ids_reuses_nothing() {
    let a = ("app:a", "struct A { x: i32 }");
    let b = ("app:b", "struct B { y: bool }");
    let main = (
        "app:main",
        "import \"app:a\";\nimport \"app:b\";\nfn main(first: a::A, second: b::B) {}",
    );
    let (first, _) = recompile(&[a, b, main], Results::reusable());
    let a_imports_b = ("app:a", "import \"app:b\";\nstruct A { x: i32 }");
    let program = [a_imports_b, b, main];
    let (second, _) = recompile(&program, first);
    assert_eq!(reused_files(&second).len(), 0);
    let (fresh, _) = recompile(&program, Results::reusable());
    assert_eq!(
        messages(&load(&program), &second),
        messages(&load(&program), &fresh)
    );
}

#[test]
fn a_fresh_load_with_fewer_modules_reuses_nothing() {
    let main = ("app:main", "fn main() {}");
    let broken = ("app:main", "fn main() { let bad: bool = 1; }");
    for remaining in [main, broken] {
        let (previous, _) = recompile(&[main, ("app:z", "fn Z() {}")], Results::reusable());
        let program = load(&[remaining]);
        let (results, checked) = checked_modules(&program, previous);
        assert_eq!(checked, ["app:main"]);
        assert_eq!(results.reused().count(), 0);
        let (fresh, _) = checked_modules(&program, Results::reusable());
        assert_eq!(described(&program, &results), described(&program, &fresh));
    }
}

#[test]
fn editor_facts_are_independent_of_reuse() {
    let text = "fn Id<T>(x: T) -> T { let wrong: bool = 1; return x; } fn main() {}";
    let program = load(&[("app:main", text)]);
    let moved = format!("// note\n{text}");
    let edited = load_after(&[("app:main", &moved)], project::Load::Reuse(&program));
    for (initial, reuse) in [(Results::default(), false), (Results::reusable(), true)] {
        let (first, checked) = checked_modules(&program, initial);
        assert_eq!(checked, ["app:main"]);
        let errors = messages(&program, &first);
        assert_eq!(errors, ["mismatched types: expected `bool`, found `i32`"]);
        let (again, checked) = checked_modules(&program, first);
        assert_eq!(checked.is_empty(), reuse);
        let expected = described(&program, &again);
        let (editor, checked) = checked_modules(&program, again.observe::<Index>());
        assert_eq!(checked, ["app:main"]);
        let facts = editor.observer().facts(None).count();
        assert!(facts > 0);
        let (mut previous, checked) = checked_modules(&program, editor);
        assert_eq!(checked.is_empty(), reuse);
        assert_eq!(previous.observer().facts(None).count(), facts);
        assert_eq!(described(&program, &previous), expected);
        for (current, source) in [(&edited, moved.as_str()), (&program, text)] {
            let (results, checked) = checked_modules(current, previous);
            assert_eq!(checked.is_empty(), reuse);
            assert_eq!(messages(current, &results), errors);
            let (fresh, _) = checked_modules(current, Results::default());
            assert_eq!(described(current, &results), described(current, &fresh));
            assert_eq!(results.observer().facts(None).count(), facts);
            let parameter = source.find('T').unwrap();
            let mut sites = Vec::new();
            for (_, fact) in results.observer().facts(None) {
                if let FactKind::Name(Symbol::TypeArgument { declared, .. }) = fact.kind {
                    assert_eq!(declared, Span::new(parameter, parameter + 1));
                    sites.push(fact.span.range());
                }
            }
            sites.sort_by_key(|site| site.start);
            let names = source.match_indices('T').map(|(i, _)| i..i + 1);
            assert_eq!(sites, names.collect::<Vec<_>>());
            previous = results;
        }
    }
}

/// A module the load no longer reaches keeps its id but is not checked, so
/// nothing reports from it; imported again, it has that id.
#[test]
fn a_module_no_longer_imported_keeps_its_id() {
    let side = ("app:side", "fn Side() { let wrong: bool = 1; }");
    let file = Path::new("/peeper-build-test/src/side.peep");
    let with_side = ("app:main", "import \"app:side\";\nfn main() {}");
    let first = load(&[side, with_side]);
    let id = first.module_id(file).unwrap();
    let results = Results::reusable().observe::<Index>();
    assert!(results.observer().facts(Some(id)).next().is_none());
    let (results, _) = checked_modules(&first, results);
    assert!(results.observer().facts(Some(id)).next().is_some());
    assert_eq!(
        messages(&first, &results),
        ["mismatched types: expected `bool`, found `i32`"]
    );
    let alone = ("app:main", "fn main() { let kept = 1; }");
    let second = load_after(&[alone], project::Load::Reuse(&first));
    assert_eq!((second.modules.len(), second.order.len()), (2, 1));
    assert_eq!(second.module_id(file), None);
    // The loader reserves the old slot. A standalone check must not keep its source.
    let removed = &second.modules[id.index()].ast.file;
    let owners = Arc::strong_count(removed);
    let (plain, _) = checked_modules(&second, Results::default());
    assert_eq!(Arc::strong_count(removed), owners);
    assert!(messages(&second, &plain).is_empty());
    let (results, _) = checked_modules(&second, results);
    assert!(results.observer().facts(None).next().is_some());
    assert!(results.observer().facts(Some(id)).next().is_none());
    let report = reported(&second, &results);
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert!(report.sources.files().is_empty());
    let third = load_after(&[side, with_side], project::Load::Reuse(&second));
    assert_eq!(third.module_id(file), Some(id));
    let (results, _) = checked_modules(&third, results);
    assert!(results.observer().facts(Some(id)).next().is_some());
    assert_eq!(
        messages(&third, &results),
        ["mismatched types: expected `bool`, found `i32`"]
    );
}

/// A reused module keeps its checks when a module is added before it, and
/// what it reported is not reported a second time.
#[test]
fn a_module_added_before_a_reused_one_reports_nothing_again() {
    let point = ("app:point", "struct Point { x: Missing }");
    let main = (
        "app:main",
        "import \"app:point\";\nfn main(point: point::Point) {}",
    );
    let before = load(&[point, main]);
    let (first, _) = checked_modules(&before, Results::reusable());
    let added = ("app:added", "struct Other { y: bool }");
    let importing = (
        "app:main",
        "import \"app:added\";\nimport \"app:point\";\nfn main(point: point::Point) {}",
    );
    let program = [added, point, importing];
    let after = load_after(&program, project::Load::Reuse(&before));
    let (second, _) = checked_modules(&after, first);
    let reused: Vec<String> = reused_files(&second);
    assert_eq!(
        reused,
        [
            "/peeper-build-test/src/point.peep",
            "/peeper-build-test/src/main.peep"
        ]
    );
    let (fresh, _) = recompile(&program, Results::reusable());
    assert_eq!(messages(&after, &second), messages(&load(&program), &fresh));
}

/// Whether every module sees a lowercase prelude function reads its
/// `#[builtin]`, so marking it checks again a module that missed it.
#[test]
fn a_prelude_function_made_builtin_checks_its_callers() {
    let plain = ("core:global", "fn size_of<T>(T: type) -> usize;");
    let main = ("app:main", "fn main() { let size = size_of(i32); }");
    let (first, _) = recompile(&[plain, main], Results::reusable());
    let builtin = (
        "core:global",
        "#[builtin]\nfn size_of<T>(T: type) -> usize;",
    );
    let (second, checked) = recompile(&[builtin, main], first);
    // A prelude without bodies puts out no function of its own.
    assert_eq!(checked, ["app:main"]);
    let (fresh, _) = recompile(&[builtin, main], Results::reusable());
    assert_eq!(
        messages(&load(&[builtin, main]), &second),
        messages(&load(&[builtin, main]), &fresh)
    );
}

#[test]
fn generic_copies_do_not_repeat_the_return_hint() {
    let program = load(&[(
        "app:main",
        "fn id<T>(x: T) -> T { x }
         fn main() { id::<i32>(1); id::<bool>(true); }",
    )]);
    let mut copies = 0;
    let results = run(
        &program,
        x86_64(),
        Results::default(),
        false,
        Some(Output::Mir(&mut |checked| {
            if checked.function.arguments != ConstArguments::NONE {
                copies += 1;
            }
        })),
    );
    assert_eq!(copies, 2);
    let diagnostics = results.checks(program.entry.unwrap()).emitted_diagnostics();
    assert_eq!(diagnostics.len(), 1);
    let diagnostic = &diagnostics[0];
    assert_eq!(diagnostic.code.severity, Severity::Hint);
    let [help] = diagnostic.notes.as_slice() else {
        panic!("expected one fix")
    };
    assert!(help.has_sure_fix());
    let [before, after] = help.fixes() else {
        panic!("expected two edits")
    };
    let tail = diagnostic.labels[0].at.span;
    assert_eq!(before.at.span, Span::at(tail.start as usize));
    assert_eq!(before.new_text, "return ");
    assert_eq!(after.at.span, Span::at(tail.end as usize));
    assert_eq!(after.new_text, ";");
}

/// What a copy's check finds goes to the module that called for it, with
/// that call marked, also from a copy made inside another copy; an error
/// every copy finds in the function's text is shown once, as the
/// function's own body reports it in its module, also after an error of
/// the calling module's own.
#[test]
fn copies_report_once_to_the_calling_module() {
    let program = load(&[
        (
            "app:list",
            "fn Twice<T>(T: type, x: T) -> T { let wrong: i32 = true; return add(T, x); }
            fn add<T>(T: type, x: T) -> T { return x + x; }",
        ),
        (
            "app:main",
            "import \"app:list\";
            fn main() { let own: bool = 1; list::Twice(i32, 1); list::Twice(bool, true); list::Twice(i64, 2); }",
        ),
    ]);
    let results = run(&program, x86_64(), Results::reusable(), false, None);
    let report = reported(&program, &results);
    let found = |diagnostics: &mut dyn Iterator<Item = &Diagnostic>| {
        let labels = |diagnostic: &Diagnostic| {
            let label = |label: &diagnostics::Label| {
                let (file, span) = report.sources.locate(&label.at);
                format!("{} {}", file.slice(span), label.message)
            };
            diagnostic.labels.iter().map(label).collect()
        };
        diagnostics
            .map(|diagnostic| (diagnostic.message.clone(), labels(diagnostic)))
            .collect::<Vec<(String, Vec<String>)>>()
    };
    let wrong_whatever_its_types = (
        "mismatched types: expected `i32`, found `bool`".to_string(),
        vec!["true ".to_string()],
    );
    let own = found(
        &mut results
            .checks(ModuleId::from_index(0))
            .emitted_diagnostics()
            .iter(),
    );
    assert_eq!(own, std::slice::from_ref(&wrong_whatever_its_types));
    assert_eq!(
        found(&mut report.diagnostics.iter()),
        [
            wrong_whatever_its_types,
            (
                "operator `+` cannot be applied to `bool`".to_string(),
                vec![
                    "+ ".to_string(),
                    "x ".to_string(),
                    "add(T, x) in `add<bool>`, the copy made here".to_string(),
                ]
            ),
            (
                "mismatched types: expected `bool`, found `i32`".to_string(),
                vec!["1 ".to_string()],
            ),
        ]
    );
}

/// Two modules make one copy whose body has an error, which the first
/// reports. An edit that takes the first one's call away leaves the
/// error to the second, reused, as a fresh compile reports it.
#[test]
fn a_copy_error_stays_when_its_first_caller_stops_calling() {
    let list = (
        "app:list",
        "fn Add<T>(T: type, x: T) -> T { return x + x; }",
    );
    let first_caller = (
        "app:a",
        "import \"app:list\";\nfn A() { list::Add(bool, true); }",
    );
    let second_caller = (
        "app:b",
        "import \"app:list\";\nfn B() { list::Add(bool, false); }",
    );
    let main = (
        "app:main",
        "import \"app:a\";\nimport \"app:b\";\nfn main() { a::A(); b::B(); }",
    );
    let (first, _) = recompile(
        &[list, first_caller, second_caller, main],
        Results::reusable(),
    );
    let found = messages(&load(&[list, first_caller, second_caller, main]), &first);
    assert_eq!(found, ["operator `+` cannot be applied to `bool`"]);
    // The copy's body and its first call move by different offsets.
    let moved = load(&[
        (list.0, &format!("\n{}", list.1)),
        (first_caller.0, &format!("\n\n{}", first_caller.1)),
        second_caller,
        main,
    ]);
    let (shifted, checked) = checked_modules(&moved, first);
    assert!(checked.is_empty());
    let (fresh, _) = checked_modules(&moved, Results::default());
    assert_eq!(described(&moved, &shifted), described(&moved, &fresh));
    let edited = ("app:a", "import \"app:list\";\nfn A() {}");
    let (second, checked) = recompile(&[list, edited, second_caller, main], shifted);
    assert_eq!(checked, ["app:a"]);
    assert_eq!(
        messages(&load(&[list, edited, second_caller, main]), &second),
        found
    );
    // Identical calls at the same offset still have distinct source files.
    let matching = (
        "app:b",
        "import \"app:list\";\nfn B() { list::Add(bool, true); }",
    );
    let neither = ("app:b", "import \"app:list\";\nfn B() {}");
    let errors = messages_kept_as_fresh(&[
        &[list, first_caller, matching, main],
        &[list, edited, matching, main],
        &[list, edited, neither, main],
        &[list, first_caller, second_caller, main],
    ]);
    assert_eq!(errors, [found.clone(), found.clone(), vec![], found]);
}

/// The recursive call cannot keep either copy alive on its own.
#[test]
fn a_recursive_copy_needs_a_live_caller() {
    let both = "fn Add<T>(x: T) -> T { return x + x; }
fn Wrap<T>(x: T) -> T { Wrap(x); return Add(x); }
fn A() { Wrap(true); }
fn B() { Wrap(false); }
fn main() { Wrap(1); let wrong: i32 = true; }";
    let one = both.replace("Wrap(true);", "");
    let neither = one.replace("Wrap(false);", "");
    let errors = messages_kept_as_fresh(&[
        &[("app:main", both)],
        &[("app:main", &one)],
        &[("app:main", &neither)],
        &[("app:main", both)],
    ]);
    let other = "mismatched types: expected `i32`, found `bool`";
    assert_eq!(
        errors[0],
        ["operator `+` cannot be applied to `bool`", other]
    );
    assert_eq!(errors[1], errors[0]);
    assert_eq!(errors[2], [other]);
    assert_eq!(errors[3], errors[0]);
}

/// The nested call is in the library even if a different importer keeps Wrap.
#[test]
fn a_copy_label_follows_source_order_across_modules() {
    let lib = (
        "app:lib",
        "fn Add<T>(x: T) -> T { return x + x; }\nfn Wrap<T>(x: T) -> T { return Add(x); }",
    );
    let first = ("app:a", "import \"app:lib\";\nfn A() { lib::Wrap(true); }");
    let edited = ("app:a", "import \"app:lib\";\nfn A() {}");
    let second = (
        "app:b",
        "import \"app:lib\";\nfn B() { lib::Add(true); lib::Wrap(false); }",
    );
    let main = (
        "app:main",
        "import \"app:a\";\nimport \"app:b\";\nfn main() {}",
    );
    let errors =
        messages_kept_as_fresh(&[&[lib, first, second, main], &[lib, edited, second, main]]);
    assert_eq!(errors[0], ["operator `+` cannot be applied to `bool`"]);
    assert_eq!(errors[1], errors[0]);
}

/// Both errors have the same spans. Only their copy names distinguish them.
#[test]
fn copy_labels_at_the_same_place_keep_their_order() {
    let both = "fn Add<T,U>(x: T, y: U) -> T { return x + x; }
fn Wrap<T,U>(x: T, y: U) -> T { return Add(x, y); }
fn main() { Wrap(true, 1); Wrap(true, false); }";
    let one = both.replace("Wrap(true, 1); ", "");
    let extra = both.replace("fn main()", "fn Other() { Wrap(0, true); }\nfn main()");
    let errors = messages_kept_as_fresh(&[
        &[("app:main", &one)],
        &[("app:main", both)],
        &[("app:main", &extra)],
        &[("app:main", both)],
    ]);
    assert_eq!(errors[0], ["operator `+` cannot be applied to `bool`"]);
    assert_eq!(errors[1].len(), 2);
}

/// A copy can encounter a different runtime variable first. Each bad
/// initializer still has one error, even when the caller owns the copy.
#[test]
fn copies_report_each_invalid_constant_once() {
    let library = (
        "app:lib",
        "fn Take<T>(x: i32) -> i32 { return x; }
        fn Read<T>(x: i32, y: i32) {
            const A = Take::<T>(y + x);
            const B = Take::<T>(x + y);
        }",
    );
    let none = ("app:main", "import \"app:lib\"; fn main() {}");
    let both = (
        "app:main",
        "import \"app:lib\"; fn main() { lib::Read::<i32>(1, 2); lib::Read::<bool>(1, 2); }",
    );
    let errors = messages_kept_as_fresh(&[
        &[library, none],
        &[library, both],
        &[library, none],
        &[library, both],
    ]);
    let message = "the value of a constant must be known at compile time";
    assert_eq!(errors, [[message; 2]; 4]);
    assert_eq!(
        diagnostics(&[library, both]),
        expected(&[
            ("T0004", message, "Take::<T>(y + x)"),
            ("T0004", message, "Take::<T>(x + y)"),
        ])
    );
}

/// A copy finds again what its function's own body reports, and leaves it
/// out, though that function's module is reused and its file loaded again.
#[test]
fn a_copy_repeats_no_error_of_a_reused_function() {
    let list = (
        "app:list",
        "fn Add<T>(T: type, x: T) -> T { let wrong: i32 = true; return x; }",
    );
    let main = (
        "app:main",
        "import \"app:list\";\nfn main() { list::Add(i32, 1); }",
    );
    let (first, _) = recompile(&[list, main], Results::reusable());
    let found = messages(&load(&[list, main]), &first);
    assert_eq!(found, ["mismatched types: expected `i32`, found `bool`"]);
    let edited = (
        "app:main",
        "import \"app:list\";\nfn main() { list::Add(i32, 2); }",
    );
    let (second, checked) = recompile(&[list, edited], first);
    assert_eq!(checked, ["app:main"]);
    assert_eq!(
        reused_files(&second),
        [
            "/peeper-build-test/src/list.peep",
            "/peeper-build-test/src/main.peep"
        ]
    );
    assert_eq!(messages(&load(&[list, edited]), &second), found);
}

/// A constraint false for what a call gives is the error of each such call,
/// marked at the call, with the constraint marked in its function's module;
/// the function's own module reports nothing.
#[test]
fn a_false_constraint_is_reported_at_each_call() {
    let program = load(&[
        (
            "app:list",
            "#[builtin]
            fn is_int<T>(T: type) -> bool;
            fn Number<T>(T: type) -> bool { return is_int(T); }
            fn Largest<T>(a: T, b: T) -> T where T: Number { return a; }",
        ),
        (
            "app:main",
            "import \"app:list\";
            fn main() { list::Largest(true, false); list::Largest(1, 2); list::Largest(false, true); }",
        ),
    ]);
    let results = run(&program, x86_64(), Results::reusable(), false, None);
    let library = results.checks(ModuleId::from_index(0));
    assert!(library.emitted_diagnostics().is_empty());
    let report = reported(&program, &results);
    let shown: Vec<(String, Vec<String>)> = (report.diagnostics.iter())
        .map(|diagnostic| {
            let labels = diagnostic.labels.iter().map(|label| {
                let (file, span) = report.sources.locate(&label.at);
                let module = file.disk_path().file_name().unwrap().to_string_lossy();
                format!("{module}: {} {}", file.slice(span), label.message)
            });
            (diagnostic.message.clone(), labels.collect())
        })
        .collect();
    let at = |call: &str| {
        (
            "`T: Number` is false for `Largest<bool>`".to_string(),
            vec![
                format!("main.peep: list::Largest({call}) "),
                "list.peep: T: Number ".to_string(),
            ],
        )
    };
    assert_eq!(shown, [at("true, false"), at("false, true")]);
}

/// A call with a positional type argument builds a copy in the importer.
/// A change to the copied body must recheck that importer.
#[test]
fn a_type_parameter_body_edit_checks_its_importers() {
    let utils = |body: &str| format!("fn Size<T>(T: type) -> usize {{ return {body}; }}");
    let main = (
        "app:main",
        "import \"app:utils\";\nfn main() { utils::Size(i32); }",
    );
    let before = utils("size_of(T)");
    let (first, _) = recompile(&[("app:utils", &before), main], Results::reusable());
    let after = utils("align_of(T)");
    let (_, checked) = recompile(&[("app:utils", &after), main], first);
    assert_eq!(checked, ["app:main"]);
}

/// The own body of a function with `const` parameters, which no call
/// copies, is checked with no type for its `T`: it reports what is wrong
/// whatever `T` is, here an unknown name, nothing of what has `T`'s type,
/// and nothing of a copy only that body would make, here one whose error
/// is in the copy alone. It is not built: only `main` is.
#[test]
fn an_own_body_reports_what_no_type_changes_and_makes_no_copy() {
    let utils = "fn Half<T>(T: type) -> T { return 1.5; }
fn Unused<T>(T: type, given: T) -> i32 { return Half(i32) + missing + given; }";
    let main = "import \"app:utils\";\nfn main() {}";
    let program = load(&[("app:utils", utils), ("app:main", main)]);
    let mut built = Vec::new();
    let found = run(
        &program,
        x86_64(),
        Results::reusable(),
        false,
        Some(Output::Mir(&mut |CheckedFunction { function, .. }| {
            built.push(model::program::declared_path(
                &program.modules,
                function.definition,
            ));
        })),
    );
    assert_eq!(messages(&program, &found), ["unknown name `missing`"]);
    assert_eq!(built, ["main"]);
}

fn append_generic_steps(text: &mut String, count: usize, last: &str) {
    use std::fmt::Write;

    for step in 0..count - 1 {
        writeln!(
            text,
            "fn step_{step}<T>(value: T) {{ step_{}(value); }}",
            step + 1
        )
        .unwrap();
    }
    writeln!(text, "fn step_{}<T>(value: T) {{ {last} }}", count - 1).unwrap();
}

#[test]
fn distinct_generic_copies_have_a_separate_nesting_limit() {
    let check = |count| {
        let mut text = "fn main() { step_0(0); }\n".to_string();
        append_generic_steps(&mut text, count, "");
        diagnostics(&[("app:main", &text)])
    };
    let accepted = check(256);
    assert!(accepted.is_empty(), "{accepted:?}");
    assert_eq!(check(257), [(
        "T0043",
        "generic copy nesting exceeds the compiler limit of 256 while making a copy of `step_256`".into(),
        "step_256(value)".into(),
    )]);
}

/// Both importers reach the limit after checking Wrap but before checking
/// Leaf. The independent call in main needs both, including after an edit.
#[test]
fn a_stopped_expansion_cannot_hide_a_shared_body() {
    let lib = (
        "app:lib",
        "fn Leaf<T>(x: T) { let bad: bool = x; }
         fn Wrap<T>(x: T) { Leaf(x); }
         fn Down<T>(const n: i32, x: T) {
             if n == 0 { return; }
             if n == 64 { Leaf(1); }
             Down(n - 1, x);
             if n == 64 { Wrap(1); }
         }",
    );
    let first = ("app:a", "import \"app:lib\"; fn A() { lib::Down(64, 1); }");
    let second = (
        "app:b",
        "import \"app:a\"; import \"app:lib\"; fn B() { lib::Down(64, true); }",
    );
    let empty_a = ("app:a", "import \"app:lib\"; fn A() {}");
    let empty_b = ("app:b", "import \"app:a\"; import \"app:lib\"; fn B() {}");
    let main = (
        "app:main",
        "import \"app:b\"; import \"app:lib\"; fn main() {}",
    );
    let wrap = (
        "app:main",
        "import \"app:b\"; import \"app:lib\"; fn main() { lib::Wrap(1); }",
    );
    let errors = messages_kept_as_fresh(&[
        &[lib, first, empty_b, main],
        &[lib, first, empty_b, main],
        &[lib, empty_a, empty_b, wrap],
        &[lib, first, second, wrap],
        &[lib, first, second, wrap],
        &[lib, first, empty_b, wrap],
        &[lib, empty_a, empty_b, main],
    ]);
    let limit = "generic expansion exceeds the compiler limit of 64 copies of `Down` on one branch";
    let bad = "mismatched types: expected `bool`, found `i32`";
    assert_eq!(errors[0], [limit]);
    assert_eq!(errors[1], errors[0]);
    assert_eq!(errors[2], [bad]);
    assert_eq!(errors[3], [bad, limit]);
    assert_eq!(errors[4], errors[3]);
    assert_eq!(errors[5], errors[3]);
    assert!(errors[6].is_empty());
}

#[test]
fn a_stopped_expansion_keeps_one_limit_per_independent_caller() {
    let text = "fn Grow<T>(T: type) -> i32 { Grow(*T); Grow([1]T); return 0; }
        const K = Grow(i32);
        fn main() { Grow([1]i32); }";
    let branch = text.replace("return 0;", "let x = false; if x { return 1; } return 0;");
    let files = [("app:main", text)];
    let edited = [("app:main", branch.as_str())];
    let limit = "generic expansion exceeds the compiler limit of 64 copies of `Grow` on one branch";
    for errors in messages_kept_as_fresh(&[&files, &files, &edited, &files]) {
        assert_eq!(errors, [limit, limit]);
    }
}

#[test]
fn a_stopped_expansion_keeps_independent_errors_after_reordering() {
    let nested = "fn Grow(const n: i32) { if n != 0 { Grow(n - 1); } }
        fn Down(const n: i32, stop: bool) -> i32 {
            if n == 0 { return 1; }
            Grow(64);
            if stop { return 2; }
            return Down(n - 1, stop);
        }";
    let shared = "fn Leaf<T>(x: T) { let bad: bool = x; }
        fn Grow(const n: i32) { if n != 0 { Grow(n - 1); } Leaf(1); }
        fn Down(const n: i32) -> i32 { Grow(64); Leaf(1); return n; }";
    let main = "fn main() { Grow(64); }";
    let grow = "generic expansion exceeds the compiler limit of 64 copies of `Grow` on one branch";
    let down = "generic expansion exceeds the compiler limit of 64 copies of `Down` on one branch";
    let bad = "mismatched types: expected `bool`, found `i32`";
    for (lib, constant, expected) in [
        (nested, "const K = Down(64, false);", [grow, down]),
        (shared, "const K = Down(1);", [bad, grow]),
    ] {
        let first = format!("{lib} {constant} {main}");
        let last = format!("{lib} {main} {constant}");
        let constant_first = [("app:main", first.as_str())];
        let main_first = [("app:main", last.as_str())];
        for errors in messages_kept_as_fresh(&[&constant_first, &main_first, &constant_first]) {
            assert_eq!(errors, expected);
        }
    }
}

/// Wrap resumes both neighbors. Leaf must run before Grow reaches its
/// own limit, just as it does when Wrap makes the requests first.
#[test]
fn a_stopped_expansion_keeps_the_order_of_pending_bodies() {
    let lib = "fn Leaf<T>(x: T) { let bad: bool = x; }
        fn Grow<T>(T: type) { Grow(*T); }
        fn Wrap<T>(x: T) { Grow(i32); Leaf(x); }
        fn Down(const n: i32) -> i32 {
            if n == 0 { return 1; }
            if n == 64 { Grow(i32); Wrap(1); Leaf(1); }
            return Down(n - 1);
        }";
    let deep = "const K = Down(64);";
    let main = "fn main() { Wrap(1); }";
    for text in [
        format!("{lib} {deep} {main}"),
        format!("{lib} {main} {deep}"),
    ] {
        assert_eq!(
            messages_of(&text),
            [
                "mismatched types: expected `bool`, found `i32`",
                "generic expansion exceeds the compiler limit of 64 copies of `Grow` on one branch",
                "generic expansion exceeds the compiler limit of 64 copies of `Down` on one branch",
            ]
        );
    }
}

/// The call inside down(1) reached the limit only on the path from K.
#[test]
fn a_stopped_expansion_does_not_leave_its_error_on_a_shared_body() {
    let both = "fn down(const n: i32) -> i32 {
            if n == 0 { return 0; }
            return down(n - 1);
        }
        const K = down(64);
        const Short = down(1);
        fn main() {}";
    let short = both.replace("const K = down(64);", "");
    let errors = messages_kept_as_fresh(&[&[("app:main", both)], &[("app:main", &short)]]);
    assert_eq!(
        errors[0],
        ["generic expansion exceeds the compiler limit of 64 copies of `down` on one branch"]
    );
    assert!(errors[1].is_empty());
}

/// Preparing K checks other before the limit is reached. Its type error
/// leaves no MIR, but its call still needs the body of leaf.
#[test]
fn a_stopped_expansion_preserves_an_earlier_body_request() {
    let text = "fn leaf<T>(x: T) { let bad: bool = x; }
        fn down(const n: i32) -> i32 {
            if n == 0 { return 1; }
            leaf(1);
            down(n - 1);
            other();
            return 1;
        }
        const K = down(64);
        fn other() { leaf(1); let bad: i32 = false; }
        fn main() {}";
    assert_eq!(
        messages_of(text),
        [
            "mismatched types: expected `bool`, found `i32`",
            "generic expansion exceeds the compiler limit of 64 copies of `down` on one branch",
            "mismatched types: expected `i32`, found `bool`",
        ]
    );
}

/// `target<i32>` reached the limit evaluating K. Reading its signature
/// in an unrelated generic still needs to resolve the type of `wrong`.
#[test]
fn a_signature_read_uses_its_callers_copy_depth() {
    let mut text = String::new();
    append_generic_steps(&mut text, 255, "target(value);");
    text.push_str(
        "struct Box<T> { value: T }
fn target<T>(x: T) -> Box<T> { return Box::<T>::{ value = x }; }
fn start() -> i32 { step_0(1); return 0; }
const K = start();
fn unused<U>() { let wrong: bool = target(1); }
fn main() {}",
    );
    assert_eq!(
        diagnostics(&[("app:main", &text)]),
        expected(&[
            (
                "T0043",
                "generic copy nesting exceeds the compiler limit of 256 while making a copy of `Box`",
                "Box<T>"
            ),
            (
                "T0001",
                "mismatched types: expected `bool`, found `Box<i32>`",
                "target(1)"
            ),
        ])
    );
}

#[test]
fn changing_field_size_preserves_borrow_conflicts() {
    let snippet = "struct Item {}
        struct Pair { left: Item, right: Item }
        fn Read(r: &Item) {}
        fn Work(mut p: Pair, other: Item) {
            let r = &p.left;
            p.left = other;
            Read(r);
        }
        fn main() {}";
    let filled = snippet.replace("Item {}", "Item { n: i32 }");
    let sibling = snippet.replace("p.left =", "p.right =");
    let errors = messages_kept_as_fresh(&[
        &[("app:main", &filled)],
        &[("app:main", snippet)],
        &[("app:main", &sibling)],
        &[("app:main", snippet)],
    ]);
    assert_eq!(
        errors.iter().map(Vec::len).collect::<Vec<_>>(),
        [1, 1, 0, 1]
    );
    assert_eq!(errors[0], errors[1]);
}

/// Each element of an array keeps its own loans: a constant index reads,
/// replaces and borrows only its element, nested and inside structs, and ends
/// what was borrowed through it; an index known only when the program runs
/// may be any element.
#[test]
fn array_elements_keep_their_own_loans() {
    let check = |function: &str| -> Vec<(&'static str, String)> {
        let text =
            format!("struct Pair {{ first: &i32, second: &i32 }}\n{function}\nfn main() {{}}");
        let found = diagnostics(&[PRINTING, ("app:main", &text)]);
        found
            .into_iter()
            .map(|(code, message, _)| (code, message))
            .collect()
    };
    let accepted = [
        "struct Row { values: [2]i32, other: &i32 }
        fn f(i: usize, j: usize) {
            let mut x = 1;
            let rows = [Row::{ values = [2, 3], other = &x }, .{ values = [4, 5], other = &x }];
            let r = &rows[i].values[j];
            x = 6;
            println(r.*);
        }",
        // `pairs[1].second` is the fourth holder, not the second.
        "fn f() {
            let mut a = 1; let b = 2; let c = 3;
            let mut pairs: [2]Pair = [Pair::{ first = &c, second = &b }, Pair::{ first = &b, second = &a }];
            pairs[1].second = &c;
            a = 4;
            let all = &pairs;
            println(all.*[0].first.*);
        }",
        "fn f() {
            let mut a = 1; let b = 2;
            let mut grid: [2][2]&i32 = [[&b, &b], [&a, &b]];
            grid[1][0] = &b;
            a = 7;
            let rows = &grid;
            println(rows.*[0][0].*);
        }",
        // Repointing `muts[1]` ends the loan of what it pointed to.
        "fn f() {
            let mut a = 1; let mut b = 2; let mut c = 3;
            let mut muts: [2]&mut i32 = [&mut a, &mut b];
            let r = &muts[1].*;
            muts[1] = &mut c;
            muts[1].* = 5;
            println(r.*);
        }",
        "fn f() {
            let mut numbers: [2]i32 = [1, 2];
            let first = &mut numbers[0];
            let second = &mut numbers[1];
            first.* = 3;
            second.* = 4;
        }",
    ];
    for function in accepted {
        assert_eq!(check(function), [], "{function}");
    }
    let changed =
        |name: &str| format!("`{name}` is changed while a reference to it is still in use");
    let lent_twice =
        "`numbers` is borrowed as `&mut` while a `&mut` reference to it is still in use".to_owned();
    let refused = [
        (
            "fn f() {
                let mut a = 1; let mut b = 2; let mut c = 3;
                let mut muts: [2]&mut i32 = [&mut a, &mut b];
                let r = &muts[1].*;
                muts[0] = &mut c;
                muts[1].* = 5;
                println(r.*);
            }",
            changed("muts"),
        ),
        (
            "fn f(i: usize) {
                let mut a = 1; let b = 2; let c = 3;
                let mut refs: [2]&i32 = [&b, &c];
                refs[i] = &a;
                a = 5;
                println(refs[1].*);
            }",
            changed("a"),
        ),
        (
            "fn f(i: usize) {
                let mut a = 1; let b = 2;
                let refs: [2]&i32 = [&a, &b];
                a = 5;
                println(refs[i].*);
            }",
            changed("a"),
        ),
        (
            "fn f() {
                let mut numbers: [2]i32 = [1, 2];
                let first = &mut numbers[1];
                let again = &mut numbers[1];
                first.* = 3;
            }",
            lent_twice.clone(),
        ),
        (
            "fn f(i: usize) {
                let mut numbers: [2]i32 = [1, 2];
                let first = &mut numbers[i];
                let again = &mut numbers[0];
                first.* = 3;
            }",
            lent_twice,
        ),
    ];
    for (function, message) in refused {
        assert_eq!(check(function), [("T0037", message)], "{function}");
    }
}

#[test]
fn a_whole_match_binding_reports_the_same_conflicts_as_let() {
    let conflicts = |binding: &str| {
        messages_of(&format!(
            "struct Item {{ n: i32 }}
             fn take(item: Item) {{
                 let a = &item;
                 let b = &item;
                 let c = &item;
                 {binding}
                 let sum = a.n + b.n + c.n;
             }}"
        ))
    };
    let expected = ["`item` is moved while it is still borrowed"];
    assert_eq!(conflicts("let taken = item;"), expected);
    assert_eq!(conflicts("match item { taken => {} }"), expected);
}

#[test]
fn a_dynamic_read_can_reach_a_moved_field_but_not_its_sibling() {
    for take in [
        "let left = rows[0].left;",
        "let [.{ left, ... }, _] = rows;",
        "let .{ left, ... } = rows[0];",
        "match rows[0] { .{ left, ... } => {} }",
    ] {
        let source = format!(
            "struct Item {{ n: i32 }}
             struct Pair {{ left: Item, right: Item }}
             fn read(rows: [2]Pair, i: usize) {{
                 {take}
                 let good = rows[i].right.n;
                 let bad = rows[i].left.n;
             }}"
        );
        assert_eq!(
            diagnostics(&[("app:main", &source)]),
            expected(&[(
                "T0034",
                "`rows` is used after part of it was moved",
                "rows[i].left.n"
            )]),
            "{take}"
        );
    }
}

/// A move in code that never runs moves nothing: it is not named, and the
/// use before it in the loop was not moved by an earlier pass.
#[test]
fn a_move_that_never_runs_is_not_named() {
    let program = load(&[(
        "app:main",
        "struct Pair { left: i32, right: &i32 }
        fn consume(p: Pair) {}
        fn f(flag: bool, n: &i32) {
            let p = Pair::{ left = 1, right = n };
            if flag { consume(p); }
            for {
                consume(p);
                return;
                consume(p);
            }
        }
        fn main() {}",
    )]);
    let found = run(&program, x86_64(), Results::reusable(), false, None);
    let report = reported(&program, &found);
    let moved: Vec<&Diagnostic> = (report.diagnostics.iter())
        .filter(|diagnostic| diagnostic.message == "`p` is used after it was moved")
        .collect();
    let [moved] = moved[..] else {
        panic!("one use after a move: {moved:?}")
    };
    let labels: Vec<&str> = moved
        .labels
        .iter()
        .map(|label| label.message.as_str())
        .collect();
    assert_eq!(labels, ["`p` is used here", "`p` is moved here"]);
    let notes: Vec<&str> = moved.notes.iter().map(|note| note.text.as_str()).collect();
    assert!(
        !notes.contains(&"it was moved in an earlier pass of the loop"),
        "{notes:?}"
    );
}

/// An assignment evaluates its value before its place, even inside a loop.
/// A move that reaches a use only through the next iteration gets a note.
#[test]
fn only_a_move_from_a_loop_pass_says_so() {
    let program = load(&[(
        "app:main",
        "struct Pair { left: i32, right: &i32 }
        fn consume(p: Pair) -> i32 { return 1; }
        fn set_from_move(n: &i32) {
            let mut p = Pair::{ left = 1, right = n };
            p.left = consume(p);
        }
        fn move_each_pass(n: &i32) {
            let q = Pair::{ left = 1, right = n };
            for { consume(q); }
        }
        fn indexed(n: &i32, b: bool) {
            let mut numbers = [0];
            let r = Pair::{ left = 0, right = n };
            numbers[r.left] = if b { consume(r) } else { 0 };
            for b {
                let s = Pair::{ left = 0, right = n };
                numbers[s.left] = consume(s);
            }
        }
        fn read_next_pass(n: &i32, b: bool) {
            let t = Pair::{ left = 1, right = n };
            for b {
                let x = t.left;
                if b { consume(t); }
            }
        }
        fn constants() {
            const A = {
                let n = 1;
                let mut numbers = [0];
                let u = Pair::{ left = 0, right = &n };
                numbers[u.left] = consume(u);
                1
            };
            const B = {
                let n = 1;
                let v = Pair::{ left = 1, right = &n };
                for i in 0..2 {
                    if i == 0 { consume(v); continue; }
                    let x = v.left;
                }
                1
            };
            const C = {
                let n = 1;
                let w = Pair::{ left = 1, right = &n };
                for 0..1 { consume(w); }
                w.left
            };
        }
        fn main() {}",
    )]);
    let found = run(&program, x86_64(), Results::reusable(), false, None);
    let report = reported(&program, &found);
    let loop_notes: Vec<(&str, bool)> = (report.diagnostics.iter())
        .map(|diagnostic| {
            let from_a_pass = diagnostic
                .notes
                .iter()
                .any(|note| note.text == "it was moved in an earlier pass of the loop");
            (diagnostic.message.as_str(), from_a_pass)
        })
        .collect();
    assert_eq!(
        loop_notes,
        [
            ("cannot set a field of `p` after `p` was moved", false),
            ("`q` is used after it was moved", true),
            ("`r` is used after it was moved", false),
            ("`s` is used after it was moved", false),
            ("`t` is used after it was moved", true),
            ("`u` is used after it was moved", false),
            ("`v` is used after it was moved", true),
            ("`w` is used after it was moved", false),
        ]
    );
}

/// A body with an error has no loan summary, so its callers lend what its
/// signature names; once fixed, its summary may lend less, and the callers
/// are checked again.
#[test]
fn a_fixed_body_checks_its_callers_again() {
    let broken = (
        "app:utils",
        "fn Stub(a: &i32) -> &i32 in a { let c: bool = 1; panic \"todo\"; }",
    );
    let main = (
        "app:main",
        "import \"app:utils\";
        fn main() { let mut x = 1; let r = utils::Stub(&x); x = 2; let read = r.*; }",
    );
    let (first, _) = recompile(&[broken, main], Results::reusable());
    let changed = "`x` is changed while a reference to it is still in use";
    let mismatch = "mismatched types: expected `bool`, found `i32`";
    assert_eq!(
        messages(&load(&[broken, main]), &first),
        [changed, mismatch]
    );
    let fixed = (
        "app:utils",
        "fn Stub(a: &i32) -> &i32 in a { panic \"todo\"; }",
    );
    let (second, checked) = recompile(&[fixed, main], first);
    assert_eq!(checked, ["app:utils", "app:main"]);
    assert!(
        messages(&load(&[fixed, main]), &second).is_empty(),
        "{:?}",
        messages(&load(&[fixed, main]), &second)
    );
}

/// Each edit of a module another module of a test program may import,
/// compiled after the compile before it, reports what a fresh compile of
/// the edited program does: deleting a declaration, a struct field or an
/// interface method brings its error into each importer that used it, and
/// adding an unused function changes nothing else. The edits come from the
/// tree, so they name no feature.
#[test]
fn an_edit_reuses_only_what_a_fresh_compile_agrees_with() {
    let projects =
        std::env::temp_dir().join(format!("peeper-compile-edits-{}", std::process::id()));
    let libraries = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../_builtin_library");
    let none = HashMap::<PathBuf, String>::new();
    let compile = |program: &model::program::Program, previous: Results| {
        run(program, x86_64(), previous, false, None)
    };
    // Each diagnostic with every place it points at.
    let shown = |program: &model::program::Program, results: &Results| {
        let report = reported(program, results);
        let shown = report.diagnostics.iter().map(|diagnostic| {
            let labels = diagnostic.labels.iter();
            let places: Vec<String> = labels
                .map(|label| {
                    let (file, span) = report.sources.locate(&label.at);
                    format!("{}:{span:?}", source::path_text(file.disk_path()))
                })
                .collect();
            let message = diagnostic.full_message();
            format!("{} {message} at {places:?}", diagnostic.code.id)
        });
        shown.collect::<Vec<String>>()
    };
    let mut edits = 0;
    for program in test_programs::all() {
        if program.sources.len() < 2 {
            continue;
        }
        let folder = projects.join(&program.name);
        program.write_project(&folder);
        let project = project::find(&folder, &libraries).unwrap().unwrap();
        let first = project::load(&project, &none, project::Load::Fresh);
        for (file, _) in &program.sources {
            let path = project::canonical_path(&folder.join("src").join(file)).unwrap();
            let Some(module) = first.module_of(&path) else {
                continue; // a file no module loads
            };
            let tree = &module.ast;
            let text = &tree.file.text;
            let mut deleted: Vec<Span> = Vec::new();
            for declaration in tree.declarations() {
                deleted.push(tree.decls.span(declaration));
                let ast::Decl::Type(written) = tree.decls[declaration] else {
                    continue;
                };
                let lists = &tree.children.lists;
                if let ast::Type::Struct { fields } = tree.types[written.ty] {
                    let fields = lists.items(fields);
                    deleted.extend(fields.map(|field| tree.children.fields.span(field)));
                }
                if let ast::Type::Interface { methods } = tree.types[written.ty] {
                    let methods = lists.items(methods);
                    deleted.extend(methods.map(|method| tree.decls.span(method)));
                }
            }
            // A deleted field or method takes the `,` or `;` after it.
            let without = |span: Span| {
                let after = text[span.end as usize..].trim_start();
                let end = text.len() - after.len() + usize::from(after.starts_with([',', ';']));
                format!("{}{}", &text[..span.start as usize], &text[end..])
            };
            let mut texts: Vec<String> = deleted.into_iter().map(without).collect();
            texts.push(format!(
                "{text}\nfn AddedByTheTest() -> i32 {{\n    return 1;\n}}\n"
            ));
            for edited_text in texts {
                let open = HashMap::from([(path.clone(), edited_text)]);
                let edited = project::load(&project, &open, project::Load::Reuse(&first));
                let reused = compile(&edited, compile(&first, Results::reusable()));
                let fresh = compile(&edited, Results::reusable());
                let name = &program.name;
                assert_eq!(
                    shown(&edited, &reused),
                    shown(&edited, &fresh),
                    "{name}, an edit of {file}"
                );
                edits += 1;
            }
        }
    }
    _ = std::fs::remove_dir_all(&projects);
    assert!(edits > 100, "only {edits} edits");
    println!("{edits} edits");
}

/// An import hides a declaration of its name, so `lib::Thing` is the
/// import: when it names another module and the declaration stays, `main`
/// is checked again.
#[test]
fn a_name_read_through_an_import_follows_the_import() {
    let one = ("app:one", "fn Run() {}");
    let two = ("app:two", "fn Walk() {}");
    let lib = |text: &'static str| ("app:lib", text);
    let main = (
        "app:main",
        "import \"app:lib\";\nfn main() { lib::Thing::Run(); }",
    );
    let before = "import \"app:one\" as Thing;\nimport \"app:two\" as Other;\nfn Thing() {}";
    let (first, _) = recompile(&[one, two, lib(before), main], Results::reusable());
    // Loading reports the name taken twice; the check finds nothing.
    let taken = "`Thing` is already declared in this module";
    assert_eq!(
        messages(&load(&[one, two, lib(before), main]), &first),
        [taken]
    );
    // The same modules in the same order, so only the names changed.
    let after = "import \"app:one\" as Other;\nimport \"app:two\" as Thing;\nfn Thing() {}";
    let (second, _) = recompile(&[one, two, lib(after), main], first);
    assert_eq!(
        messages(&load(&[one, two, lib(after), main]), &second),
        [taken, "unknown name `Run` in module `Thing`"]
    );
}

/// A module reused after an import adds a module before it reports its
/// type parameters' errors once, as a fresh compile reports them.
#[test]
fn a_reused_module_after_an_added_one_reports_its_type_parameters_once() {
    let lib = ("app:lib", "struct Pair<bool> { first: bool }");
    let extra = ("app:extra", "fn Extra() {}");
    let main = |text: &'static str| ("app:main", text);
    let before = "import \"app:lib\";\nfn main() {}";
    let loaded = load(&[lib, main(before)]);
    let (first, _) = checked_modules(&loaded, Results::reusable());
    let taken = "`bool` is a type; a type parameter can't take its name";
    assert_eq!(messages(&loaded, &first), [taken]);
    let after = "import \"app:extra\";\nimport \"app:lib\";\nfn main() {}";
    let program = [extra, lib, main(after)];
    let (second, _) = checked_modules(&load_after(&program, project::Load::Reuse(&loaded)), first);
    let reused: Vec<String> = reused_files(&second);
    assert!(
        reused.iter().any(|path| path.ends_with("lib.peep")),
        "{reused:?}"
    );
    let (fresh, _) = recompile(&program, Results::reusable());
    assert_eq!(
        messages(
            &load_after(&program, project::Load::Reuse(&loaded)),
            &second
        ),
        messages(&load(&program), &fresh)
    );
}

#[test]
fn incremental_check_follows_remapped_packages() {
    let root = PathBuf::from("/peeper-build-test/remapping");
    let app = root.join("app");
    let first_dep = root.join("first");
    let second_dep = root.join("second");
    let main = app.join("main.peep");
    let open = HashMap::from([
        (
            main.clone(),
            "import \"dep:api\"; fn main() { api::Stay(); api::Run(); }",
        ),
        (first_dep.join("api.peep"), "fn Stay() {} fn Run() {}"),
        (second_dep.join("api.peep"), "fn Stay() {}"),
    ]);
    let mut project = project::Project {
        packages: HashMap::from([
            ("workspace".to_string(), app),
            ("dep".to_string(), first_dep.clone()),
        ]),
        entry: Some(main),
        root,
        name: "workspace".to_string(),
    };
    let compile = |program, previous| run(program, x86_64(), previous, false, None);
    let before = project::load(&project, &open, project::Load::Fresh);
    assert!(before.checkable);
    let first = compile(&before, Results::reusable());
    let shown = messages(&before, &first);
    assert!(shown.is_empty(), "{shown:?}");

    // `old:api` sorts before `workspace:main`, so it can still satisfy old reads.
    project.packages.insert("old".to_string(), first_dep);
    project.packages.insert("dep".to_string(), second_dep);
    let after = project::load(&project, &open, project::Load::Reuse(&before));
    assert!(after.checkable);
    let place = |id: ModuleId| after.order.iter().position(|&placed| placed == id);
    let old = (after.order.iter()).find(|id| after.modules[id.index()].path == "old:api");
    assert!(place(*old.unwrap()) < place(after.entry.unwrap()));
    let incremental = compile(&after, first);
    let fresh = compile(&after, Results::reusable());
    let shown = messages(&after, &fresh);
    assert_eq!(shown, ["unknown name `Run` in module `api`"]);
    assert_eq!(messages(&after, &incremental), shown);
}

#[test]
fn incremental_check_uses_a_new_prelude() {
    let main = ("app:main", "fn main() { Run(); }");
    let (first, _) = recompile(&[main], Results::reusable());
    assert_eq!(messages(&load(&[main]), &first), ["unknown name `Run`"]);
    let (second, _) = recompile(&[main, ("core:global", "fn Run() {}")], first);
    assert!(
        messages(&load(&[main, ("core:global", "fn Run() {}")]), &second).is_empty(),
        "{:?}",
        messages(&load(&[main, ("core:global", "fn Run() {}")]), &second)
    );
    let (third, _) = recompile(&[main], second);
    assert_eq!(messages(&load(&[main]), &third), ["unknown name `Run`"]);
}

/// The THIR text of each function of the one module `text`, in order, and
/// what the compile reported. The bodies name no function.
fn checked_bodies(text: &str) -> (Vec<String>, Vec<String>) {
    let program = load(&[("app:main", text)]);
    let main = program.entry.expect("`app:main` is the entry module");
    let mut bodies = Vec::new();
    let results = run(
        &program,
        x86_64(),
        Results::reusable(),
        false,
        Some(Output::WithThir(&mut |checked| {
            if checked.module == main
                && let Some(thir) = checked.thir
            {
                let unnamed = |_| -> &str { unreachable!("the bodies name no function") };
                bodies.push(thir.text(checked.types, unnamed));
            }
        })),
    );
    (bodies, messages(&program, &results))
}

/// A constant indexed by a constant reads the value the run gives, with
/// no temporary.
#[test]
fn a_constant_index_reads_a_value_without_a_temporary() {
    let (bodies, reported) =
        checked_bodies("fn f() { const a: [2]i32 = [1, 2]; const last = a[1]; let kept = last; }");
    assert!(reported.is_empty(), "{reported:?}");
    assert_eq!(bodies, ["    let kept.0 = 2:i32\n"]);
}

/// A C string a compile-time run gives back is its text, read up to the
/// zero byte that ends it, as C reads it.
#[test]
fn a_run_gives_back_a_c_string_without_its_end() {
    let (bodies, reported) = checked_bodies(
        "fn hello() -> &cstr { return c\"hello\"; }
         fn g() {
             const Greeting = hello();
             let greeting = Greeting;
         }",
    );
    assert!(reported.is_empty(), "{reported:?}");
    assert_eq!(bodies[1], "    let greeting.0 = c\"hello\"\n");
}

/// A function that another module's constant runs is built once, by its
/// own module, so what its body has wrong is reported once.
#[test]
fn a_function_another_module_runs_reports_once() {
    let found = diagnostics(&[
        (
            "app:lib",
            "fn F() -> usize { return 1; let unreached = 2; }",
        ),
        (
            "app:main",
            "import \"app:lib\";
             const N: usize = lib::F();
             fn main() {}",
        ),
    ]);
    let unreachable = (found.iter()).filter(|(_, message, _)| message == "unreachable code");
    assert_eq!(unreachable.count(), 1, "{found:?}");
}

/// The MIR text and the MIR of `main` of the one module `text`, which must
/// compile without errors.
fn main_mir(text: &str) -> (String, std::sync::Arc<mir::Body>) {
    let program = load(&[("app:main", text)]);
    let mut main = None;
    let results = run(
        &program,
        x86_64(),
        Results::reusable(),
        false,
        Some(Output::Mir(&mut |checked| {
            let path = model::program::declared_path(&program.modules, checked.function.definition);
            if path == "main" {
                main = checked.mir;
            }
        })),
    );
    assert!(
        messages(&program, &results).is_empty(),
        "{:?}",
        messages(&program, &results)
    );
    let mir = main.expect("`main` lowers");
    let name_of = |function: ids::DeclarationCopy| {
        model::program::declared_path(&program.modules, function.definition)
    };
    (mir.text(name_of), mir)
}

#[test]
fn a_const_call_result_field_does_not_move_from_an_enclosing_slot() {
    let (text, _) = main_mir(include_str!(
        "../../../../test_programs/constants/run_const_call_result_field.peep"
    ));
    assert!(text.contains("return 37"), "{text}");
}

#[test]
fn repeated_constant_places_share_their_data() {
    let (text, mir) = main_mir(
        r#"const Four: &i32 = &4;
           const Rows: &[]i32 = &[1, 2];
           const Limit = 7;
           const Word = "word";
           fn read(x: &i32) -> i32 { return x.*; }
           fn size(x: &&str) -> usize { return x.*.len; }
           fn main() {
               let total = Four.* + Four.* + Rows[0] + Rows[1] + read(&Limit) + read(&Limit);
               let count = size(&Word) + size(&Word);
           }"#,
    );
    // Four, Rows and Word each have a place and what it points to. Limit has one place.
    assert_eq!(mir.globals.len(), 7, "{text}");
}

#[test]
fn a_constant_projection_reads_only_the_selected_value() {
    let (text, mir) = main_mir(
        "struct Point { x: i32, y: i32 }
         const Points: [2]Point = [.{ x = 1, y = 2 }, .{ x = 37, y = 4 }];
         fn main() -> i32 { return Points[1].x; }",
    );
    assert_eq!(mir.slots.len(), 0, "{text}");
    assert!(
        text.contains("global 0 = data \"%\\x00\\x00\\x00\"\n"),
        "{text}"
    );
}

/// A function of a reused module that an edited module's constant runs is
/// checked again for the run, and finds what its module's kept results
/// already hold: each compile after an edit reports as a fresh one does.
#[test]
fn a_reused_function_run_by_an_edited_module_reports_once() {
    let lib = (
        "app:lib",
        "fn F() -> usize { return 1; let unreached = 2; }
         fn G() -> u8 { let x: u8 = 300; return 1; }
         fn Add<T>(value: T) -> T { return value + 1; }
         fn H() -> usize { let b = Add(true); return 2; }
         fn P() -> usize { const Q: usize = F(); return Q; }",
    );
    let runs = "import \"app:lib\";
        const N: usize = lib::F();
        const M: u8 = lib::G();
        const K: usize = lib::H();
        const R: usize = lib::P();";
    let edits = [
        format!("{runs}\nfn main() {{}}"),
        format!("{runs}\nfn main() {{ let a = 1; }}"),
        format!("{runs}\nfn main() {{ let b = 2; }}"),
    ];
    let mut previous = Results::reusable();
    for (index, main) in edits.into_iter().enumerate() {
        let main = ("app:main", main.as_str());
        let (results, checked) = recompile(&[lib, main], previous);
        let expected: &[&str] = if index == 0 {
            &["app:lib", "app:main"]
        } else {
            &["app:main"]
        };
        assert_eq!(checked, expected);
        let (fresh, _) = recompile(&[lib, main], Results::reusable());
        assert_eq!(
            messages(&load(&[lib, main]), &results),
            messages(&load(&[lib, main]), &fresh),
            "after edit {index}"
        );
        previous = results;
    }
}

/// A tuple's size follows a part whose type changes kind.
#[test]
fn a_tuple_size_follows_a_kind_change() {
    let text = |declared: &str| {
        format!(
            "{declared}\nconst N = size_of((I, i32));\nconst D = 1u64 / (N - 24);\nfn main() {{}}"
        )
    };
    let interface = text("iface I { fn f(&self), }");
    assert_edits_match_fresh(&text("type I i32;"), &interface);
    assert_edits_match_fresh(&text("struct I { x: i32, }"), &interface);
}

/// An edit of `S` from `i32` to `i64` and back lays out again each type
/// made from it, however the declarations are ordered, and with a compile
/// in between where `S` is broken: what the compile after the edit reports
/// is what a fresh compile does. `N % size` is zero for the wider `S` only,
/// so a stale size hides the division by zero or keeps it.
#[test]
fn an_edit_of_a_type_checks_again_what_is_laid_out_from_it() {
    let core = (
        "core:global",
        "#[builtin]\nfn size_of<T>(T: type) -> usize;",
    );
    let shapes = [
        ("struct S { x: W }\nstruct T { s: S }", "T", 8),
        ("struct T { s: S }\nstruct S { x: W }", "T", 8),
        (
            "struct S { x: W }\nstruct U { s: S }\nstruct T { u: U }",
            "T",
            8,
        ),
        ("struct S { x: W }\nenum E { A: S, B: u8 }", "E", 16),
        ("enum E { A: S, B: u8 }\nstruct S { x: W }", "E", 16),
        (
            "struct S { x: W }\nenum Opt<V> { A: V, B: u8 }",
            "Opt<S>",
            16,
        ),
        (
            "enum Opt<V> { A: V, B: u8 }\nstruct S { x: W }",
            "Opt<S>",
            16,
        ),
        ("type S W;", "(S, u8)", 16),
        ("type S [2]A;\nstruct A { x: W }", "(S, u8)", 24),
        ("type S W;\ntype Cell<T> [2]T;", "(Cell<S>, u8)", 24),
        ("struct S { x: W }", "(S, u8)", 16),
        ("struct S { x: W }", "?S", 16),
        ("struct S { x: W }", "[2](S, u8)", 32),
        ("struct S { x: W }\ntype A = S;", "(A, u8)", 16),
        ("struct S { x: W }\nstruct T { p: (S, u8) }", "T", 16),
        ("struct S { x: W }\nenum E { A: ?S }", "E", 24),
        ("struct S { x: W }", "([2]S, u8)", 24),
        ("struct S { x: W }", "?[2]S", 24),
        ("struct S { x: W }", "([2][2]S, u8)", 40),
        ("struct S { x: W }\nstruct T { p: ([2]S, u8) }", "T", 24),
    ];
    for (declarations, held, size) in shapes {
        let text = |width: &str| {
            format!(
                "{}\ntype Held = {held};\nconst N: usize = size_of(Held);\nconst C: usize = 10 / (N % {size});\nfn main() {{}}",
                declarations.replace('W', width)
            )
        };
        let edits = [
            ["i32", "i64"].as_slice(),
            &["i64", "i32"],
            &["i32", "Missing", "i64"],
            &["i64", "Missing", "i32"],
        ];
        for widths in edits {
            let mut results = Results::reusable();
            for width in widths {
                let text = text(width);
                (results, _) = recompile(&[core, ("app:main", &text)], results);
            }
            let to = widths[widths.len() - 1];
            let after = text(to);
            let (fresh, _) = recompile(&[core, ("app:main", &after)], Results::reusable());
            let program = load(&[core, ("app:main", &after)]);
            let expected = messages(&program, &fresh);
            assert_eq!(expected.is_empty(), to == "i32", "{after}");
            assert_eq!(messages(&program, &results), expected, "{widths:?} {after}");
        }
    }
}

/// An edit that turns a struct's field into a reference, its size kept,
/// reaches the loans counted in an enum or optional laid out from it: a
/// result marked `in` must hold one.
#[test]
fn an_edit_of_what_a_struct_holds_reaches_the_enums_laid_out_from_it() {
    let shapes = [
        "struct S { x: W }\nenum E { A: S, B: u8 }",
        "enum E { A: S, B: u8 }\nstruct S { x: W }",
        "struct S { x: W }\nenum G { A: S }\nenum E { A: G, B: u8 }",
        "struct S { x: W }\ntype E = ?S;",
        "struct S { x: W }\nenum E { A: [2]S }",
        "struct S { x: W }\nenum O<V> { A: V, B: u8 }\ntype E = O<S>;",
    ];
    for shape in shapes {
        let text = |field: &str| {
            format!(
                "{}\nfn F(a: &i32) -> E in a {{ panic \"never\"; }}\nfn main() {{}}",
                shape.replace('W', field)
            )
        };
        let edits = [
            ["i64", "&i32"].as_slice(),
            &["&i32", "i64"],
            &["i64", "Missing", "&i32"],
            &["&i32", "Missing", "i64"],
        ];
        for fields in edits {
            let mut results = Results::reusable();
            for field in fields {
                let text = text(field);
                (results, _) = recompile(&[("app:main", &text)], results);
            }
            let to = fields[fields.len() - 1];
            let after = text(to);
            let (fresh, _) = recompile(&[("app:main", &after)], Results::reusable());
            let program = load(&[("app:main", &after)]);
            let expected = messages(&program, &fresh);
            assert_eq!(expected.is_empty(), to == "&i32", "{after}");
            assert_eq!(messages(&program, &results), expected, "{fields:?} {after}");
        }
    }
}

/// A struct whose type is given, not written, as a payload's literal is,
/// reads its fields: deleting one checks again the constant that names it,
/// and the function that reads it, which a kept constant would reach past
/// the struct's end. The enum's larger payload keeps its layout the same,
/// so only the struct's own face tells.
#[test]
fn a_field_deleted_from_a_struct_given_by_its_place_checks_its_uses_again() {
    let shape = |fields: &str| {
        format!(
            "struct Size {{ {fields} }}\nenum Shape {{ Empty, Box: Size, Wide: [4]i64 }}\nconst Square: Shape = Shape::Box::{{ width = 2, height = 3 }};\nfn Area(s: Shape) -> i32 {{\n    match s {{\n        Shape::Box::(size) => {{\n            return size.width * size.height;\n        }}\n        Shape::Empty => {{\n            return 0;\n        }}\n        Shape::Wide::(_) => {{\n            return 0;\n        }}\n    }}\n}}\nconst SquareArea: i32 = Area(Square);\nfn main() {{}}"
        )
    };
    let before = shape("width: i32, height: i32");
    let after = shape("width: i32");
    let (first, _) = recompile(&[("app:main", &before)], Results::reusable());
    let (second, _) = recompile(&[("app:main", &after)], first);
    let (fresh, _) = recompile(&[("app:main", &after)], Results::reusable());
    let program = load(&[("app:main", &after)]);
    let expected = messages(&program, &fresh);
    assert_eq!(
        expected,
        [
            "`Size` has no field `height`",
            "`Size` has no field `height`"
        ]
    );
    assert_eq!(messages(&program, &second), expected);
}

// Known bugs found by the architecture review. Each test states the right
// behavior and is ignored until the step that fixes its cause; run them with
// `cargo test -p compile -- --ignored`.

/// The messages of a first compile of `text` as the module `app:main`.
fn messages_of(text: &str) -> Vec<String> {
    messages_on(&load(&[("app:main", text)]), "x86_64-linux")
}

/// Asserts that a compile of `after` kept from one of `before`, and of
/// `before` kept from one of `after`, each loaded as the editor loads an
/// edit, report what a fresh compile reports. The prelude declares
/// `size_of`.
fn assert_edits_match_fresh(before: &str, after: &str) {
    let prelude = ("core:global", "#[builtin] fn size_of<T>(T: type) -> usize;");
    for (from, to) in [(before, after), (after, before)] {
        let first = load(&[prelude, ("app:main", from)]);
        let (kept, _) = checked_modules(&first, Results::reusable());
        let edited = load_after(&[prelude, ("app:main", to)], project::Load::Reuse(&first));
        let (second, _) = checked_modules(&edited, kept);
        let unedited = load(&[prelude, ("app:main", to)]);
        let (fresh, _) = checked_modules(&unedited, Results::reusable());
        assert_eq!(
            messages(&edited, &second),
            messages(&unedited, &fresh),
            "{from}\n->\n{to}"
        );
    }
}

/// An open struct in an array moves as the closed one does: a loop and a
/// spread refuse to move an element out, destructuring takes them apart.
#[test]
fn an_open_struct_in_an_array_moves_as_a_closed_one() {
    let boxed = "struct Box<T> { x: T, }\n";
    let cases = [
        (
            "fn Walk<T>(xs: [1]Box<T>) {\n    for x in xs {}\n}",
            vec!["cannot move an element out of its array"],
        ),
        (
            "fn Take<T>(xs: [2]Box<T>) {\n    let [a, b] = xs;\n}",
            vec![],
        ),
        (
            "fn Spread<T>(xs: &[]Box<T>) {\n    let ys: [2]Box<T> = [xs...];\n}",
            vec!["cannot move an element out of a slice"],
        ),
    ];
    for (function, expected) in cases {
        let text = format!("{boxed}{function}\nfn main() {{}}");
        assert_eq!(messages_of(&text), expected, "{text}");
    }
}

/// A mutable slice spreads the same from a field as from a variable.
#[test]
fn a_mutable_slice_field_spreads_as_a_variable_does() {
    let text = "struct S {\n    xs: &mut []i32,\n}\nfn f(s: S) {\n    let a: [1]i32 = [s.xs...];\n}\nfn main() {}";
    assert_eq!(messages_of(text), Vec::<String>::new());
}

/// What a constant reads after a statement that leaves never runs, so it
/// needs no value known at compile time, in a generic function as in any;
/// a read that runs still does.
#[test]
fn a_constant_does_not_read_what_runs_after_break() {
    let constant = |block: &str| {
        format!(
            "fn Example<T>(seen: bool) -> usize {{\n    const K: usize = {{\n        {block}\n        size_of(T)\n    }};\n    return K;\n}}\nfn main() {{\n    Example::<u16>(true);\n}}"
        )
    };
    let prelude = ("core:global", "#[builtin] fn size_of<T>(T: type) -> usize;");
    let messages = |text: &str| -> Vec<String> {
        let found = diagnostics(&[prelude, ("app:main", text)]);
        found.into_iter().map(|(_, message, _)| message).collect()
    };
    let after = constant("for {\n            break;\n            let copy = seen;\n        }");
    assert_eq!(messages(&after), Vec::<String>::new(), "{after}");
    let before = constant("for {\n            let copy = seen;\n            break;\n        }");
    assert_eq!(
        messages(&before),
        ["the value of a constant must be known at compile time"],
        "{before}"
    );
}

#[test]
fn a_discarded_sum_in_an_open_constant_needs_no_runtime_values() {
    let source = "fn Example<T>(x: T, y: i32) {
        const K = { x; y + x; 1 + ((y as T) as i32); x + y; 7 };
    }
    fn main() { Example(1, 2); }";
    assert_eq!(messages_of(source), Vec::<String>::new());
    let used = source.replace("x + y; 7", "x + y");
    assert_eq!(
        messages_of(&used),
        ["the value of a constant must be known at compile time"]
    );
}

#[test]
fn discarded_logical_operators_still_choose_which_operands_to_read() {
    let source = "fn Example<T>(const a: T, const b: T, y: bool) {
        const K = { a && { let c = y; c }; b || { let c = y; c }; 7 };
    }
    fn main() { Example(false, true, false); }";
    assert_eq!(messages_of(source), Vec::<String>::new());
    for required in [
        "fn Example<T>(x: T, y: T) { const K = { x && y; 7 }; } fn main() {}",
        "fn Example(x: bool) { const K = { !x; 7 }; } fn main() {}",
        "fn Example<T>(x: T) { const K = { x; !x; 7 }; } fn main() {}",
    ] {
        assert_eq!(
            messages_of(required),
            ["the value of a constant must be known at compile time"],
            "{required}"
        );
    }
}

/// Every borrow of an interface the language makes is an interface
/// reference, as `&t.0` is: through `orelse` and through each pattern
/// that binds by reference, so a method is called through it.
#[test]
fn every_borrow_of_an_interface_is_an_interface_reference() {
    let interface = "iface I { fn m(&self), }\nstruct H { i: I, }\nenum E { A: I, B }\n";
    for function in [
        "fn f(v: &?I, fb: &I) -> &I in (v, fb) {\n    return v orelse fb;\n}",
        "fn f(t: &(I, i32)) {\n    let (a, b) = t;\n    let i: &I = a;\n    a.m();\n}",
        "fn f(h: &H) {\n    let .{ i } = h;\n    i.m();\n}",
        "fn f(e: &E) {\n    match e {\n        E::A::(i) => i.m(),\n        E::B => {}\n    }\n}",
        "fn f(o: &?I) {\n    match o {\n        ?i => i.m(),\n        none => {}\n    }\n}",
    ] {
        let text = format!("{interface}{function}\nfn main() {{}}");
        assert_eq!(messages_of(&text), Vec::<String>::new(), "{text}");
    }
}

/// A generic interface can be named, but using its methods is unsupported.
#[test]
fn an_open_generic_interface_reports_unsupported_uses() {
    let interface = "iface I<T> { fn m(&self), }\nstruct S {}\nfn S::m(&self) {}\n";
    for function in [
        "fn f<T>(p: &(I<T>, i32)) {\n    let x = &p.0;\n    x.m();\n}",
        "fn f<T>(p: &(I<T>, i32)) {\n    let (x, _) = p;\n    x.m();\n}",
        "fn f<T>(s: &S) {\n    let x: &I<T> = s;\n}",
        "fn f<T>(p: &?I<T>) {\n    let x = p orelse return;\n    x.m();\n}",
    ] {
        let text = format!("{interface}{function}\nfn main() {{}}");
        assert_eq!(
            messages_of(&text),
            ["generic interface types are not supported"],
            "{text}"
        );
    }
}

/// The optional needs its array element's layout before the call can use it.
#[test]
fn a_generic_call_checks_its_closed_parameter_before_layout() {
    let text = "enum Choice<T> { Value: T, Empty }
fn Take<A, B>(x: ?[1]Choice<A>) {}
fn F<U>() { Take::<i32, U>(none); }
fn main() {}";
    assert_eq!(messages_of(text), Vec::<String>::new());
}

#[test]
fn a_generic_call_checks_the_expected_type_of_a_const_argument() {
    let text = "struct Box<T> { value: T }
fn Take<A>(const x: ?[1]Box<A>) {}
fn main() { Take::<i32>(none); }";
    assert_eq!(
        messages_of(text),
        ["aggregate values as `const` arguments are not supported"]
    );
}

/// A type made closed by a generic call is checked as the written type is.
#[test]
fn a_type_closed_by_a_generic_call_is_checked_as_written() {
    let text = "fn Pair<A, B>(b: B) -> [4097]A {\n    for {}\n}\nfn f<T>(v: T) {\n    let xs = Pair::<&i32, T>(v);\n}\nfn main() {}";
    assert_eq!(
        messages_of(text),
        ["`[4097]&i32` holds more than 4096 references and slices"]
    );
}

/// An array of `T` is no integer and no enum, whatever `T` is.
#[test]
fn an_open_array_is_refused_where_every_array_is() {
    let cases = [
        (
            "fn f<T>(r: range[[2]T]) {}",
            "a range's values must be integers, found `[2]T`",
        ),
        (
            "enum E { A, B }\nfn f<T>(x: [2]T) { if x is E::A {} }",
            "`is` takes an enum value, found `[2]T`",
        ),
    ];
    for (declarations, expected) in cases {
        let text = format!("{declarations}\nfn main() {{}}");
        assert_eq!(messages_of(&text), [expected], "{text}");
    }
}

/// An alias names the same type, so it makes the same copy.
#[test]
fn an_alias_argument_makes_the_same_copy() {
    let text = "type Meters = i32;\nfn F<T>(x: T) {}\nfn main() {\n    F::<Meters>(1);\n    F::<i32>(1);\n}";
    let program = load(&[("app:main", text)]);
    let mut copies = 0;
    let results = run(
        &program,
        x86_64(),
        Results::default(),
        false,
        Some(Output::Mir(&mut |checked| {
            copies += usize::from(checked.function.arguments != ConstArguments::NONE);
        })),
    );
    assert_eq!(messages(&program, &results), Vec::<String>::new());
    assert_eq!(copies, 1);
}

#[test]
fn swapping_type_arguments_rechecks_an_imported_call() {
    let first = ("app:lib", "fn Take<T, U>(T: type, U: type, x: T) {}");
    let swapped = ("app:lib", "fn Take<T, U>(U: type, T: type, x: T) {}");
    let main = (
        "app:main",
        "import \"app:lib\"; fn main() { lib::Take(i32, bool, 1); }",
    );
    let errors = messages_kept_as_fresh(&[&[first, main], &[swapped, main], &[first, main]]);
    assert!(errors[0].is_empty());
    assert_eq!(
        errors[1],
        ["mismatched types: expected `bool`, found `i32`"]
    );
    assert!(errors[2].is_empty());
}

#[test]
fn a_raw_pointer_reports_the_current_kind_of_its_target() {
    let number = ("app:main", "type Ptr *N; type N i32; fn main() {}");
    let interface = (
        "app:main",
        "type Ptr *N; iface N { fn F(&self), } fn main() {}",
    );
    let errors = messages_kept_as_fresh(&[&[number], &[interface], &[number]]);
    assert!(errors[0].is_empty());
    assert_eq!(
        errors[1],
        ["raw pointers to owned interfaces are not supported"]
    );
    assert!(errors[2].is_empty());
}

#[test]
fn a_pointer_uses_the_current_fields_on_first_access() {
    let read = "struct Row { a: i32 } fn Read(p: *Box<Row>) { unsafe let x = p.a; } fn main() {}";
    let row = format!("type Box<T> T; {read}");
    let array = format!("type Box<T> [2]T; {read}");
    let good = [("app:main", row.as_str())];
    let bad = [("app:main", array.as_str())];
    let errors = messages_kept_as_fresh(&[&good, &bad, &good]);
    assert!(errors[0].is_empty(), "{:?}", errors[0]);
    assert_eq!(errors[1], ["`Box<Row>` has no field `a`"]);
    assert!(errors[2].is_empty(), "{:?}", errors[2]);
}

#[test]
fn a_type_argument_can_point_back_to_its_owner() {
    let with = |target: &str| {
        format!(
            "struct Node<T> {{ next: *T }} type List Node<Tail>; type Tail {target}; iface I {{ fn F(&self), }} fn main() {{}}"
        )
    };
    let list = with("List");
    let bad = with("I");
    let good = ("app:main", list.as_str());
    let owned = ("app:main", bad.as_str());
    let errors = messages_kept_as_fresh(&[&[good], &[owned], &[good]]);
    assert!(errors[0].is_empty(), "{:?}", errors[0]);
    assert_eq!(
        errors[1],
        ["owned interfaces as type arguments are not supported"]
    );
    assert!(errors[2].is_empty());
}

#[test]
fn a_new_use_reads_the_original_distinct_target() {
    let used =
        include_str!("../../../../test_programs/types/negative_generic_distinct_argument.peep");
    let source = used.replace("p: *Box<N<i32>>", "");
    let number = used.replace("Base<T> I;", "Base<T> i32;");
    let record = used.replace("iface I { fn F(&self) }", "struct I {}");
    let initial = [("app:main", source.as_str())];
    let bad = [("app:main", used)];
    for valid in [&number, &record] {
        let good = [("app:main", valid.as_str())];
        let errors = messages_kept_as_fresh(&[&initial, &bad, &good, &bad, &initial]);
        assert!(errors[0].is_empty());
        assert_eq!(
            errors[1],
            ["owned interfaces as type arguments are not supported"]
        );
        assert!(errors[2].is_empty());
        assert_eq!(errors[3], errors[1]);
        assert!(errors[4].is_empty());
    }
}

#[test]
fn editing_a_body_reuses_its_signature_with_nested_distinct_types() {
    let source = "type Base<T> i32;
type Number<T> Base<T>;
fn Read<T>(xs: [1]Number<T>) {}
fn main() {}";
    let first = load(&[("app:main", source)]);
    let (results, _) = checked_modules(&first, Results::reusable());
    let read = source.replace("Number<T>) {}", "Number<T>) { for x in xs {} }");
    let edited = load_after(&[("app:main", &read)], project::Load::Reuse(&first));
    let (results, _) = checked_modules(&edited, results);
    assert!(messages(&edited, &results).is_empty());
    // Only the signature of Read could be reused. Its body changed.
    assert!(results.reused().any(|id| {
        let file = &edited.modules[id.module.index()].ast.file;
        model::program::entry(&edited.modules, id).name.text(file) == "Read"
    }));
}

#[test]
fn a_kept_signature_preserves_its_open_distinct_types() {
    let empty = "type N<T> i32;
fn Read<T>(xs: [1]N<T>) {}
fn main() {}";
    let read = empty.replace("N<T>) {}", "N<T>) { for x in xs {} }");
    let moved = read.replace("type N<T> i32;", "struct N<T> { value: T }");
    let initial = [("app:main", empty)];
    let good = [("app:main", read.as_str())];
    let bad = [("app:main", moved.as_str())];
    let found = messages_kept_as_fresh(&[&initial, &good, &bad, &good, &initial, &good]);
    assert_eq!(found[2], ["cannot move an element out of its array"]);
    for step in [0, 1, 3, 4, 5] {
        assert!(found[step].is_empty(), "{found:?}");
    }
}

#[test]
fn a_distinct_type_reads_its_underlying_declaration() {
    let text = "type Base u8; type Id Base; fn main() { let id = 200 as Id; }";
    let signed = text.replace("u8", "i8");
    let unsigned = [("app:main", text)];
    let found = messages_kept_as_fresh(&[&unsigned, &[("app:main", &signed)], &unsigned]);
    assert!(found[0].is_empty());
    assert_eq!(found[1], ["literal `200` does not fit `i8`"]);
    assert!(found[2].is_empty());
}

#[test]
fn a_distinct_type_edit_rechecks_its_importers() {
    let alias = ("app:lib", "type Id = u8;");
    let byte = ("app:lib", "type Id u8;");
    let signed = ("app:lib", "type Id i8;");
    let main = (
        "app:main",
        "import \"app:lib\"; fn Take(id: lib::Id) {} fn main() { Take(200); }",
    );
    let results = messages_kept_as_fresh(&[
        &[alias, main],
        &[byte, main],
        &[signed, main],
        &[byte, main],
        &[alias, main],
    ]);
    assert!(results[0].is_empty());
    assert_eq!(results[1], ["mismatched types: expected `Id`, found `u8`"]);
    assert_eq!(results[2], ["literal `200` does not fit `i8`"]);
    assert_eq!(results[3], results[1]);
    assert!(results[4].is_empty());
}

#[test]
fn an_imported_alias_edit_splits_and_rejoins_a_shared_copy() {
    let lib = ("app:lib", "type Meters = i32;");
    let changed = ("app:lib", "type Meters = u32;");
    let text = "import \"app:lib\";
fn F<T>(x: T) { let bad: bool = x; }
fn main() { F::<lib::Meters>(1); F::<i32>(1); }";
    let both = ("app:main", text);
    let only_second = text.replace("F::<lib::Meters>(1); ", "");
    let errors = messages_kept_as_fresh(&[
        &[lib, both],
        &[changed, both],
        &[lib, both],
        &[lib, ("app:main", &only_second)],
        &[changed, ("app:main", &only_second)],
    ]);
    assert_eq!(
        errors.iter().map(Vec::len).collect::<Vec<_>>(),
        [1, 2, 1, 1, 1]
    );
}

#[test]
fn an_imported_alias_keeps_its_name_when_its_nested_type_changes() {
    let lib = (
        "app:lib",
        "struct Box<T> { value: T }\ntype Parcel = Box<Box<i32>>;",
    );
    let changed = lib.1.replace("i32", "u32");
    let main = (
        "app:main",
        "import \"app:lib\";\nfn Take(x: lib::Parcel) {}\nfn main() { Take(true); }",
    );
    let errors =
        messages_kept_as_fresh(&[&[lib, main], &[("app:lib", &changed), main], &[lib, main]]);
    let expected = ["i32", "u32", "i32"].map(|ty| {
        [format!(
            "mismatched types: expected `Parcel (aka Box<Box<{ty}>>)`, found `bool`"
        )]
    });
    assert_eq!(errors, expected);
}

/// An empty array of references holds no reference, inside a tuple or
/// not, so a result of one cannot borrow (`Types::holders_in`).
#[test]
fn an_empty_array_of_references_holds_no_loan() {
    for text in [
        "fn f(r: &i32) -> [0]&i32 in (r) {\n    return [];\n}\nfn main() {}",
        "fn f(r: &i32) -> ([0]&i32,) in (r) {\n    return ([],);\n}\nfn main() {}",
    ] {
        assert_eq!(
            messages_of(text),
            ["`in` needs a reference or slice result"],
            "{text}"
        );
    }
}

/// A pointer to a local returned in a tuple is refused whatever the
/// tuple's other part holds.
#[test]
fn a_returned_pointer_to_a_local_is_refused_next_to_a_reference() {
    let text = "fn f(r: &i32) -> (*i32, &i32) in (r) {\n    let mut x = 1;\n    let p = @x;\n    return (p, r);\n}\nfn main() {}";
    assert_eq!(
        messages_of(text),
        ["returns a pointer to `x`, which is gone once the function returns"]
    );
}

/// Parentheses group without changing what they hold, however deep.
#[test]
fn a_grouped_tuple_is_the_tuple() {
    let hint = "write `return` to make the function result explicit";
    let no_result = "this function has no result, so its body cannot end in a `(i32, i32)`";
    for (written, message) in [
        ("fn f() -> (i32, i32) { (1, 2) }", hint),
        ("fn f() -> (i32, i32) { ((1, 2)) }", hint),
        ("fn f() -> (i32, i32) { (((1, 2))) }", hint),
        ("fn f() { (1, 2) }", no_result),
        ("fn f() { ((1, 2)) }", no_result),
    ] {
        assert_eq!(
            messages_of(&format!("{written}\nfn main() {{}}")),
            [message],
            "{written}"
        );
    }
    for pattern in ["((a, ..., ...))", "(((a, ..., ...)))"] {
        assert_eq!(
            messages_of(&format!(
                "fn main() {{ let x = (1, 2, 3); let {pattern} = x; }}"
            )),
            ["one `...` stands for all the parts left out"],
            "{pattern}"
        );
    }
}

/// `>=` or `>>` after type arguments closes them, however deep.
#[test]
fn type_arguments_close_before_an_equals_sign() {
    let text = "struct S<T> { x: T, }\n\
                fn f(a: S<i32>, b: S<S<i32>>, c: S<S<S<i32>>>) {\n\
                let x: S<i32>=a;\n\
                let y: S<S<i32>>=b;\n\
                let z: S<S<S<i32>>>=c;\n\
                }\n\
                fn main() {}";
    assert_eq!(messages_of(text), Vec::<String>::new());
}

/// A number takes the same type suffixes in every base, after one `_` or
/// none, and a wrong one is reported once.
#[test]
fn a_decimal_number_takes_every_suffix_a_hex_number_takes() {
    assert_eq!(
        messages_of(
            "fn main() {\n    let a = 0x1usize;\n    let b = 1usize;\n    let c = 1_isize;\n    let d = 0x1_usize;\n}"
        ),
        Vec::<String>::new()
    );
    assert_eq!(
        messages_of("fn main() {\n    let a = 1f;\n}"),
        ["unsupported numeric literal suffix `f`"]
    );
}

/// A place in parentheses is the place, for every kind of place and
/// assignment; one that cannot be set is refused as without them.
#[test]
fn a_grouped_place_can_be_assigned() {
    assert_eq!(
        messages_of(
            "struct P { x: i32, }\n\
             fn main() {\n\
             let mut x = 1;\n\
             (x) = 3;\n\
             ((x)) += 1;\n\
             let mut p = P::{ x = 1 };\n\
             (p.x) = 2;\n\
             let mut a = [1, 2];\n\
             (a[0]) = 2;\n\
             }"
        ),
        Vec::<String>::new()
    );
    let refused = messages_of("fn main() {\n    let y = 1;\n    y = 2;\n}");
    assert_eq!(refused.len(), 1, "{refused:?}");
    assert_eq!(
        messages_of("fn main() {\n    let y = 1;\n    (y) = 2;\n}"),
        refused
    );
}

/// A declaration with a member declared twice is invalid, whatever its
/// kind, so its uses report nothing more: each use here reports an error
/// when its type is valid.
#[test]
fn a_member_declared_twice_makes_its_type_invalid() {
    for (declaration, used, name) in [
        (
            "struct Box<T> { x: T, x: T, }",
            "fn f() { let b = Box::<i32>::{ x = 1 }; }",
            "x",
        ),
        (
            "enum Box { X, X }",
            "fn f(b: Box) { match b { Box::X => {} } }",
            "X",
        ),
        (
            "iface Box { fn x(&self), fn x(&self) }",
            "fn f(b: &Box) { b.y(); }",
            "x",
        ),
    ] {
        let text = format!("{declaration}\n{used}\nfn main() {{}}");
        assert_eq!(
            messages_of(&text),
            [format!("`{name}` is already declared in this type")],
            "{text}"
        );
    }
}

/// Every conversion to an interface reads the implementing method.
#[test]
fn an_implementing_method_edit_reaches_every_conversion() {
    let text = |result: &str| {
        format!(
            "iface I {{ fn m(&self) -> i32, }}\nstruct S {{ x: i32, }}\nfn S::m(&self) {result}\nfn a(s: &S) -> i32 {{ let i: &I = s; return i.m(); }}\nfn b(s: &S) -> i32 {{ let i: &I = s; return i.m(); }}\nfn main() {{}}"
        )
    };
    assert_edits_match_fresh(
        &text("-> i32 { return self.x; }"),
        &text("-> bool { return true; }"),
    );
}

/// A copy no caller uses any more reports nothing.
#[test]
fn a_copy_without_callers_reports_nothing() {
    let calls = "fn first() { bad::<bool>(true); }\nfn second() { bad::<bool>(false); }\n";
    let text =
        |calls: &str| format!("fn bad<T>(x: T) -> T {{ return x + x; }}\n{calls}fn main() {{}}");
    assert_edits_match_fresh(&text(calls), &text(""));
}

/// A constant that runs a function reads what that function reads.
#[test]
fn a_constant_reads_what_its_function_reads() {
    let text = include_str!("../../../../test_programs/constants/run_dependent_constant.peep");
    let zero = text.replace("Input = 1", "Input = 0");
    let good = [("app:main", text)];
    let bad = [("app:main", zero.as_str())];
    let found = messages_kept_as_fresh(&[&good, &bad, &good]);
    assert!(found[0].is_empty());
    assert_eq!(found[1], ["division by zero"]);
    assert!(found[2].is_empty());
}

#[test]
fn call_origins_count_only_runtime_parameters() {
    let (_, main) = main_mir(
        "fn Pick<T>(T: type, a: &T, flip: bool, const first: bool, b: &T) -> &T in (a, b) {
            if flip == first { return a; }
            return b;
        }
        fn main() { let n = 1; Pick(i32, &n, false, true, &n); }",
    );
    let [call] = main.signatures.as_slice() else {
        panic!("main calls only Pick");
    };
    assert_eq!(call.parameters.len(), 3);
    assert_eq!(call.origins.as_ref(), [0, 2]);
}

#[test]
fn a_failed_operand_keeps_independent_stores() {
    let text = include_str!("../../../../test_programs/loans/negative_pending_operand.peep");
    let store = "{ MaybeStore(X == 0, out, other); 1 }";
    let original = format!("Sum({store}, 1 / X)");
    assert!(text.contains(&original));
    for expression in [
        original.clone(),
        format!("Sum(1 / X, {store})"),
        format!("[{store}, 1 / X][0]"),
        format!("[1 / X, {store}][1]"),
        format!("({store}, 1 / X).0"),
        format!("Pair::{{ a = {store}, b = 1 / X }}.a"),
        format!("{{ let mut a = [0, 1]; a[{store}] = 1 / X; 1 }}"),
        format!("{{ let mut a = [0, 1]; a[{store}] += 1 / X; 1 }}"),
        format!("{{ let mut a = [0, 1]; a[(1i32 / X) as usize] = {store}; 1 }}"),
        format!("[{store}, 4][(1i32 / X) as usize]"),
        format!("{{ let (k, _) = [({store}, 4)][(1i32 / X) as usize]; k }}"),
        format!("match [({store}, 4)][(1i32 / X) as usize] {{ (k, _) => k }}"),
        format!("{{ let unused = {store}..(1 / X); 1 }}"),
        format!("{{ let a: ?i32 = {store}; a }} orelse (1 / X)"),
    ] {
        let source = text.replace(&original, &expression) + "\nstruct Pair { a: i32, b: i32 }";
        let safe = source.replace("X == 0", "X != 0");
        let errors = messages_kept_as_fresh(&[
            &[("app:main", &safe)],
            &[("app:main", &source)],
            &[("app:main", &safe)],
        ]);
        assert_eq!(errors[0], ["division by zero"], "{expression}");
        assert_eq!(errors[1], [STORE_CHANGED], "{expression}");
        assert_eq!(errors[2], errors[0], "{expression}");
    }
    // An invalid condition cannot select the store.
    let conditional = text.replace(&original, &format!("if 1 / X == 0 {store} else {{ 2 }}"));
    let early = text.replace(&original, &format!("Sum({{ return 1; }}, {store})"));
    let late = text.replace(&original, &format!("Sum({store}, {{ return 1; }})"));
    let range = text.replace(&original, &format!("{{ let k = 0..1; [{store}, 2][k] }}"));
    let errors = messages_kept_as_fresh(&[
        &[("app:main", &conditional)],
        &[("app:main", &early)],
        &[("app:main", &late)],
        &[("app:main", &range)],
    ]);
    let never = "the `never` type does not produce a value";
    assert_eq!(errors[0], ["division by zero"]);
    assert_eq!(errors[1], [never]);
    assert_eq!(errors[2], [STORE_CHANGED, never]);
    assert_eq!(
        errors[3],
        [STORE_CHANGED, "range values as indexes are not supported"]
    );
}

#[test]
fn failed_return_values_keep_nested_stores_and_end_the_path() {
    let text = include_str!("../../../../test_programs/loans/negative_pending_calculation.peep");
    let around_store = |before: &str, after: &str| {
        text.replace("return D;", after)
            .replace("const D = 1 / X;", before)
    };
    let nested = around_store("return { { const D = 1 / X;", "D } };");
    let unreachable = around_store("return 1 / X;", "");
    let then = around_store("return if other.* == 0 {", "X } else { 1 / X };");
    let otherwise = around_store("let a = if other.* == 0 { 1 / X } else {", "X }; return X;");
    let left = around_store("return {", "1 } / X;");
    let right = around_store("return (1 / X) + {", "1 };");
    let condition = around_store(
        "return if other.* == 0 && {",
        "1 / X == 7 } { 1 } else { 2 };",
    );
    let found = messages_kept_as_fresh(&[
        &[("app:main", &nested)],
        &[("app:main", &unreachable)],
        &[("app:main", &then)],
        &[("app:main", &otherwise)],
        &[("app:main", &left)],
        &[("app:main", &right)],
        &[("app:main", &condition)],
    ]);
    assert_eq!(
        found,
        [
            [STORE_CHANGED],
            ["division by zero"],
            [STORE_CHANGED],
            [STORE_CHANGED],
            [STORE_CHANGED],
            [STORE_CHANGED],
            [STORE_CHANGED]
        ]
    );
}
