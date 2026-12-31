use ids::{ConstArguments, DeclarationCopy, DefId};
use model::semantic_types::Naming;
use model::thir::Body;
use tree::ast;

use crate::core::testing;

/// The THIR of every function body of `text`, as text, and the
/// diagnostics.
fn bodies(text: &str) -> (Vec<String>, Vec<testing::Reported>) {
    let ((bodies, declared), types, reported) = testing::with_checker(text, |checker, main| {
        let tree = &checker.modules[main.index()].ast;
        let declarations: Vec<_> = tree.declarations().collect();
        let declared = declarations.len();
        let mut bodies = Vec::new();
        for (index, declaration) in declarations.into_iter().enumerate() {
            let ast::Decl::Function(function) = tree.decls[declaration] else {
                continue;
            };
            let definition = DefId {
                module: main,
                index: index as u32,
            };
            let mut body = Body::default();
            let checked = checker.check_body(
                DeclarationCopy {
                    definition,
                    arguments: ConstArguments::NONE,
                },
                function.name.span,
                &mut body,
            );
            if checked.is_some() && !body.has_errors {
                bodies.push(body);
            }
        }
        (bodies, declared)
    });
    // A called function's name, by its place among the declarations.
    let names: Vec<String> = (0..declared).map(|index| format!("f{index}")).collect();
    let name = |naming: Naming| match naming {
        Naming::Declaration(function) => names[function.index as usize].as_str(),
        Naming::Parameter { .. } => unreachable!("no type parameter here"),
    };
    let shown = bodies.iter().map(|body| body.text(&types, name)).collect();
    (shown, reported)
}

#[test]
fn statements_and_operators() {
    let (bodies, reported) = bodies(
        "fn f(a: i32, mut b: i64) -> i64 {
                let c = a + 1;
                b = b + c;
                const K: i64 = 2 * 3;
                if a < 0 { return K; } else if !(a == 1) { b = -b; } else { let c = a == 2; }
                let d: u8;
                return b << 2u8;
            }",
    );
    assert!(reported.is_empty(), "{reported:?}");
    assert_eq!(
        bodies,
        ["    let c.2 = (a.0 Add 1:i32)
    b.1 = (b.1 Add convert(c.2):i64)
    if (a.0 LessThan 0:i32) {
        return 6:i64
    } else if (LogicalNot (a.0 EqualTo 1:i32)) {
        b.1 = (Negate b.1)
    } else {
        let c.3 = (a.0 EqualTo 2:i32)
    }
    let d.4
    return (b.1 ShiftLeft 2:u8)
"]
    );
}

/// A loop without a condition runs until a `break`; one with a condition
/// while it holds.
#[test]
fn loops() {
    let (bodies, reported) = bodies(
        "fn f(n: i64) {
                for { break; }
                for n > 0 { continue; }
            }",
    );
    assert!(reported.is_empty(), "{reported:?}");
    assert_eq!(
        bodies,
        ["    for {
        break
    }
    for (n.0 GreaterThan 0:i64) {
        continue
    }
"]
    );
}

#[test]
fn loop_and_index_allow_the_same_writes() {
    for (ty, writable) in [
        ("& &[]i32", false),
        ("& &mut []i32", false),
        ("&mut &[]i32", false),
        ("&mut &mut []i32", true),
    ] {
        let (_, errors) = bodies(&format!(
            "fn f(s: {ty}) {{ for v in s.* {{ let n = v.*; }} }}"
        ));
        assert!(errors.is_empty(), "{ty}: {errors:?}");
        for operation in [
            "let v = &mut s[0];",
            "for v in s { v.* = 1; }",
            "for v in s.* { v.* = 1; }",
        ] {
            let (_, errors) = bodies(&format!("fn f(s: {ty}) {{ {operation} }}"));
            let codes: Vec<_> = errors.iter().map(|error| error.0).collect();
            let expected: &[_] = if writable { &[] } else { &["T0007"] };
            assert_eq!(codes, expected, "{ty}: {operation}");
        }
    }
}

#[test]
fn names_shadow_until_their_block_ends() {
    let (bodies, reported) = bodies(
        "fn f(x: i32) {
                { let x = x + 1; let y = x; }
                { let x = x == 1; let z = x; }
                let w = x;
                { const x = 2u8; let v = x; }
            }",
    );
    assert!(reported.is_empty(), "{reported:?}");
    assert_eq!(
        bodies,
        ["    {
        let x.1 = (x.0 Add 1:i32)
        let y.2 = x.1
    }
    {
        let x.3 = (x.0 EqualTo 1:i32)
        let z.4 = x.3
    }
    let w.5 = x.0
    {
        let v.6 = 2:u8
    }
"]
    );
}

/// Each block's end brings back the name its block hid, however deep, and a
/// name declared only inside a block is unknown after it.
#[test]
fn hidden_names_come_back_level_by_level() {
    let (built, reported) = bodies(
        "fn f(x: i32) {
                { let x = x == 1; { let x = 2u8; let a = x; } let b = x; }
                let c = x;
            }",
    );
    assert!(reported.is_empty(), "{reported:?}");
    assert_eq!(
        built,
        ["    {
        let x.1 = (x.0 EqualTo 1:i32)
        {
            let x.2 = 2:u8
            let a.3 = x.2
        }
        let b.4 = x.1
    }
    let c.5 = x.0
"]
    );
    let (_, reported) = bodies("fn g() { { let y = 1; } let d = y; }");
    assert_eq!(
        reported,
        testing::reported(&[("T0002", "unknown name `y`", "y")])
    );
}

/// Types and values share names, and a value can't take a type's name,
/// declared or built-in: the name stays the type's.
#[test]
fn types_and_values_share_names() {
    let (_, found) = bodies(
        "type Meters = i64;
            fn f() {
                let Meters = 1;
                let far: Meters = 2;
                let i32 = 3;
                let near: i32 = 4;
                let n = i32;
            }",
    );
    let taken = "is a type; a value can't take its name";
    let expected = testing::reported(&[
        ("T0003", &format!("`Meters` {taken}"), "Meters"),
        ("T0003", &format!("`i32` {taken}"), "i32"),
        ("T0004", "`i32` is a type, not a value", "i32"),
    ]);
    assert_eq!(found, expected);
}

/// A block declares each name once, and so does the parameter list, a scope
/// of its own: the body may hide a parameter. The first declaration keeps
/// the name.
#[test]
fn a_block_declares_a_name_once() {
    let (shown, found) = bodies(
        "fn f(a: i32, a: i64) {
                let b = 1;
                let b = a == 1;
                const C = 1;
                let C = 2;
                let a = 3;
                let c: i32 = b;
            }",
    );
    let again = "is already declared in this block";
    let twice = "`a` is already declared in this parameter list";
    let expected = testing::reported(&[
        ("T0003", twice, "a"),
        ("T0003", &format!("`b` {again}"), "b"),
        ("T0003", &format!("`C` {again}"), "C"),
    ]);
    assert_eq!(found, expected);
    assert!(shown.is_empty(), "{shown:?}");
}

#[test]
fn failed_patterns_resolve_each_name_in_order() {
    let (_, found) = bodies(
        "const Limit = 10;
         fn f(v: i32) {
             match v {
                 .{ a as Limit } => { let x: bool = Limit; }
                 .{ Limit, a as Limit } => {}
             }
             let .{ a as mut Limit } = v;
             Limit = 1;
         }",
    );
    let shape = "`i32` is not a struct";
    let mismatch = "mismatched types: expected `bool`, found `i32`";
    let duplicate = "`Limit` is already declared in this block";
    let expected = testing::reported(&[
        ("T0001", shape, ".{ a as Limit }"),
        ("T0001", mismatch, "Limit"),
        ("T0001", shape, ".{ Limit, a as Limit }"),
        ("T0003", duplicate, "Limit"),
        ("T0001", shape, ".{ a as mut Limit }"),
    ]);
    assert_eq!(found, expected);
}

#[test]
fn constants_fold() {
    let (bodies, reported) = bodies(
        "fn g() {
                let small: i8 = -128;
                let wrapped = 127i8 + 1;
                const N: u8 = 200;
                let wide: i16 = N;
                let precise: f32 = 0.1 + 0.2;
                let whole: f64 = 1;
                let big = 1u256 << 100u8;
                let no = !(1 < 2);
                let parenthesized = (2 + 3) * -(4);
            }",
    );
    assert!(reported.is_empty(), "{reported:?}");
    // Folded in `f32`: in `f64` it would not be an `f32` and would show
    // as 0.30000000000000004.
    let precise = 0.1f32 + 0.2f32;
    assert_eq!(
        bodies,
        [format!(
            "    let small.0 = -128:i8
    let wrapped.1 = -128:i8
    let wide.2 = 200:i16
    let precise.3 = {precise}:f32
    let whole.4 = 1:f64
    let big.5 = {}:u256
    let no.6 = false
    let parenthesized.7 = -20:i32
",
            1u128 << 100
        )]
    );
}

#[test]
fn errors_are_located() {
    let (_, found) = bodies(
        "fn f(p: i32) -> i32 {
                let a: u8 = 300;
                let b: u8 = -1;
                let c: i8 = -(128);
                let d = 1i32 + 2i64;
                let e = (p == 1) + (p == 2);
                let g = 1 / 0;
                let h = 1u8 << 8;
                let i = 1 << 1.5;
                let u = p / 0;
                let v = p << 40u8;
                let j = missing;
                let k = utils;
                let l = helper;
                let m = 1;
                m = 3;
                let w = m(1);
                let y = utils::Nope;
                let z = nothing(missing);
                const C = 1; C = 2;
                let n;
                if 1 {}
                break;
                let q = 5f16;
                let r: f64 = 0xff;
                let t = -(p == 1);
                { let m = p == 1; }
                alloc(1);
                let .{ first, second as renamed } = 1;
                let after = first + renamed;
                return;
            }
            fn helper() { return 1; }
            fn calls_back(callback: fn(i32)) { callback(1); }",
    );
    let expected = testing::reported(&[
        ("L0003", "literal `300` does not fit `u8`", "300"),
        ("L0003", "literal `-1` does not fit `u8`", "-1"),
        ("L0003", "literal `128` does not fit `i8`", "128"),
        (
            "T0001",
            "mismatched types: expected `i32`, found `i64`",
            "2i64",
        ),
        ("T0004", "operator `+` cannot be applied to `bool`", "+"),
        ("T0004", "division by zero", "0"),
        ("T0004", "a shift count must be from 0 to 7", "8"),
        (
            "T0004",
            "a shift count must be an integer, found `f64`",
            "1.5",
        ),
        ("T0004", "division by zero", "0"),
        ("T0004", "a shift count must be from 0 to 31", "40u8"),
        ("T0002", "unknown name `missing`", "missing"),
        ("T0004", "`utils` is a module, not a value", "utils"),
        ("T0043", "functions as values are not supported", "helper"),
        ("T0007", "cannot assign to immutable `m`", "m"),
        ("T0005", "`m` is not a function", "m"),
        ("T0002", "unknown name `Nope` in module `utils`", "Nope"),
        ("T0002", "unknown name `nothing`", "nothing"),
        ("T0002", "unknown name `missing`", "missing"),
        ("T0018", "cannot assign to constant `C`", "C"),
        ("P0007", "`n` needs a type or a value", "n"),
        (
            "T0001",
            "mismatched types: expected `bool`, found `i32`",
            "1",
        ),
        ("P0004", "`break` outside a loop", "break"),
        ("S0007", "unsupported numeric literal suffix `f16`", "5f16"),
        (
            "T0001",
            "mismatched types: expected `f64`, found `i32`",
            "0xff",
        ),
        (
            "T0004",
            "operator `-` cannot be applied to `bool`",
            "-(p == 1)",
        ),
        ("T0002", "unknown name `alloc`", "alloc"),
        (
            "T0001",
            "`i32` is not a struct",
            ".{ first, second as renamed }",
        ),
        ("T0016", "`return` needs a value of type `i32`", "return"),
        (
            "T0016",
            "this function has no result, so `return` takes no value",
            "1",
        ),
        ("T0043", "function types are not supported", "fn(i32)"),
    ]);
    assert_eq!(found, expected);
}

/// The diagnostics of the body of `text`'s first function, as each
/// message with its first note.
fn notes(text: &str) -> Vec<(String, Option<String>)> {
    let (notes, _, _) = testing::with_checker(text, |checker, main| {
        let tree = &checker.modules[main.index()].ast;
        let declaration = tree.declarations().next().unwrap();
        let ast::Decl::Function(function) = tree.decls[declaration] else {
            unreachable!("the first declaration is a function")
        };
        let definition = DefId {
            module: main,
            index: 0,
        };
        checker.check_body(
            DeclarationCopy {
                definition,
                arguments: ConstArguments::NONE,
            },
            function.name.span,
            &mut Body::default(),
        );
        let note = |diagnostic: &diagnostics::Diagnostic| {
            let first = diagnostic.notes.first();
            (
                diagnostic.message.clone(),
                first.map(|note| note.text.clone()),
            )
        };
        checker.tables.module_checks[main.index()]
            .emitted_diagnostics()
            .iter()
            .map(note)
            .collect()
    });
    notes
}

#[test]
fn mut_advice_follows_the_visible_binding() {
    let found = notes(
        "fn f() {
            for x in 0..2 {
                { let x = 0; x = 1; }
                x = 2;
            }
        }",
    );
    let error = "cannot assign to immutable `x`".to_string();
    assert_eq!(
        found,
        [
            (error.clone(), Some("make `x` mutable".into())),
            (error, None)
        ]
    );
}

#[test]
fn a_left_literal_gets_help_if_it_can_have_the_type() {
    let mismatch = |found: &str| format!("mismatched types: expected `i32`, found `{found}`");
    let help = |literal: &str| {
        Some(format!(
            "write `{literal}` to give the left literal that type"
        ))
    };
    // Without a literal to fix, the right operand is converted with `as`.
    let cast = |ty: &str| {
        Some(format!(
            "add `as {ty}` to convert, which can change the value"
        ))
    };
    assert_eq!(
        notes(
            "fn f(x: i64, y: f64) { let a = 1 + x; let b = x + 1; let c = 1 + y; let d = 0xff + y; }"
        ),
        [
            (mismatch("i64"), help("1i64")),
            (mismatch("f64"), help("1f64")),
            (mismatch("f64"), cast("i32")),
        ]
    );
    assert_eq!(
        notes("fn f(x: i64) { let a = 1 + (x == 1); let b = 1.5 + x; }"),
        [
            (mismatch("bool"), cast("i32")),
            (
                "mismatched types: expected `f64`, found `i64`".to_string(),
                cast("f64")
            ),
        ]
    );
    assert_eq!(
        notes("fn f(y: f64) { let a = 1 & y; let b = 1 / 0i64; }"),
        [(mismatch("f64"), cast("i32")), (mismatch("i64"), None)]
    );
    assert_eq!(
        notes("fn f() { let a = 1.5 / 0i64; let b = 0xff / 0.1; }"),
        [
            (
                "mismatched types: expected `f64`, found `i64`".to_string(),
                cast("f64")
            ),
            (mismatch("f64"), None)
        ]
    );
}

/// A name of another module is guessed only among those it exports.
#[test]
fn unknown_members_get_exported_suggestions() {
    assert_eq!(
        notes("fn f() { utils::Shwn(); utils::hiddn(); }"),
        [
            (
                "unknown name `Shwn` in module `utils`".to_string(),
                Some("did you mean `Shown`?".to_string())
            ),
            ("unknown name `hiddn` in module `utils`".to_string(), None),
        ]
    );
}

#[test]
fn unknown_names_get_suggestions() {
    assert_eq!(
        notes("fn f(count: i32) { let total = cuont; }"),
        [(
            "unknown name `cuont`".to_string(),
            Some("did you mean `count`?".to_string())
        )]
    );
}

#[test]
fn temporaries() {
    let (bodies, reported) = bodies(
        "fn make() -> i32 { return 1; }
            fn id(r: &mut i32) -> &mut i32 in r { return r; }
            fn read(value: &i32) -> i32 { return value.*; }
            fn f() {
                let total = read(&make());
                let kept = &make();
                let mut x = 1;
                id(&mut x).* = 2;
            }",
    );
    assert!(reported.is_empty(), "{reported:?}");
    // A temporary is stored where it is computed, and each one a `let`'s
    // value makes is marked to last with it; one in a plain statement is not.
    assert_eq!(
        bodies[3],
        "    let total.1 = call f2(&(kept _.0 = call f0():i32)):i32
    let kept.3 = &(kept _.2 = call f0():i32)
    let mut x.4 = 1:i32
    (_.5 = call f1(&mut x.4):&mut i32).* = 2:i32
"
    );
}

#[test]
fn a_constant_cannot_be_lent_as_writable() {
    let (_, found) = bodies(
        "const LIMIT: i32 = 5;
            fn f() {
                const LOCAL: i32 = 9;
                let a = &mut LIMIT;
                let b = &mut LOCAL;
                let c = &mut (LIMIT);
                let shared = &LIMIT;
                let literal = &mut 5;
                let sum = &mut (LIMIT + 1);
            }",
    );
    let expected = testing::reported(&[
        (
            "T0018",
            "cannot mutably borrow constant `LIMIT`",
            "&mut LIMIT",
        ),
        (
            "T0018",
            "cannot mutably borrow constant `LOCAL`",
            "&mut LOCAL",
        ),
        (
            "T0018",
            "cannot mutably borrow constant `LIMIT`",
            "&mut (LIMIT)",
        ),
    ]);
    assert_eq!(found, expected);
}

/// A `panic` message is a plain string literal, in parentheses or not; any
/// other value is refused, once.
#[test]
fn a_panic_message_is_a_string_literal() {
    let (bodies, found) = bodies(
        "fn f(a: i32) { panic (\"stop\"); }
         fn g(a: i32) { panic a; }
         fn h() { panic c\"stop\"; }
         fn i() { panic missing; }",
    );
    assert_eq!(bodies, ["    panic \"stop\"\n"]);
    let refused = "`panic` messages other than string literals are not supported";
    let found: Vec<(&str, &str)> = (found.iter())
        .map(|(_, message, text)| (message.as_str(), text.as_str()))
        .collect();
    assert_eq!(found.len(), 3, "{found:?}");
    assert_eq!(found[0], (refused, "a"));
    assert_eq!(found[1], (refused, "c\"stop\""));
    assert_eq!(found[2].1, "missing");
}

/// A choice gives its ways' type, read past a way that leaves, which
/// produces no value. It is `never` when no way arrives, so it has no value
/// to bind, with a type written or not; `void` when a way gives nothing, as
/// a block without a last value or the way past an `if` without `else`
/// does.
#[test]
fn a_choice_gives_its_ways_type() {
    let (bodies, found) = bodies(
        "fn f(c: bool) -> i32 {
             let a: i32 = if c { return 1; } else { 2 };
             let b = match c { true => return 1, false => 3, };
             let d = if c { return 1; } else { return 2; };
             let h: i32 = if c { return 1 } else { return 2 };
             let e: i32 = if c { 1 } else { };
             let g: i32 = if c { 1 };
             a + b
         }
         fn k(c: bool) -> i32 {
             let a: i32 = if c { return 1 } else { 2 };
             a
         }",
    );
    assert_eq!(
        bodies,
        ["    let a.1 = if c.0 { return 1:i32 } else { 2:i32 }\n    return a.1\n"]
    );
    let void = "mismatched types: expected `i32`, found `void`";
    let never = "the `never` type does not produce a value";
    assert_eq!(
        found,
        testing::reported(&[
            ("T0004", never, "if c { return 1; } else { return 2; }"),
            ("T0004", never, "if c { return 1 } else { return 2 }"),
            ("T0001", void, "if c { 1 } else { }"),
            ("T0001", void, "if c { 1 }"),
            return_hint("a + b"),
            return_hint("a"),
        ])
    );
}

fn return_hint(value: &str) -> (&'static str, &'static str, &str) {
    (
        "S0008",
        "write `return` to make the function result explicit",
        value,
    )
}

#[test]
fn function_tail_suggests_return() {
    let (checked, found) = bodies("fn twice(n: i32) -> i32 { n * 2 }");
    assert_eq!(found, testing::reported(&[return_hint("n * 2")]));
    assert_eq!(checked.len(), 1);
}

#[test]
fn nested_tails_do_not_suggest_return() {
    let (_, found) = bodies(
        "fn f(c: bool) -> i32 {
             let x = if c { 1 } else { 2 };
             return match c { true => { x }, false => { 0 }, };
         }",
    );
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn a_void_function_tail_only_suggests_dropping_the_value() {
    let found = notes("fn f() { 42 }");
    assert_eq!(
        found,
        [(
            "this function has no result, so its body cannot end in a `i32`".into(),
            Some("end it with `;` to drop the value".into()),
        )]
    );
}

#[test]
fn tails_that_already_leave_do_not_suggest_return() {
    let (_, found) = bodies(
        r#"fn f() -> i32 { return 1 }
           fn g() -> i32 { panic "stop" }"#,
    );
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn invalid_tails_do_not_suggest_return() {
    let (_, found) = bodies("fn f() -> i32 { missing } fn g() -> i32 { true }");
    assert_eq!(
        found,
        testing::reported(&[
            ("T0002", "unknown name `missing`", "missing"),
            (
                "T0001",
                "mismatched types: expected `i32`, found `bool`",
                "true"
            ),
        ])
    );
}

#[test]
fn unreachable_tails_do_not_suggest_return() {
    let (_, found) = bodies("fn f(c: bool) -> i32 { if c { return 1; } else { return 2; } 3 }");
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn unreachable_function_tails_still_use_the_result_type() {
    let (checked, found) = bodies(
        r#"fn wrong() -> i32 { return 1; "text" }
           fn small() -> u8 { return 1; 300 }
           fn wide() -> i64 { return 1; 4294967296 }
           fn optional() -> ?i32 { return none; none }
           fn no_result() { return; 2 }"#,
    );
    assert_eq!(
        found,
        testing::reported(&[
            (
                "T0001",
                "mismatched types: expected `i32`, found `&str`",
                "\"text\""
            ),
            ("L0003", "literal `300` does not fit `u8`", "300"),
            (
                "T0016",
                "this function has no result, so its body cannot end in a `i32`",
                "2"
            ),
        ])
    );
    assert_eq!(checked.len(), 2);
}

#[test]
fn code_after_a_return_does_not_determine_the_choice_type() {
    let (_, found) = bodies(
        "fn f(c: bool) -> i32 {
             let n = if c { return 1; let x = 3; } else { 2 };
             n
         }
         fn g(c: bool) -> i32 {
             let n = if c { return 1; true } else { 2 };
             n
         }",
    );
    assert_eq!(
        found,
        testing::reported(&[return_hint("n"), return_hint("n")])
    );
}

#[test]
fn nested_paths_keep_arm_names_only_until_their_value_is_checked() {
    let (_, errors) = bodies(
        "fn take(flag: bool, pair: (u8, ?u8)) {}
         fn f(b: bool, opt: ?u8) {
             let n = false;
             take(if b {
                 match opt { ?n => (n, none), none => return }
             } else { (1, none) });
             if n { return; }
         }",
    );
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(errors[0].0, "T0006");
}

#[test]
fn choices_treat_no_value_alike_in_calls_and_blocks() {
    let (_, found) = bodies(
        "fn Log() {}
         fn f(c: bool, o: ?i32) {
             o orelse Log();
             o orelse { Log(); };
             match c { true => 2, false => Log(), };
             match c { true => 2, false => { Log(); } };
             if c { } else { 2 };
             if c { 2 } else { };
         }",
    );
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn returned_addresses_are_checked_through_choices() {
    let (_, found) = bodies(
        "fn f(c: bool) -> *i32 {
             let mut x = 1;
             if c { @x } else { @x }
         }
         fn g(c: bool, p: *i32) -> *i32 {
             let mut y = 1;
             return match c { true => (@y) as *i32, false => p, };
         }
         fn h(c: bool, p: *i32) -> *i32 {
             if c { p } else { p }
         }",
    );
    assert_eq!(
        found,
        testing::reported(&[
            return_hint("if c { @x } else { @x }"),
            (
                "T0036",
                "returns a pointer to `x`, which is gone once the function returns",
                "@x"
            ),
            (
                "T0036",
                "returns a pointer to `x`, which is gone once the function returns",
                "@x"
            ),
            (
                "T0036",
                "returns a pointer to `y`, which is gone once the function returns",
                "@y"
            ),
            return_hint("if c { p } else { p }"),
        ])
    );
}

#[test]
fn only_addresses_contributing_to_a_return_escape() {
    let (_, found) = bodies(
        "fn pick(c: bool, q: ?*i32, p: *i32) -> *i32 {
             let mut a = 1;
             let mut b = 2;
             let mut scratch = 3;
             let mut wrong = false;
             if @scratch == p { return q orelse { @a }; }
             match c { true => q orelse @b, false => @wrong, }
         }
         fn pass(q: ?*i32, p: *i32) -> *i32 {
             let mut local = 4;
             q orelse { @local; unsafe @p.* }
         }
         fn compare(p: *i32) -> bool {
             let mut x = 5;
             @x == p
         }
         fn overwritten(p: *i32) -> *i32 {
             let mut x = 1;
             let mut a = @x;
             if true { a = p; }
             a
         }
         fn offset(p: *i32) -> rawptr {
             let mut base = 6;
             ((@base as ?*i32) orelse p) as rawptr + 1
         }",
    );
    assert_eq!(
        found,
        testing::reported(&[
            (
                "T0036",
                "returns a pointer to `a`, which is gone once the function returns",
                "@a"
            ),
            (
                "T0001",
                "mismatched types: expected `*i32`, found `*bool`",
                "@wrong"
            ),
            return_hint("match c { true => q orelse @b, false => @wrong, }"),
            (
                "T0036",
                "returns a pointer to `b`, which is gone once the function returns",
                "@b"
            ),
            return_hint("q orelse { @local; unsafe @p.* }"),
            return_hint("@x == p"),
            return_hint("a"),
            return_hint("((@base as ?*i32) orelse p) as rawptr + 1"),
            (
                "T0036",
                "returns a pointer to `base`, which is gone once the function returns",
                "@base"
            ),
        ])
    );
}
