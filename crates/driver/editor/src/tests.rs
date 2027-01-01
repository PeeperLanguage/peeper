use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use check::Checker;
use check::Checking;
use check::Tables;
use check::observe::{Event, Fact, FactKind, Observations, Sink};
use compile::session::Session;
use ids::ConstArguments;
use ids::DeclarationCopy;
use ids::DefId;
use ids::ModuleId;
use machine::Machine;
use model::program::Program;
use model::semantic_types::Types;
use model::thir::Body;
use model::thir::Symbol;
use source::Span;
use source_index::Index;

use super::Found;
use crate::markdown;
use crate::query::Query;

/// The file of the module `app:main` in `load`'s program.
const MAIN: &str = "/peeper-editor-test/src/main.peep";

/// The program whose module `app:main` is written as `text`, loaded from
/// the editor's text alone, with any `imports` by file name; it can be
/// checked.
fn load(text: &str, imports: &[(&str, &str)]) -> Program {
    let program = load_any(text, imports);
    assert!(program.checkable);
    program
}

/// `load`'s program, whether it can be checked or not.
fn load_any(text: &str, imports: &[(&str, &str)]) -> Program {
    let folder = PathBuf::from("/peeper-editor-test/src");
    let project = project::Project {
        packages: HashMap::from([("app".to_string(), folder.clone())]),
        entry: Some(PathBuf::from(MAIN)),
        root: PathBuf::from("/peeper-editor-test"),
        name: "app".to_string(),
    };
    let mut open_files = HashMap::from([(PathBuf::from(MAIN), text)]);
    open_files.extend(
        imports
            .iter()
            .map(|&(path, text)| (folder.join(path), text)),
    );
    project::load(&project, &open_files, project::Load::Fresh)
}

fn main_module(program: &Program) -> (&Program, ModuleId) {
    (
        program,
        program.entry.expect("the editor test has a main file"),
    )
}

/// Each declaration of the module `app:main`, written as `text`, by name,
/// with the text of each fact its check for hover records, in order.
fn facts_by_declaration(text: &str) -> Vec<(String, Vec<String>)> {
    let program = load(text, &[]);
    let (_, module) = main_module(&program);
    let tree = &program.modules[module.index()].ast;
    let target = Machine::named("x86_64-linux").unwrap();
    let checks = tree.declarations().map(|declaration| {
        let offset = tree.decls.span(declaration).start;
        let found = Found::check(&program, module, offset, target);
        let facts = found.facts.iter();
        let facts = facts.map(|fact| tree.file.slice(fact.span).to_string());
        let name = tree.decls[declaration].name().text(&tree.file);
        (name.to_string(), facts.collect())
    });
    checks.collect()
}

#[test]
fn reusable_checks_keep_constraint_names() {
    let text = "const Limit = 1;
fn Above(const n: i32, const limit: i32) -> bool { return n > limit; }
fn Keep(const n: i32) -> i32 where n: Above(Limit) { return n; }";
    let program = load(text, &[]);
    let (_, main) = main_module(&program);
    let target = Machine::named("x86_64-linux").unwrap();
    let results = compile::run(
        &program,
        target,
        compile::Results::reusable().observe::<Index>(),
        false,
        None,
    );
    let report = compile::reported(&program, &results);
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    let limit = text.rfind("Limit").unwrap() as u32;
    assert!(
        results
            .observer()
            .facts(Some(main))
            .any(|(by, fact)| matches!(by, Checking::Declaration(_)) && fact.span.start == limit)
    );
}

#[test]
fn cursor_keeps_imported_member_failures_but_only_local_positions() {
    let local = ModuleId::from_index(0);
    let mut query = Query::new(local, 3, None);
    let declaration = |module| {
        Checking::Declaration(DeclarationCopy {
            definition: DefId { module, index: 0 },
            arguments: ConstArguments::NONE,
        })
    };
    let remote = declaration(ModuleId::from_index(1));
    let imported = remote.definition();
    let recovery = query.recovery().unwrap();
    assert!(recovery.includes(declaration(local)));
    assert!(!recovery.includes(remote));
    for by in [declaration(local), remote] {
        let fact = Fact {
            span: Span { start: 0, end: 3 },
            kind: FactKind::Name(Symbol::Type(imported)),
        };
        query.record(by, Event::Source(fact));
    }
    query.record(remote, Event::RejectedMember(1));
    assert_eq!(query.facts.len(), 1);
    assert_eq!(query.facts[&declaration(local)].len(), 1);
    assert!(query.rejected.contains(imported, ConstArguments::NONE, 1));
    query.discard(remote);
    assert!(!query.rejected.contains(imported, ConstArguments::NONE, 1));
    assert_eq!(query.facts[&declaration(local)].len(), 1);
}

#[test]
fn only_the_access_at_the_cursor_records_a_receiver() {
    let target = Machine::named("x86_64-linux").unwrap();
    for field in ["y", "  "] {
        let text = format!("struct P {{ x: i32, y: i32 }} fn F(p: P) {{ p.x; p.{field}; p.x; }}");
        let program = load(&text, &[]);
        let (_, module) = main_module(&program);
        let start = text.find("; p.").unwrap() + 4;
        let end = start + field.trim_end().len();
        let found = Found::check(&program, module, (start + field.len()) as u32, target);
        let mut receivers = found
            .facts
            .iter()
            .filter_map(|fact| matches!(fact.kind, FactKind::Receiver(_)).then_some(fact.span));
        assert_eq!(receivers.next(), Some(Span::new(start, end)));
        assert_eq!(receivers.next(), None);
    }
}

#[test]
fn result_origins_name_the_body_parameters_in_written_order() {
    let text = "fn Pick<T>(a: &T, b: &T) -> &T in (b, a) { return a; }";
    let program = load(text, &[]);
    let (_, module) = main_module(&program);
    let modules = &program.modules;
    let loaded = &modules[module.index()];
    let (index, entry) = loaded.declarations.in_order().next().unwrap();
    let copy = DeclarationCopy {
        definition: DefId { module, index },
        arguments: ConstArguments::NONE,
    };
    let target = Machine::named("x86_64-linux").unwrap();
    let mut tables = Tables::new(modules, Types::new(target));
    let mut facts = Index::default();
    let mut session = Session::new(modules, false, None).observe(facts.begin_check(modules.len()));
    Checker::new(modules, &mut tables, &mut session).begin_module(module);
    let mut body = Body::default();
    assert!(session.check_tree(&mut tables, copy, entry.name.span, &mut body));
    assert!(
        tables.module_checks[module.index()]
            .emitted_diagnostics()
            .is_empty()
    );
    let file = &loaded.ast.file;
    let names = facts.facts(None).filter_map(|(by, fact)| {
        let FactKind::BoundParameter(local) = fact.kind else {
            return None;
        };
        assert_eq!(by, Checking::Body(copy));
        Some((file.slice(fact.span), file.slice(body.declared_at(local))))
    });
    assert!(names.eq([("b", "b"), ("a", "a"), ("a", "a")]));
}

#[test]
fn program_facts_name_the_same_function_across_generic_calls() {
    let text = "type Length = i32;
fn Id<T>(x: T) -> T { return x; }
fn main() { let pair = (1, 2); Id::<Length>(Id(pair.0)); }";
    let program = load(text, &[]);
    let (_, module) = main_module(&program);
    let id = DefId {
        module,
        index: program.modules[module.index()].names.declarations["Id"],
    };
    let target = Machine::named("x86_64-linux").unwrap();
    let results = compile::run(
        &program,
        target,
        compile::Results::default().observe::<Index>(),
        false,
        None,
    );
    let report = compile::reported(&program, &results);
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    let calls = results
        .observer()
        .facts(None)
        .filter_map(|(_, fact)| match fact.kind {
            FactKind::Name(Symbol::Function(id)) => Some(id),
            FactKind::Copy { .. }
            | FactKind::Literal(_)
            | FactKind::MemberOf(_)
            | FactKind::Receiver(_)
            | FactKind::Part { .. } => {
                panic!("program index kept cursor detail {fact:?}")
            }
            _ => None,
        });
    assert!(calls.eq([id; 2]));
}

/// A function's check gives the facts of its signature and body, though
/// it calls another, whose signature keeps its own; a constant's starts
/// with its own, though its value runs a function.
#[test]
fn a_declaration_gives_its_own_facts() {
    let checks = facts_by_declaration(
        "const BIG = twice(2);
            fn twice(n: i32) -> i32 { let doubled = inner(n) * 2; return doubled; }
            fn inner(n: i32) -> i32 { return n; }",
    );
    let [(_, big), (_, twice), (_, inner)] = checks.as_slice() else {
        panic!("three declarations: {checks:?}")
    };
    assert_eq!(big[..2], ["twice", "2"]);
    let twice_facts = ["i32", "n", "i32", "inner", "n", "2", "doubled", "doubled"];
    assert_eq!(twice, &twice_facts);
    assert_eq!(inner, &["i32", "n", "i32", "n"]);
}

/// A function with `const` parameters gives the facts of its own signature
/// once. A call gives none of the copy it makes.
#[test]
fn a_function_with_const_parameters_gives_its_signature_once() {
    let checks = facts_by_declaration(
        "fn main() { let x = Pick(i32, 2, 3); let y = Pick(i32, 4, 5); }
            fn Pick<T>(T: type, const n: i64, x: T) -> T { return x; }",
    );
    let main = ["Pick", "i32", "2", "3", "x", "Pick", "i32", "4", "5", "y"];
    // `T` where it is declared, then each parameter's type before its name,
    // and the result's; then the body.
    let pick = ["T", "T", "i64", "T", "x", "T", "n", "x"];
    let expected = [("main", &main[..]), ("Pick", &pick[..])];
    let expected = expected.map(|(name, facts)| {
        let facts = facts.iter().map(|fact| fact.to_string());
        (name.to_string(), facts.collect::<Vec<_>>())
    });
    assert_eq!(checks, expected);
}

#[test]
fn literal_hover_distinguishes_a_bad_value_from_an_unknown_type() {
    let target = Machine::named("x86_64-linux").unwrap();
    for (statement, token, shown) in [
        ("let n: u8 = 300;", "300", "u8"),
        ("let n = 2.4i32;", "2.4i32", "number"),
        (r#"panic ("stop");"#, "stop", "&str"),
        (r#"panic c"bad";"#, "bad", "&cstr"),
    ] {
        let text = format!("fn f() {{ {statement} }}");
        let program = load(&text, &[]);
        let column = text.find(token).unwrap() + 1;
        let hover = super::hover(&[main_module(&program)], 1, column, target).unwrap();
        assert!(
            hover.starts_with(&markdown::peeper_block(shown)),
            "{text}\n{hover}"
        );
    }
}

#[test]
fn hover_distinguishes_a_written_range_type_from_an_indexed_local() {
    let text = "fn f(r: range[i32]) { Take(range[bool]); let range = [1]; let n = range[0]; }
                fn Take<T>(T: type) {}";
    let program = load(text, &[]);
    let target = Machine::named("x86_64-linux").unwrap();
    for (written, shown) in [
        ("range[i32]", "range"),
        ("range[bool]", "range"),
        ("range[0]", "let range: [1]i32"),
    ] {
        let column = text.find(written).unwrap() + 1;
        let hover = super::hover(&[main_module(&program)], 1, column, target).expect(written);
        assert!(
            hover.starts_with(&markdown::peeper_block(shown)),
            "{written}\n{hover}"
        );
    }
}

#[test]
fn spread_hover_keeps_the_written_operand_or_receiving_parameter() {
    let target = Machine::named("x86_64-linux").unwrap();
    for (statement, shown) in [
        ("let b: [2]i32 = [((a))...];", "((a)): [2]i32"),
        ("let b = [true...];", "true: bool"),
        ("Take(&a[..]...);", "values: ...i32"),
        ("Take(true...);", "values: ...i32"),
    ] {
        let text = format!("fn f() {{ let a = [1, 2]; {statement} }} fn Take(values: ...i32) {{}}");
        let program = load(&text, &[]);
        let column = text.find("...").unwrap() + 1;
        let hover = super::hover(&[main_module(&program)], 1, column, target).unwrap();
        assert!(
            hover.starts_with(&markdown::peeper_block(shown)),
            "{statement}\n{hover}"
        );
    }
}

#[test]
fn hover_keeps_value_parameters_in_order() {
    let text = "fn main() { G(i64, 2, 3); }
fn G<T>(T: type, const n: i32, x: T) -> T { return x; }";
    let program = load(text, &[]);
    let target = Machine::named("x86_64-linux").unwrap();
    let hover = super::hover(&[main_module(&program)], 1, 13, target).unwrap();
    assert!(
        hover.contains("fn G(T: type = i64, const n: i32 = 2, x: i64) -> i64"),
        "{hover}"
    );
}

/// A function's `where` check declares its parameters again, in a body of
/// its own, and records only the names after `where`: each place of the
/// text has one fact.
#[test]
fn a_where_check_records_no_parameter_again() {
    let text = "fn main() { let a = 1; let r = Keep(2, &a); }
            fn Positive(const N: usize) -> bool { return N > 0; }
            fn Keep(const N: usize, kept: &i32) -> &i32 in kept
            where
                N: Positive
            { return kept; }";
    let checks = facts_by_declaration(text);
    // `N` at `const N` and after `where`, `kept` as a parameter, after `in`
    // and returned.
    let keep = [
        "usize", "i32", "kept", "i32", "Positive", "N", "N", "kept", "kept",
    ];
    assert_eq!(
        checks[2],
        ("Keep".to_string(), keep.map(str::to_string).to_vec())
    );
}

/// Going to a constant named in a bad bound finds it without evaluating
/// it: the check `definition` reads evaluates nothing, so a constant whose
/// evaluation fails reports nothing there.
#[test]
fn definition_does_not_evaluate_a_constant_for_hover() {
    let text = "const Answer = Twice(21);
fn Twice(n: i32) -> i32 {
    if n > 20 {
        panic \"too big\";
    }
    return n * 2;
}
fn Keep(n: i32)
where
    n: Answer
{}";
    let program = load(text, &[]);
    let target = Machine::named("x86_64-linux").unwrap();
    let file = Path::new(MAIN);
    let checks: Vec<_> = super::checks_at(&[main_module(&program)], 10, 8, target).collect();
    let (index, fact) = super::name_at(&checks).expect("the invalid bound still names Answer");
    let found = &checks[index];
    let FactKind::Name(Symbol::Constant(_)) = fact.kind else {
        panic!("expected a constant, got {fact:?}");
    };
    let module_checks = found.tables.module_checks.iter();
    let mut reported = module_checks.flat_map(|checks| checks.emitted_diagnostics());
    assert!(!reported.any(|diagnostic| diagnostic.code == diagnostics::EVALUATION_FAILED));
    let (source, span) = found.definition_of(fact).expect("Answer has a definition");
    assert_eq!(
        super::definition(&[main_module(&program)], 10, 8, target)
            .map(|(file, span)| (file.disk_path(), span)),
        Some((source.disk_path(), span))
    );
    assert_eq!(source.disk_path(), file);
    assert_eq!(source.utf16_position(span.start as usize), (1, 7));
    assert_eq!(source.slice(span), "Answer");
}

#[test]
fn a_generic_field_shows_its_type_at_each_use() {
    let text = "struct Box<T> { item: T }
fn f() { let b: Box<i32> = .{ item = 1 }; let .{ item as x } = b; let y = b.item; }";
    let program = load(text, &[]);
    let target = Machine::named("x86_64-linux").unwrap();
    let uses = text.lines().nth(1).unwrap().match_indices("item");
    assert_eq!(uses.clone().count(), 3);
    for (start, _) in uses {
        let hover = super::hover(&[main_module(&program)], 2, start + 1, target).unwrap();
        assert!(hover.contains("item: i32"), "column {}: {hover}", start + 1);
    }
}

#[test]
fn a_bad_field_cannot_take_an_earlier_binding() {
    let target = Machine::named("x86_64-linux").unwrap();
    for fields in ["x as item, bad as item", "bad as item, x as item"] {
        let text = format!("struct P {{ x: i32 }} fn f(p: P) {{ let .{{ {fields} }} = p; item; }}");
        let program = load(&text, &[]);
        let column = text.rfind("item").unwrap() + 1;
        let (_, span) = super::definition(&[main_module(&program)], 1, column, target).unwrap();
        assert_eq!(span.start as usize, text.find("item").unwrap(), "{fields}");
    }
}

#[test]
fn hover_waits_for_a_pending_module_constant() {
    let text = include_str!("../../../../test_programs/loans/run_pending_module.peep");
    let target = Machine::named("x86_64-linux").unwrap();
    for source in [text, &text.replace("X != 7", "X == 7")] {
        let program = load(source, &[]);
        for (line, column) in [(4, 7), (14, 16), (26, 27)] {
            let hover = super::hover(&[main_module(&program)], line, column, target).unwrap();
            assert_eq!(hover.contains("i32 = 7"), source == text, "{hover}");
        }
    }
}

#[test]
fn hover_for_a_pending_reader_distinguishes_skipped_and_executed_calls() {
    let text = include_str!("../../../../test_programs/loans/negative_pending_reader.peep");
    let skipped = text.replace("&b, true", "&b, false");
    let target = Machine::named("x86_64-linux").unwrap();
    for (source, known) in [(text, false), (&skipped, true)] {
        let program = load(source, &[]);
        let hover = super::hover(&[main_module(&program)], 1, 7, target).unwrap();
        assert_eq!(hover.contains("i32 = 9"), known, "{hover}");
    }
}

#[test]
fn hover_drops_indirect_readers_of_a_rejected_constant() {
    let text = include_str!("../../../../test_programs/loans/run_pending_module.peep");
    let target = Machine::named("x86_64-linux").unwrap();
    for (prefix, expected) in [
        (
            "fn D() { let unused = X; const Q = Y; }\nconst Y = X;",
            "i32 = 7",
        ),
        (
            "const Q = Gate();\nfn Gate() -> i32 where X: Accept { return 9; }
             fn Accept(n: i32) -> bool { return n == 7; }",
            "i32 = 9",
        ),
    ] {
        let column = prefix.find("Q =").unwrap() + 1;
        for source in [text, &text.replace("X != 7", "X == 7")] {
            let program = load(&format!("{prefix}\n{source}"), &[]);
            let hover = super::hover(&[main_module(&program)], 1, column, target).unwrap();
            assert_eq!(hover.contains(expected), source == text, "{hover}");
        }
    }
}

#[test]
fn hover_waits_for_a_pending_store() {
    let text = include_str!("../../../../test_programs/loans/negative_pending_store.peep");
    let target = Machine::named("x86_64-linux").unwrap();
    let value = |source: &str| {
        let program = load(source, &[]);
        super::hover(&[main_module(&program)], 2, 11, target).unwrap()
    };
    let accepted = value(&text.replace("X == 0", "X != 0"));
    assert!(accepted.contains("i32 = 0"), "{accepted}");
    let rejected = value(text);
    assert!(!rejected.contains("i32 = 0"), "{rejected}");
}

/// A local in a constant's block has a hover, where it is declared and
/// where it is used, from the body the constant's value was checked in.
#[test]
fn a_local_in_a_constants_block_has_a_hover() {
    let text = "const AREA: i32 = {
    let mut width = 2;
    width = width + 1;
    width * 3
};";
    let program = load(text, &[]);
    let target = Machine::named("x86_64-linux").unwrap();
    for (line, column) in [(2, 13), (3, 5), (4, 5)] {
        let hover = super::hover(&[main_module(&program)], line, column, target);
        assert_eq!(
            hover.as_deref(),
            Some("```peeper\nlet mut width: i32\n```\n\n---\n\n*in* `app:main` *· line 2*\n"),
            "at {line}:{column}"
        );
    }
}

#[test]
fn a_constraint_local_has_its_own_body() {
    let text = "fn Above(const n: i32, const limit: i32) -> bool { n > limit }
fn Keep(const n: i32) -> i32
where n: Above(0), n: Above({ let threshold = 0; threshold })
{ n }";
    let program = load(text, &[]);
    let file = Path::new(MAIN);
    let source = &program.module_of(file).unwrap().ast.file;
    let target = Machine::named("x86_64-linux").unwrap();
    let (line, column) = source.utf16_position(text.rfind("threshold").unwrap());
    let hover = super::hover(&[main_module(&program)], line, column, target).unwrap();
    assert!(hover.contains("threshold: i32"), "{hover}");
    let names = super::completion(&[main_module(&program)], line, column, target, false).unwrap();
    assert!(names.items.iter().any(|item| item.name == "threshold"));
}

#[test]
fn a_bad_bound_still_resolves_its_subject_and_arguments() {
    let text = "struct Point { x: i32 }
iface Shape { fn area(&self) -> i32 }
fn Keep<T>(const n: i32) -> i32
where
    T: Missing({ let limit = n; limit }, Box::<T>),
    T: Point(n),
    T: Shape(n)
{ n }
struct Box<T> { value: T }";
    let program = load(text, &[]);
    let target = Machine::named("x86_64-linux").unwrap();
    for (line, column, expected) in [
        (5, 5, "T: type"),
        (5, 33, "limit: i32"),
        (5, 48, "T: type"),
        (6, 14, "const n: i32"),
        (7, 14, "const n: i32"),
    ] {
        let hover = super::hover(&[main_module(&program)], line, column, target);
        assert!(
            hover.is_some_and(|text| text.contains(expected)),
            "expected {expected} at {line}:{column}"
        );
    }
}

/// A local is offered once its statement ends: not in its own value, and
/// not after a statement cut short, whose value ends where one is missing.
#[test]
fn completion_offers_a_local_once_its_statement_ends() {
    let target = Machine::named("x86_64-linux").unwrap();
    let file = Path::new(MAIN);
    // Each place is after `place`, the first of its text in the body.
    for (body, place, name, offered) in [
        ("const Size = 1 + Si;", "+ Si", "Size", false),
        ("let total = 5 + to;", "+ to", "total", false),
        ("let total = ", "= ", "total", false),
        ("let total = 5 + ", "+ ", "total", false),
        ("const Size = 1 + ", "+ ", "Size", false),
        ("let a = 1;", ";", "a", true),
        ("let a = 1;\n    let b = ;", "b = ", "a", true),
        ("const A = 1;\n    let b = ;", "b = ", "A", true),
        // A hole that does not end the statement does not cut it short.
        ("let x = (1 + ) * 2;\n    let b = ;", "b = ", "x", true),
    ] {
        let text = format!("fn main() {{\n    {body}\n}}");
        let program = load(&text, &[]);
        let source = &program.module_of(file).unwrap().ast.file;
        let (line, column) = source.utf16_position(text.find(place).unwrap() + place.len());
        let names = super::completion(&[main_module(&program)], line, column, target, false)
            .unwrap()
            .items;
        let found = names.iter().any(|item| item.name == name);
        assert_eq!(found, offered, "`{name}` in `{body}`");
    }
}

/// In a constant's block, completion offers the block's locals, and after
/// `.` a local's parts, as in a function's body.
#[test]
fn completion_in_a_constants_block() {
    let target = Machine::named("x86_64-linux").unwrap();
    let file = Path::new(MAIN);
    for (written, place, name) in [("wi", "wi", "width"), ("pair.", "pair.", "0")] {
        let text = format!(
            "const AREA: i32 = {{\n    let width = 2;\n    let pair = (1, 2);\n    {written}\n}};"
        );
        let program = load_any(&text, &[]);
        let source = &program.module_of(file).unwrap().ast.file;
        let (line, column) = source.utf16_position(text.rfind(place).unwrap() + place.len());
        let names = super::completion(&[main_module(&program)], line, column, target, false)
            .unwrap()
            .items;
        assert!(
            names.iter().any(|item| item.name == name),
            "`{name}` after `{written}`"
        );
    }
}

#[test]
fn completing_an_imported_interface_call_respects_the_receiver() {
    let target = Machine::named("x86_64-linux").unwrap();
    let api = "iface I<T> { fn Take(self), fn Read(&self) }";
    for call in ["i.", "i.Read()"] {
        let text = format!("import \"app:api\"; fn f(i: &api::I<i32>) {{ {call}; }}");
        let program = load_any(&text, &[("api.peep", api)]);
        let source = &program.module_of(Path::new(MAIN)).unwrap().ast.file;
        let (line, column) = source.utf16_position(text.find("i.").unwrap() + 2);
        let result =
            super::completion(&[main_module(&program)], line, column, target, false).unwrap();
        let names: Vec<_> = result.items.iter().map(|item| item.name.as_ref()).collect();
        assert_eq!(names, ["Read"], "{call}");
    }
}

#[test]
fn completion_keeps_the_declared_owner_when_a_member_is_broken() {
    let target = Machine::named("x86_64-linux").unwrap();
    let api = "iface I {
                   fn Take(self), fn Bad(&self) -> Missing, fn Read(&self),
                   fn Wrong(&self, n: Missing), fn Absent(), fn Generic<T>(&self),
                   fn Bad(&self)
               }
               fn I::Own(self) {}
               struct P<T> { x: T, bad: Missing, y: i32 }
               struct Many<T> { first: T, rest: [4097]T }
               iface hidden { fn Private(&self) -> Missing }";
    for (ty, local, expected) in [
        ("api::I", "", &["Take", "Read"][..]),
        ("&api::I", "", &["Read"]),
        ("&mut api::I", "", &["Read"]),
        ("api::I", "let i: api::P<i32>;", &["x", "y"]),
        ("&api::P<bool>", "", &["x", "y"]),
        ("api::Many<&i32>", "", &["first"]),
        (
            "api::Many<&i32>",
            "let i: api::Many<i32>;",
            &["first", "rest"],
        ),
        ("i32", "let i: api::I;", &["Take", "Read"]),
        ("api::I", "let i: Missing;", &[]),
        ("api::hidden", "", &[]),
        ("api::I<i32>", "", &[]),
        ("?api::I", "", &[]),
    ] {
        let text = format!("import \"app:api\"; fn f(i: {ty}) {{ {local} (i).Read(); }}");
        let program = load(&text, &[("api.peep", api)]);
        let (program, module) = main_module(&program);
        let at = text.find(".Read").unwrap() + 1;
        let mut found = Found::check(program, module, at as u32, target);
        assert!(found.body.has_errors, "{text}");
        let signature = found.tables.module_checks[module.index()]
            .declaration_type(found.declaration.unwrap().index)
            .unwrap();
        assert_eq!(
            found.tables.types.function_signature(signature).is_some(),
            ty == "i32",
            "{text}"
        );
        let result = found.completion(true).unwrap();
        let names: Vec<_> = result.items.iter().map(|item| item.name.as_ref()).collect();
        assert_eq!(names, expected, "{text}");
    }
}

#[test]
fn dot_completion_checks_how_each_method_takes_its_receiver() {
    let target = Machine::named("x86_64-linux").unwrap();
    let api = "iface I { fn Take(self), fn Read(&self), fn Write(&mut self) }
               type V &I;
               fn V::Own(self) {}
               type Box<T> T;
               fn Box<T>::Get(self) {}
               fn Box<T>::Read(&self) {}
               struct Holder<T> { item: T }
               struct S {}
               fn S::Take(self) {}
               fn S::Read(&self) {}
               fn S::Write(&mut self) {}
               type N i32;
               fn N::Take(self) {}
               fn N::Read(&self) {}
               fn N::Write(&mut self) {}";
    for (parameter, value, expected) in [
        ("s: &api::I", "s", &["Read"][..]),
        ("mut s: api::V", "s", &["Own", "Read"]),
        ("s: &api::V", "s", &["Own"]),
        ("s: &api::Box<api::S>", "s", &["Read"]),
        ("s: &api::Box<i32>", "s", &["Get", "Read"]),
        ("s: &api::S", "s", &["Read"]),
        ("s: &mut api::I", "s", &["Read", "Write"]),
        ("s: &mut api::S", "s", &["Read", "Write"]),
        ("s: &api::N", "s", &["Read", "Take"]),
        ("s: api::I", "s", &["Read", "Take"]),
        ("s: api::S", "s", &["Read", "Take"]),
        ("mut s: api::S", "s", &["Read", "Take", "Write"]),
        ("s: &api::Holder<*api::S>", "s.item", &["Read", "Write"]),
        ("s: &api::Holder<&mut api::S>", "s.item", &["Read"]),
    ] {
        let text =
            format!("import \"app:api\"; fn f({parameter}) {{ unsafe {{ {value}.Read(); }} }}");
        let program = load(&text, &[("api.peep", api)]);
        let file = &program.module_of(Path::new(MAIN)).unwrap().ast.file;
        let (line, column) = file.utf16_position(text.find(".Read").unwrap() + 1);
        let result =
            super::completion(&[main_module(&program)], line, column, target, false).unwrap();
        let mut names: Vec<_> = result.items.iter().map(|item| item.name.as_ref()).collect();
        names.sort_unstable();
        assert_eq!(names, expected, "{parameter}");
    }
}

#[test]
fn method_completion_depends_on_the_signature_even_before_the_first_call() {
    let target = Machine::named("x86_64-linux").unwrap();
    let api = "struct S {}
               fn S::Broken(&self) -> Missing { return 0; }
               fn S::Wrong(&self, n: Missing) {}
               fn S::BrokenStatic() -> Missing { return 0; }
               fn S::Read(&self, n: i32) -> i32 { return false; }
               #[builtin] fn is_int<T>(T: type) -> bool;
               struct Box<T> {}
               fn Box<T>::Read(&self) {}
               fn Box<T>::Int(&self) where T: is_int {}
               fn Box<T>::Many(&self) -> [4097]T { for {} }";
    for (ty, at, expected) in [
        ("S", "s.", &["Read"][..]),
        ("S", "s.Broken(); s.", &["Read"]),
        ("S", "api::S::", &["Read"]),
        ("Box<&i32>", "s.", &["Read"]),
        ("Box<&i32>", "api::Box::<&i32>::", &["Read"]),
        ("Box<i32>", "s.", &["Int", "Many", "Read"]),
    ] {
        let text = format!("import \"app:api\"; fn f(s: api::{ty}) {{ {at}Re; }}");
        let program = load(&text, &[("api.peep", api)]);
        let file = &program.module_of(Path::new(MAIN)).unwrap().ast.file;
        let (line, column) = file.utf16_position(text.find("Re").unwrap() + 2);
        for snippets in [false, true] {
            let result =
                super::completion(&[main_module(&program)], line, column, target, snippets)
                    .unwrap();
            let mut names: Vec<_> = result.items.iter().map(|item| item.name.as_ref()).collect();
            names.sort_unstable();
            assert_eq!(names, expected, "{text}");
            for item in result.items {
                assert_eq!(item.snippet.is_some(), snippets, "{text}");
            }
        }
    }
}

/// After `.`, a tuple offers its parts with their types: with nothing typed
/// yet, with a part's number typed, through a reference, and in a part.
#[test]
fn completion_offers_a_tuples_parts() {
    let target = Machine::named("x86_64-linux").unwrap();
    let file = Path::new(MAIN);
    let parts = ["0: i32", "1: bool"];
    for (body, place) in [
        ("let x = t.;", "t."),
        ("let x = t.1;", "t.1"),
        ("let r = &t;\n    let x = r.;", "r."),
        ("let n = (t, 2u8);\n    let x = n.0.;", "n.0."),
    ] {
        let text = format!("fn main() {{\n    let t = (1, true);\n    {body}\n}}");
        let program = load_any(&text, &[]);
        let source = &program.module_of(file).unwrap().ast.file;
        let (line, column) = source.utf16_position(text.find(place).unwrap() + place.len());
        let names = super::completion(&[main_module(&program)], line, column, target, false)
            .unwrap()
            .items;
        let offered: Vec<_> = (names.iter())
            .filter_map(|item| item.declared.as_deref())
            .collect();
        assert_eq!(offered, parts, "after `{place}` in `{body}`");
    }
}

#[test]
fn completion_keeps_plain_call_snippets_with_a_missing_import() {
    let text = "import \"app:missing\";
fn Help(x: i32) -> i32 { return x; }
fn Pick<T>(x: i32) -> i32 { return x; }
fn main() { He; }";
    let program = load_any(text, &[]);
    assert!(!program.checkable);
    let target = Machine::named("x86_64-linux").unwrap();
    let file = Path::new(MAIN);
    let source = &program.module_of(file).unwrap().ast.file;
    let (line, column) = source.utf16_position(text.rfind("He;").unwrap() + 2);
    let result = super::completion(&[main_module(&program)], line, column, target, true).unwrap();
    for (name, expected) in [("Pick", None), ("Help", Some("Help(${1:x})$0"))] {
        let item = result.items.iter().find(|item| item.name == name).unwrap();
        assert_eq!(
            item.snippet.as_ref().map(|snippet| snippet.text.as_str()),
            expected,
            "{name}"
        );
    }
}

#[test]
fn completion_checks_free_functions_only_when_inferring_from_parameters() {
    let text = "fn Plain(x: i32) {}
                fn Empty<T>() {}
                fn Infer<T>(const n: i32, x: T) -> T { return x; }
                fn Broken<T>(const n: Missing, x: T) -> T { return x; }
                fn main() { In; }";
    let loaded = load(text, &[]);
    let (program, module) = main_module(&loaded);
    let target = Machine::named("x86_64-linux").unwrap();
    let at = text.find("In;").unwrap() + 2;
    let source = &program.modules[module.index()];
    for snippets in [false, true] {
        let mut found = Found::check(program, module, at as u32, target);
        let result = found.completion(snippets).unwrap();
        let checks = &found.tables.module_checks[module.index()];
        for name in ["Plain", "Empty", "Infer", "Broken"] {
            let item = result.items.iter().find(|item| item.name == name).unwrap();
            assert_eq!(
                item.snippet.is_some(),
                snippets && name != "Broken",
                "{name}"
            );
            let (index, _) = source
                .declarations
                .in_order()
                .find(|(_, entry)| entry.name.text(&source.ast.file) == name)
                .unwrap();
            let required = snippets && matches!(name, "Infer" | "Broken");
            assert_eq!(checks.declaration_type(index).is_some(), required, "{name}");
        }
    }
}

#[test]
fn completion_finds_path_owners_across_spaces_and_comments() {
    let text = "struct Box<T> { value: T }
fn Box<T>::Tag() -> i32 { return 9; }
fn main() { Box ::Ta; Box::<u8> /* owner */ ::Ta; Missing /* owner */ ::Ta; }";
    let program = load(text, &[]);
    let target = Machine::named("x86_64-linux").unwrap();
    let file = Path::new(MAIN);
    let source = &program.module_of(file).unwrap().ast.file;
    for (typed, expected) in [
        ("Box ::Ta", Some(("::<${1:T}>::Tag()$0", Some(4)))),
        ("Box::<u8> /* owner */ ::Ta", Some(("Tag()$0", None))),
        ("Missing /* owner */ ::Ta", None),
    ] {
        let offset = text.find(typed).unwrap();
        let (line, column) = source.utf16_position(offset + typed.len());
        let result = super::completion(&[main_module(&program)], line, column, target, true);
        let Some((expected, start)) = expected else {
            assert!(result.is_none(), "{typed}");
            continue;
        };
        let result = result.unwrap_or_else(|| panic!("no completion at `{typed}`"));
        let item = result.items.iter().find(|item| item.name == "Tag").unwrap();
        let snippet = item.snippet.as_ref().unwrap();
        assert_eq!(snippet.text, expected, "{typed}");
        assert_eq!(
            snippet.prefix,
            start.map(|start| ((offset + start) as u32, "::Tag".into())),
            "{typed}"
        );
    }
}

/// A reused result's facts move with its declaration: after lines are
/// added above it, references from a compile that reuses its results are
/// where a fresh compile finds them.
#[test]
fn references_follow_a_reused_declaration() {
    let target = Machine::named("x86_64-linux").unwrap();
    let text = "fn Twice(n: i32) -> i32 { return n * 2; }
fn main() { let a = Twice(1); let b = Twice(a); }";
    let first = load(text, &[]);
    let kept = compile::run(
        &first,
        target,
        compile::Results::reusable().observe::<Index>(),
        false,
        None,
    );
    let moved = format!("// a note\n// another\n{text}");
    let program = load(&moved, &[]);
    let reused = compile::run(&program, target, kept, false, None);
    let fresh = compile::run(
        &program,
        target,
        compile::Results::default().observe::<Index>(),
        false,
        None,
    );
    assert!(reused.reused().next().is_some(), "the edit reuses results");
    let module = program.entry.unwrap();
    let places = |results: &Index| {
        let found = super::references([(&program, results, module)], 3, 4, false, true);
        found.into_iter().map(|(_, span)| span).collect::<Vec<_>>()
    };
    assert_eq!(
        places(reused.observer()).len(),
        3,
        "the declaration and two calls"
    );
    assert_eq!(places(reused.observer()), places(fresh.observer()));
}

#[test]
fn shared_references_keep_the_first_programs_file() {
    let text = "const N: i32 = 1; fn main() { let a = N + N; }";
    let target = Machine::named("x86_64-linux").unwrap();
    let programs = [load(text, &[]), load(text, &[])];
    let checks = programs.each_ref().map(|program| {
        compile::run(
            program,
            target,
            compile::Results::default().observe::<Index>(),
            false,
            None,
        )
    });
    let modules = programs
        .iter()
        .zip(&checks)
        .map(|(program, results)| (program, results.observer(), program.entry.unwrap()));
    let first = &programs[0].module_of(Path::new(MAIN)).unwrap().ast.file;
    let places = super::references(modules, 1, 7, false, true);
    assert_eq!(places.len(), 3);
    for ((file, span), (start, _)) in places.iter().zip(text.match_indices('N')) {
        assert!(Arc::ptr_eq(file, first));
        assert_eq!(span.start as usize, start);
    }
}

#[cfg(unix)]
#[test]
fn references_keep_distinct_files_with_the_same_display_name() {
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;

    let paths = [
        Path::new(OsStr::from_bytes(b"/\xff.peep")),
        Path::new("/�.peep"),
    ];
    let programs = paths.map(|file| {
        let project = project::lone_file(file.to_owned(), HashMap::new());
        let open = HashMap::from([(file.to_owned(), "const N: i32 = 1;")]);
        project::load(&project, &open, project::Load::Fresh)
    });
    let checks = programs.each_ref().map(|program| {
        compile::run(
            program,
            Machine::named("x86_64-linux").unwrap(),
            compile::Results::default().observe::<Index>(),
            false,
            None,
        )
    });
    let modules = programs
        .iter()
        .zip(&checks)
        .map(|(program, results)| (program, results.observer(), program.entry.unwrap()));
    let places = super::references(modules, 1, 7, false, true);
    assert_eq!(places.len(), 2);
    for path in paths {
        assert!(places.iter().any(|(file, _)| file.disk_path() == path));
    }
}

/// A type in the same module can prevent a parameter from binding
/// without changing the signature that the next compile reuses.
#[test]
fn a_reused_signature_follows_the_new_parameter_bindings() {
    let target = Machine::named("x86_64-linux").unwrap();
    let text = "fn F(p: i32, q: i32) -> i32 { return p + q; }";
    let clash = format!("{text}\nstruct q {{ x: i32 }}");
    let mut results = compile::Results::reusable().observe::<Index>();
    for source in [&clash, text, &clash] {
        let program = load(source, &[]);
        let (_, module) = main_module(&program);
        results = compile::run(&program, target, results, false, None);
        if source == text {
            assert!(
                results.reused().next().is_some(),
                "F should reuse its signature"
            );
        }
        for name in ['p', 'q'] {
            let start = text.find(name).unwrap();
            let places = super::references(
                [(&program, results.observer(), module)],
                1,
                start + 1,
                false,
                true,
            );
            let offsets: Vec<_> = places.iter().map(|(_, span)| span.start as usize).collect();
            if name == 'q' && source != text {
                assert!(offsets.is_empty(), "rejected parameter at {offsets:?}");
            } else {
                assert_eq!(offsets, [start, text.rfind(name).unwrap()], "{source}");
            }
        }
    }
}

/// A hover's line past its width parts at its outermost lists, a `>>`
/// closing two; a spaced `<`, and a `>` that closes nothing, compare; one
/// item takes no `,`, and parts a line only when the line has no list.
#[test]
fn a_long_hover_line_parts_at_its_outermost_lists() {
    let nested = "let nested: Pair<Pair<Pair<i64, i64>, Pair<bool, bool>>, Pair<u8, u16>>";
    assert_eq!(
        markdown::peeper_block(nested),
        "```peeper\nlet nested: Pair<\n    Pair<Pair<i64, i64>, Pair<bool, bool>>,\n    \
         Pair<u8, u16>,\n>\n```\n"
    );
    let compared = "1 > 0 && 2 > 1 && (3 > 2 || 4 < 5) && 6 >= 5 && 7 <= 9 && 10 > 2";
    assert_eq!(
        markdown::peeper_block(compared),
        "```peeper\n1 > 0 && 2 > 1 && (\n    3 > 2 || 4 < 5\n) && 6 >= 5 && 7 <= 9 && 10 > 2\n```\n"
    );
    let kept = "fn Keep<T>(kept: &T, rest: ...i32) -> &T in kept { /* ... */ }";
    assert_eq!(
        markdown::peeper_block(kept),
        "```peeper\nfn Keep<T>(\n    kept: &T,\n    rest: ...i32,\n) -> &T in kept { /* ... */ }\n```\n"
    );
    let short = "let pair: (i32, bool)";
    assert_eq!(
        markdown::peeper_block(short),
        format!("```peeper\n{short}\n```\n")
    );
}

/// A hover on the `...` of a pattern that does not fit its value gives one
/// answer for the whole token, without stopping the editor.
#[test]
fn a_rest_in_a_pattern_that_does_not_fit_has_a_hover() {
    let target = Machine::named("x86_64-linux").unwrap();
    for binding in [
        ".{ x, ... } = v",
        "[x, ...] = (1, true)",
        "(x, ...) = [1, 2]",
    ] {
        let text = format!("enum E {{ A, B }} fn f(v: E) {{ let {binding}; }}");
        let program = load(&text, &[]);
        let start = text.find("...").unwrap() + 1;
        let hover = |column| super::hover(&[main_module(&program)], 1, column, target).unwrap();
        let first = hover(start);
        assert!(
            first.starts_with("```peeper\n...\n```"),
            "{binding}: {first}"
        );
        assert_eq!(hover(start + 1), first, "{binding}");
        assert_eq!(hover(start + 2), first, "{binding}");
    }
}

/// A binding a pattern borrows out of an interface is an interface
/// reference, so its methods are found from it.
#[test]
fn a_borrowed_interface_binding_hovers_its_methods() {
    let text = "iface I {
    fn m(&self),
}

fn f(t: &(I, i32)) {
    let (a, _) = t;
    a.m();
}";
    let program = load(text, &[]);
    let target = Machine::named("x86_64-linux").unwrap();
    for (line, column, shown) in [(6, 10, "let a: &I"), (7, 7, "fn m(&self)")] {
        let hover = super::hover(&[main_module(&program)], line, column, target);
        assert!(
            hover
                .as_deref()
                .is_some_and(|hover| hover.starts_with(&format!("```peeper\n{shown}\n```"))),
            "at {line}:{column}: {hover:?}"
        );
    }
}
