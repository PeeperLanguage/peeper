//! The checker's declaration, name-table and body checks over two modules,
//! one importing the other, written in Peeper and run through the checker's
//! public calls.

use ids::{ConstArguments, DeclarationCopy, DefId, ModuleId};
use model::program;
use model::semantic_types;
use model::thir;
use tree::ast;

use super::Reported;
use super::module;
use super::reported;
use super::with_checker;
use crate::{Checker, Checking, Tables};

/// The type of every function and type declaration of `text`, as type
/// text, and the diagnostics.
fn declared_types(text: &str) -> (Vec<String>, Vec<Reported>) {
    let (found, types, reported) = with_checker(text, |checker, main| {
        let tree = &checker.modules[main.index()].ast;
        let found: Vec<semantic_types::TypeId> = tree
            .declarations()
            .enumerate()
            .map(|(index, declaration)| {
                let definition = DefId {
                    module: main,
                    index: index as u32,
                };
                // As a compile asks, so a use does not report it again.
                checker.declared_type(definition, tree.decls[declaration].name().span)
            })
            .collect();
        found
    });
    let text_of = |ty: semantic_types::TypeId| match &types[ty] {
        semantic_types::Type::Function {
            parameters, result, ..
        } => format!("fn{parameters:?} -> {result:?}"),
        other => format!("{other:?}"),
    };
    (found.into_iter().map(text_of).collect(), reported)
}

// Declarations.

#[test]
fn pending_constants_are_private_until_their_input_is_validated() {
    let (_, _, errors) = with_checker("const X = 7; const Y = X;", |checker, module| {
        let x = DefId { module, index: 0 };
        let y = DefId { module, index: 1 };
        let at = program::entry(checker.modules, x).name.span;
        checker
            .tables
            .defer_result(Checking::Declaration(DeclarationCopy {
                definition: x,
                arguments: ConstArguments::NONE,
            }));
        checker.check_declaration(y);
        for id in [x, y] {
            assert!(checker.constant(id, at).is_none());
        }
        checker
            .tables
            .finish_results(&mut Vec::new(), |_| false, |_| unreachable!());
        for id in [x, y] {
            assert!(checker.constant(id, at).is_some());
        }
    });
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn errors_are_located() {
    let (found, found_reported) = declared_types(
        "fn a(x: Missing) {}\nfn b(m: utils) {}\nfn c(r: &i32) -> &i32 in q {}\nfn e(x: i32 = 1) {}\nstruct P { x: i32 }\n#[extern(\"f\")]\nfn f(p: P);\nfn ok(p: P) -> P { return p; }\nfn g(x: a) {}\nfn h(s: string) {}\nfn i(&self) {}\nfn P::j(a: i32, mut self) {}\n",
    );
    let expected = reported(&[
        ("T0002", "unknown type `Missing`", "Missing"),
        ("T0021", "`utils` is a module, not a type", "utils"),
        ("T0002", "`q` is not a parameter", "q"),
        ("T0043", "default parameters are not supported", "1"),
        (
            "T0043",
            "`P` parameters and results of `extern` functions are not supported",
            "P",
        ),
        ("T0021", "`a` is a value, not a type", "a"),
        ("T0002", "unknown type `string`", "string"),
        (
            "P0005",
            "only a type's function takes `self`: `fn Point::name(&self)`",
            "&self",
        ),
        ("P0005", "`self` must be the first parameter", "self"),
    ]);
    assert_eq!(found_reported, expected);
    let invalid = format!("{:?}", semantic_types::TypeId::INVALID);
    assert_eq!(
        found[0],
        format!("fn[{invalid}] -> {:?}", semantic_types::TypeId::VOID),
        "an error stays inside the signature"
    );
    assert_eq!(found[3], "Invalid");
}

/// `extern` on a function is the one attribute there is.
#[test]
fn other_attributes_are_reported() {
    let (_, found_reported) = declared_types("#[inline]\nfn f();\n#[extern(\"s\")]\nstruct S {}\n");
    assert_eq!(
        found_reported,
        reported(&[
            ("P0005", "unknown attribute `inline`", "#[inline]"),
            (
                "P0005",
                "a function needs a body, or `#[extern(\"name\")]` when C defines it",
                "f"
            ),
            (
                "P0005",
                "`extern` names a C function, so only a function has it",
                "#[extern(\"s\")]"
            ),
        ])
    );
}

/// An `extern` of another shape is reported, and its function still gets
/// the C rules.
#[test]
fn a_malformed_extern_is_reported() {
    let (_, found_reported) = declared_types(
        "struct P { x: i32 }\n#[extern(1)]\nfn a();\n#[extern(\"b\", 2)]\nfn b();\n#[extern(\"c\")]\n#[extern(\"d\")]\nfn c(p: P);\n",
    );
    let shape = "write `#[extern(\"name\")]` once, with the C function's name";
    let expected = reported(&[
        ("P0005", shape, "#[extern(1)]"),
        ("P0005", shape, "#[extern(\"b\", 2)]"),
        ("P0005", shape, "#[extern(\"d\")]"),
        (
            "T0043",
            "`P` parameters and results of `extern` functions are not supported",
            "P",
        ),
    ]);
    assert_eq!(found_reported, expected);
}

// Function bodies.

/// The diagnostics of checking every function body of `text`.
fn body_reports(text: &str) -> Vec<Reported> {
    let ((), _, reported) = with_checker(text, |checker, main| {
        let tree = &checker.modules[main.index()].ast;
        for (index, declaration) in tree.declarations().enumerate() {
            let ast::Decl::Function(function) = tree.decls[declaration] else {
                continue;
            };
            let definition = DefId {
                module: main,
                index: index as u32,
            };
            checker.check_body(
                DeclarationCopy {
                    definition,
                    arguments: ConstArguments::NONE,
                },
                function.name.span,
                &mut thir::Body::default(),
            );
        }
    });
    reported
}

#[test]
fn only_valid_writes_become_assignments() {
    let source = "fn f() {
        let a = [1];
        let mut b = [2];
        let mut c: [1]?i32 = [none];
        a[0] = true;
        a[0] = 3;
        b[0] = false;
        b[a[3]] = 4;
        c[0] = a[5];
        b[0] += a[0];
        c[0] = b[0];
    }";
    let (writes, errors) = super::with_functions(source, |checker, functions| {
        let (definition, span) = functions[0];
        let mut body = thir::Body::default();
        let copy = DeclarationCopy {
            definition,
            arguments: ConstArguments::NONE,
        };
        checker.check_body(copy, span, &mut body).unwrap();
        let file = &checker.modules[definition.module.index()].ast.file;
        body.exprs
            .ids()
            .filter(|&id| matches!(body.exprs[id].kind, thir::ExprKind::Assign { .. }))
            .map(|id| file.slice(body.exprs.span(id)).to_owned())
            .collect::<Vec<_>>()
    });
    let errors: Vec<_> = errors
        .iter()
        .map(|(code, _, at)| (*code, at.as_str()))
        .collect();
    assert_eq!(
        errors,
        [
            ("T0007", "a[0]"),
            ("T0001", "true"),
            ("T0007", "a[0]"),
            ("T0001", "false"),
            ("T0004", "3"),
            ("T0004", "5")
        ]
    );
    assert_eq!(writes, ["b[0] += a[0]", "c[0] = b[0]"]);
}

#[test]
fn failed_interface_keeps_only_receivers_of_valid_methods() {
    let text = "iface I {
        fn Take(self),
        fn Read(&self),
        fn Bad(),
        fn Broken(self) -> Missing,
        fn Generic<T>(self),
        fn Wrong(n: i32)
    }";
    let (_, _, errors) = with_checker(text, |checker, module| {
        let id = DefId { module, index: 0 };
        let span = program::entry(checker.modules, id).name.span;
        let named = checker.named_type(id, span);
        let borrowed = checker.reference_type(false, named);
        assert_eq!(
            checker.declared_type(id, span),
            semantic_types::TypeId::INVALID
        );
        assert!(checker.checked_interface(named, span).is_none());
        assert!(checker.tables.types.representation(named).is_none());
        let owner = checker.tables.types.field_owner(borrowed);
        assert_eq!(checker.interface_receiver(owner, 0), Some(named));
        assert_eq!(checker.interface_receiver(owner, 1), Some(borrowed));
        for slot in 2..6 {
            assert_eq!(checker.interface_receiver(owner, slot), None);
        }
    });
    assert_eq!(errors.len(), 4, "{errors:?}");
}

#[test]
fn a_reference_to_an_open_interface_keeps_its_method_receivers() {
    let text = "iface I<T> { fn Take(self), fn Read(&self) } fn f(i: &I<i32>) {}";
    let (_, _, errors) = with_checker(text, |checker, module| {
        let mut declared = |index| {
            let id = DefId { module, index };
            checker.declared_type(id, program::entry(checker.modules, id).name.span)
        };
        let interface = declared(0);
        let signature = declared(1);
        let borrowed = checker.reference_type(false, interface);
        let semantic_types::Type::Function { parameters, .. } = &checker.tables.types[signature]
        else {
            panic!("expected a function");
        };
        let receiver = parameters[0];
        let check = |checker: &mut Checker| {
            let owner = checker.tables.types.field_owner(receiver);
            assert_eq!(checker.interface_receiver(owner, 0), Some(interface));
            assert_eq!(checker.interface_receiver(owner, 1), Some(borrowed));
        };
        check(checker);
        #[cfg(feature = "incremental")]
        {
            checker.tables.types.begin_reuse();
            checker.tables.types.reuse_definition(DeclarationCopy {
                definition: DefId { module, index: 0 },
                arguments: ConstArguments::NONE,
            });
            check(checker);
        }
    });
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn an_interface_write_still_checks_the_value_against_the_target() {
    let found = body_reports(
        "iface I { fn m(&self) }
            fn f(x: &mut I) {
                x.* = false;
            }",
    );
    let expected = reported(&[
        (
            "T0007",
            "cannot replace the whole value through an interface reference",
            "x.*",
        ),
        (
            "T0001",
            "mismatched types: expected `I`, found `bool`",
            "false",
        ),
    ]);
    assert_eq!(found, expected);
}

#[test]
fn temporaries_cannot_be_written_or_addressed() {
    let found = body_reports(
        "fn make() -> [2]i32 { return [1, 2]; }
            fn f() {
                make()[0] = 5;
                let p = @make()[0];
                let q = @5;
            }",
    );
    let expected = reported(&[
        ("T0007", "cannot assign to a temporary value", "make()[0]"),
        (
            "T0004",
            "cannot take address of a temporary value",
            "@make()[0]",
        ),
        ("T0004", "cannot take address of a temporary value", "@5"),
    ]);
    assert_eq!(found, expected);
}

/// A type another module's signature names before the type is checked is
/// a name only, and whole once checked: `main`'s body,
/// checked first, passes a struct to `utils::Show`, whose `&Shape` is not
/// checked until the conversion asks for its methods.
#[test]
fn a_type_named_before_its_check_is_whole_once_checked() {
    let utils = "fn Show(shape: &Shape) {}\niface Shape { fn Area(&self) -> i32 }";
    let main = "struct Square { side: i32 }
fn Square::Area(&self) -> i32 { return self.side; }
fn main() { let square = Square::{ side = 2 }; utils::Show(&square); }
import \"app:utils\";";
    let imports = vec![program::Import {
        kind: program::ImportKind::Declared {
            index: 0,
            name: "utils".into(),
        },
        module: ModuleId::from_index(0),
    }];
    let modules = [
        module("app:utils", utils, Vec::new()),
        module("app:main", main, imports),
    ];
    let target = machine::Machine::named("x86_64-linux").unwrap();
    let types = semantic_types::Types::new(target);
    let mut tables = Tables::new(&modules, types);
    let mut no_runs = super::NoRuns;
    let mut checker = Checker::new(&modules, &mut tables, &mut no_runs);
    let main = ModuleId::from_index(1);
    checker.begin_module(main);
    let function = DeclarationCopy {
        definition: DefId {
            module: main,
            index: 2,
        },
        arguments: ConstArguments::NONE,
    };
    let tree = &modules[1].ast;
    let name = tree.decls[tree.declarations().nth(2).unwrap()].name().span;
    checker
        .check_body(function, name, &mut thir::Body::default())
        .unwrap();
    let reported: Vec<&str> = (checker.tables.module_checks.iter())
        .flat_map(|module| module.emitted_diagnostics())
        .map(|diagnostic| diagnostic.message.as_str())
        .collect();
    assert!(reported.is_empty(), "{reported:?}");
}
