//! What an editor is told about the text: each name's meaning and each
//! expression's type (`editor_facts::Fact`), recorded during checking.

mod names;

use arena::List;
use ids::{ConstArguments, DeclarationCopy, DefId, ModuleId};
use model::editor_facts::{Fact, FactKind};
use model::program::Module;
use model::semantic_types;
use model::thir::{BindingSite, Body, Local, Symbol};
use rustc_hash::FxHashMap;
use source::Span;
use tree::ast;

use crate::builder::ThirBuilder;
use crate::scope;
use crate::stack::Frame;
use crate::{Checker, Checking, Tables};

/// Facts for source queries, grouped by the check that can replace them.
/// A compile without a reader never allocates the per-module maps.
#[derive(Default)]
pub struct Index {
    modules: Box<[FxHashMap<Checking, Vec<Fact>>]>,
}

impl Index {
    /// A module's facts in their original results, or all reached modules.
    pub fn facts(&self, only: Option<ModuleId>) -> impl Iterator<Item = (Checking, &Fact)> {
        let modules = match only {
            Some(id) => self
                .modules
                .get(id.index()..=id.index())
                .unwrap_or_default(),
            None => &self.modules,
        };
        modules
            .iter()
            .flatten()
            .flat_map(|(&by, facts)| facts.iter().map(move |fact| (by, fact)))
    }
}

pub(super) struct Capture {
    current: Index,
    request: Request,
    body: Option<Box<Body>>,
}

pub enum Request {
    Program(Index),
    /// Only a query inside a constant initializer or `where` needs its locals.
    Query {
        keep_body_of: Option<DefId>,
    },
}

impl Tables {
    /// Only the declaration's own check publishes facts for its text.
    fn capture(&mut self) -> Option<(&mut Capture, &Frame)> {
        let capture = self.editor.as_deref_mut()?;
        let frame = self.stack.last().filter(|frame| frame.is_original())?;
        Some((capture, frame))
    }

    /// Only results approved for reuse can take facts from the previous index.
    pub fn record_facts(&mut self, request: Request) {
        self.editor = Some(Box::new(Capture {
            current: Index {
                modules: self
                    .module_checks
                    .iter()
                    .map(|_| FxHashMap::default())
                    .collect(),
            },
            request,
            body: None,
        }));
    }

    pub fn take_index(&mut self) -> Option<Index> {
        self.editor.take().map(|capture| capture.current)
    }

    /// Finish a source query. The declaration body, when present, has
    /// different locals from the function body returned by checking.
    pub fn take_module_facts(
        &mut self,
        module: ModuleId,
    ) -> (FxHashMap<Checking, Vec<Fact>>, Option<Box<Body>>) {
        let mut capture = self.editor.take().expect("a query requested source facts");
        let facts = std::mem::take(&mut capture.current.modules[module.index()]);
        (facts, capture.body)
    }

    /// A retry must replace both the facts and any body they refer to.
    pub(super) fn discard_facts(&mut self, by: Checking) {
        let Some(capture) = &mut self.editor else {
            return;
        };
        capture.current.modules[by.definition().module.index()].remove(&by);
        if let Request::Query {
            keep_body_of: Some(definition),
        } = &capture.request
            && let Checking::Declaration(copy) = by
            && copy.definition == *definition
            && copy.arguments == ConstArguments::NONE
        {
            capture.body = None;
        }
    }

    /// Reuse decisions for this module are final. Release the facts of
    /// changed declarations before checking the next module.
    pub(super) fn release_previous_facts(&mut self, module: ModuleId) {
        if let Some(capture) = &mut self.editor
            && let Request::Program(previous) = &mut capture.request
            && let Some(old) = previous.modules.get_mut(module.index())
        {
            *old = FxHashMap::default();
        }
    }

    pub(super) fn restore_facts(
        &mut self,
        modules: &[Module],
        by: Checking,
        relocate: impl Fn(&mut Span),
    ) {
        let Some(Capture {
            current,
            request: Request::Program(previous),
            ..
        }) = self.editor.as_deref_mut()
        else {
            return;
        };
        let module = by.definition().module.index();
        let Some(mut facts) = previous.modules[module].remove(&by) else {
            return;
        };
        for fact in &mut facts {
            relocate(&mut fact.span);
            match &mut fact.kind {
                FactKind::Name(Symbol::TypeArgument { declared, .. }) => relocate(declared),
                FactKind::Name(Symbol::Module(import)) => {
                    // Reuse checked the target, but the alias can move to another slot.
                    let name = modules[module].ast.file.slice(fact.span);
                    let imports = &modules[import.importer.index()].imports;
                    if imports
                        .get(import.index as usize)
                        .and_then(|slot| slot.name())
                        == Some(name)
                    {
                        continue;
                    }
                    let Some(Symbol::Module(current)) =
                        scope::name_of(modules, import.importer, scope::Owner::Module, name)
                    else {
                        unreachable!("a reused import still resolves to the same module")
                    };
                    *import = current;
                }
                _ => {}
            }
        }
        current.modules[module].insert(by, facts);
    }
}

impl ThirBuilder<'_, '_, '_> {
    /// The `where` check has separate locals. Names after `in` refer to
    /// the parameters accepted in the body.
    pub(crate) fn record_origins(&mut self, origins: List<ast::Name>) {
        if origins.is_empty() || self.checker.tables.capture().is_none() {
            return;
        }
        let tree = &self.checker.module().ast;
        for origin in tree.children.lists.items(origins) {
            let span = tree.children.names.span(origin);
            if let Some(binding) = self.local_binding(tree.file.slice(span)) {
                self.checker
                    .record(span, FactKind::BoundParameter(binding.local));
            }
        }
    }
}

impl Checker<'_, '_> {
    /// A type parameter's declaration means what its uses do (`resolve_global`).
    pub(crate) fn record_type_parameters(&mut self, parameters: &[Option<Span>]) {
        if parameters.is_empty() {
            return;
        }
        let Some((_, frame)) = self.tables.capture() else {
            return;
        };
        let arguments = frame.source.arguments;
        for (place, &declared) in parameters.iter().enumerate() {
            if let Some(declared) = declared
                && let semantic_types::ConstArgument::Type(ty) =
                    self.tables.types.arguments(arguments)[place]
            {
                let symbol = Symbol::TypeArgument { ty, declared };
                self.record(declared, FactKind::Name(symbol));
            }
        }
    }

    pub(crate) fn record(&mut self, span: Span, kind: FactKind) {
        let Some((capture, frame)) = self.tables.capture() else {
            return;
        };
        let query = matches!(capture.request, Request::Query { .. });
        if !query && !kind.is_name() {
            return;
        }
        // The body owns parameter bindings, not `where`. Cursor queries
        // already have the ordinary parameters from the signature.
        if let FactKind::Binding {
            local,
            site: BindingSite::Parameter,
        } = kind
            && (!matches!(frame.result, Checking::Body(_))
                || query && matches!(local, Local::Variable(_)))
        {
            return;
        }
        capture.current.modules[frame.result.definition().module.index()]
            .entry(frame.result)
            .or_default()
            .push(Fact { span, kind });
    }

    /// Hover needs the caller's aliases. The program index only needs
    /// the function's declaration, already recorded at name resolution.
    pub(crate) fn record_copy(
        &mut self,
        name_end: u32,
        copy: DeclarationCopy,
        signature: semantic_types::TypeId,
        named: Option<&semantic_types::Type>,
    ) {
        let frame = self.frame();
        if frame.source.arguments != ConstArguments::NONE {
            return;
        }
        let by = frame.result;
        let Some(Capture {
            request: Request::Query { .. },
            current,
            ..
        }) = self.tables.editor.as_deref_mut()
        else {
            return;
        };
        let Some(facts) = current.modules[by.definition().module.index()].get_mut(&by) else {
            return; // none are recorded
        };
        if self.tables.types.signature_failed(signature) {
            return;
        }
        // The facts of the call's arguments were recorded after its name's.
        if let Some(fact) = facts.iter_mut().rfind(|fact| {
            fact.span.end == name_end
                && matches!(fact.kind, FactKind::Name(Symbol::Function(id)) if id == copy.definition)
        }) {
            fact.kind = FactKind::Copy {
                function: copy,
                ty: named.map_or(signature, |ty| self.tables.types.intern(ty.clone())),
            };
        }
    }

    /// A constant initializer or a `where` clause owns its locals
    /// independently of the function body and any copies.
    pub(crate) fn record_declaration_body(&mut self, body: Body) {
        if let Some(Capture {
            request: Request::Query {
                keep_body_of: Some(definition),
            },
            body: kept,
            ..
        }) = self.tables.editor.as_deref_mut()
            && let Some(frame) = self.tables.stack.last()
            && frame.source.definition == *definition
            && frame.is_original()
        {
            *kept = Some(Box::new(body));
        }
    }
}

#[test]
fn reusable_checks_keep_facts_without_declaration_bodies() {
    use crate::testing;

    let text = "const Limit = 1;
fn Above(const n: i32, const limit: i32) -> bool { n > limit }
fn Keep(const n: i32) -> i32 where n: Above(Limit) { n }";
    let modules = [testing::module("app:main", text, Vec::new())];
    let target = machine::Machine::named("x86_64-linux").unwrap();
    let types = semantic_types::Types::new(target);
    let mut tables = Tables::new(&modules, types);
    tables.track_dependencies();
    tables.record_facts(Request::Program(Index::default()));
    let mut no_runs = testing::NoRuns;
    let mut checker = Checker::new(&modules, &mut tables, &mut no_runs);
    let main = ModuleId::from_index(0);
    checker.begin_module(main);
    for (index, _) in modules[0].declarations.in_order() {
        checker.check_declaration(DefId {
            module: main,
            index,
        });
    }
    assert!(checker.tables.editor.as_ref().unwrap().body.is_none());
    checker.finish_module(main);
    let checked = &tables.module_checks[0];
    assert!(checked.emitted_diagnostics().is_empty());
    let limit = text.rfind("Limit").unwrap() as u32;
    let index = tables.take_index().unwrap();
    assert!(index.facts(None).any(|(_, fact)| fact.span.start == limit));
}

#[test]
fn result_origins_name_the_body_parameters_in_written_order() {
    use crate::testing;

    let text = "fn Pick<T>(a: &T, b: &T) -> &T in (b, a) { return a; }";
    let ((), errors) = testing::with_functions(text, |checker, functions| {
        checker
            .tables
            .record_facts(Request::Program(Index::default()));
        let (definition, span) = functions[0];
        let copy = DeclarationCopy {
            definition,
            arguments: ConstArguments::NONE,
        };
        let mut body = Body::default();
        checker.check_body(copy, span, &mut body).unwrap();
        let index = checker.tables.take_index().unwrap();
        let file = &checker.modules[definition.module.index()].ast.file;
        let names = index.facts(None).filter_map(|(by, fact)| {
            let FactKind::BoundParameter(local) = fact.kind else {
                return None;
            };
            assert_eq!(by, Checking::Body(copy));
            Some((file.slice(fact.span), file.slice(body.declared_at(local))))
        });
        assert!(names.eq([("b", "b"), ("a", "a"), ("a", "a")]));
    });
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn program_facts_name_the_same_function_across_generic_calls() {
    use crate::testing;

    let text = "type Length = i32;
fn Id<T>(x: T) -> T { return x; }
fn main() { let pair = (1, 2); Id::<Length>(Id(pair.0)); }";
    let ((), errors) = testing::with_functions(text, |checker, functions| {
        checker
            .tables
            .record_facts(Request::Program(Index::default()));
        let (definition, span) = functions[1];
        let main = DeclarationCopy {
            definition,
            arguments: ConstArguments::NONE,
        };
        checker
            .check_body(main, span, &mut Body::default())
            .unwrap();
        let index = checker.tables.take_index().unwrap();
        let calls = index.facts(None).filter_map(|(_, fact)| match fact.kind {
            FactKind::Name(Symbol::Function(id)) => Some(id),
            FactKind::Copy { .. }
            | FactKind::Literal(_)
            | FactKind::MemberOf(_)
            | FactKind::Part { .. } => {
                panic!("program index kept cursor detail {fact:?}")
            }
            _ => None,
        });
        assert!(calls.eq([functions[0].0; 2]));
    });
    assert!(errors.is_empty(), "{errors:?}");
}
