//! What an editor is told about the text: each name's meaning and each
//! expression's type (`editor_facts::Fact`), recorded during checking.

mod names;

use ids::{ConstArguments, DeclarationCopy, DefId, ModuleId};
use model::editor_facts::{Fact, FactKind};
use model::program::{ImportId, Module};
use model::semantic_types;
use model::thir::{Body, Local, Symbol};
use rustc_hash::FxHashMap;
use source::Span;

use crate::builder;
use crate::scope;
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
    Cursor { definition: DefId, offset: u32 },
}

impl Tables {
    /// Only results approved for reuse can take facts from the previous index.
    pub fn record(&mut self, request: Request) {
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

    /// A retry must replace both the facts and any body they refer to.
    pub(super) fn discard_facts(&mut self, by: Checking) {
        let Some(capture) = &mut self.editor else {
            return;
        };
        capture.current.modules[by.definition().module.index()].remove(&by);
        if let Request::Cursor { definition, .. } = &capture.request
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

impl Checker<'_, '_> {
    /// Only a cursor query reads these facts.
    pub(crate) fn record_queried(&mut self, span: Span, kind: FactKind) {
        if let Some(capture) = &self.tables.editor
            && matches!(capture.request, Request::Cursor { .. })
        {
            self.record(span, kind);
        }
    }

    /// Only the declaration's own check publishes facts for its text.
    pub(crate) fn record(&mut self, span: Span, kind: FactKind) {
        if let Some(capture) = &mut self.tables.editor
            && let Some(frame) = self.tables.stack.last()
            && frame.is_original()
        {
            capture.current.modules[frame.result.definition().module.index()]
                .entry(frame.result)
                .or_default()
                .push(Fact { span, kind });
        }
    }

    /// Keep the arguments and signature as written at this call.
    /// Only editor facts need a separate id for a signature with aliases.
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
        let Some(capture) = &mut self.tables.editor else {
            return;
        };
        let Some(facts) = capture.current.modules[by.definition().module.index()].get_mut(&by)
        else {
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
    pub(crate) fn record_declaration_body(&mut self, span: Span, body: Body) {
        if let Some(Capture {
            request: Request::Cursor { definition, offset },
            body: kept,
            ..
        }) = self.tables.editor.as_deref_mut()
            && span.start <= *offset
            && *offset <= span.end
            && let Some(frame) = self.tables.stack.last()
            && frame.source.definition == *definition
            && frame.is_original()
        {
            *kept = Some(Box::new(body));
        }
    }

    /// Takes the declaration's own facts and the checked body at the cursor.
    pub fn declaration_facts(&mut self, body: &mut Body) -> Vec<Fact> {
        let Some(mut capture) = self.tables.editor.take() else {
            return Vec::new();
        };
        let Request::Cursor { definition, .. } = capture.request else {
            return Vec::new();
        };
        let facts = &mut capture.current.modules[definition.module.index()];
        let own = DeclarationCopy {
            definition,
            arguments: ConstArguments::NONE,
        };
        if let Some(declared) = capture.body {
            *body = *declared;
        }
        let mut found = facts
            .remove(&Checking::Declaration(own))
            .unwrap_or_default();
        found.extend(facts.remove(&Checking::Body(own)).unwrap_or_default());
        found
    }

    /// The facts of `module` no function or constant took (`declaration_facts`),
    /// by declaration: of its types and constants, and of
    /// functions with no body or no usable signature, with no name
    /// standing for a local, as no body that declares one is given; then
    /// each import's alias, naming the module the loader found for it.
    pub fn other_facts(&mut self, module: ModuleId) -> Vec<Fact> {
        let Some(capture) = &mut self.tables.editor else {
            return Vec::new();
        };
        let mut rest: Vec<_> = capture.current.modules[module.index()].drain().collect();
        // A declaration's own facts before its body's, as they were found.
        rest.sort_unstable_by_key(|(by, _)| {
            (by.definition().index, matches!(by, Checking::Body(_)))
        });
        let checked = &self.modules[module.index()];
        let aliases = (checked.imports.iter().enumerate()).filter_map(|(index, import)| {
            let alias = import.kind.declaration(&checked.ast)?.alias?;
            let resolved = ImportId {
                importer: module,
                index: index as u32,
            };
            let kind = FactKind::Name(Symbol::Module(resolved));
            Some(Fact {
                span: alias.span,
                kind,
            })
        });
        (rest.into_iter())
            .flat_map(|(_, facts)| facts)
            .filter(|fact| {
                !matches!(
                    fact.kind,
                    FactKind::Name(Symbol::Local(_)) | FactKind::BoundParameter(_)
                )
            })
            .chain(aliases)
            .collect()
    }
}

impl builder::ThirBuilder<'_, '_, '_> {
    /// Links signature facts to the parameters that actually bound in the
    /// body, in source order, and records accepted `const` value parameters
    /// that had no signature fact. Rejected parameters remain signature facts.
    pub(crate) fn record_body_parameters(&mut self, definition: DefId) {
        let Some(capture) = &mut self.checker.tables.editor else {
            return;
        };
        // The signature's facts, which its own result found.
        let signature = Checking::Declaration(DeclarationCopy {
            definition,
            arguments: ConstArguments::NONE,
        });
        if let Some(facts) = capture.current.modules[definition.module.index()].get_mut(&signature)
        {
            let variables = self
                .names
                .iter()
                .filter_map(|declared| match declared.local {
                    local @ Local::Variable(_) => Some((self.body.declared_at(local), local)),
                    Local::Constant(_) => None,
                });
            let mut variables = variables.peekable();
            for fact in facts.iter_mut() {
                if matches!(fact.kind, FactKind::Parameter { .. })
                    && let Some(&(span, local)) = variables.peek()
                    && fact.span == span
                {
                    fact.kind = FactKind::BoundParameter(local);
                    variables.next();
                }
            }
        }
        for declared in &self.names {
            if let local @ Local::Constant(_) = declared.local {
                let span = self.body.declared_at(local);
                self.checker.record(span, FactKind::BoundParameter(local));
            }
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
    let mut tables = Tables::new(&modules, types, true);
    tables.record(Request::Program(Index::default()));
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
