//! What an editor is told about the text: each name's meaning and each
//! expression's type (`editor_facts::Fact`), recorded during checking.

mod names;

use ids::ConstArguments;
use ids::DeclarationCopy;
use ids::DefId;
use ids::ModuleId;
use model::editor_facts::Fact;
use model::editor_facts::FactKind;
use model::program::ImportId;
use model::program::Module;
use model::semantic_types;
use model::thir::Body;
use model::thir::Local;
use model::thir::Symbol;
use source::Span;

use crate::Checker;
use crate::Checking;
use crate::ModuleChecks;
use crate::Tables;
use crate::builder;
use crate::scope;

pub(super) enum Capture {
    Disabled,
    Program,
    Cursor {
        definition: DefId,
        offset: u32,
        /// Only a cursor query needs locals from a constant or a `where` clause.
        body: Option<Box<Body>>,
    },
}

impl Tables {
    /// Record the program's facts. A cursor inside a declaration also
    /// needs its local body and the types of patterns and receivers.
    pub fn record_at(&mut self, cursor: Option<(DefId, u32)>) {
        self.editor = match cursor {
            None => Capture::Program,
            Some((definition, offset)) => Capture::Cursor {
                definition,
                offset,
                body: None,
            },
        };
    }

    /// A retry must replace both the facts and any body they refer to.
    pub(super) fn discard_facts(&mut self, by: Checking) {
        self.module_checks[by.definition().module.index()]
            .facts
            .remove(&by);
        if let Capture::Cursor {
            definition, body, ..
        } = &mut self.editor
            && let Checking::Declaration(copy) = by
            && copy.definition == *definition
            && copy.arguments == ConstArguments::NONE
        {
            *body = None;
        }
    }
}

impl ModuleChecks {
    /// Each recorded fact with the signature or body that found it.
    pub fn facts(&self) -> impl Iterator<Item = (Checking, &Fact)> {
        self.facts
            .iter()
            .flat_map(|(&by, facts)| facts.iter().map(move |fact| (by, fact)))
    }

    pub(super) fn restore_facts(
        &mut self,
        modules: &[Module],
        previous: &ModuleChecks,
        by: Checking,
        relocate: impl Fn(&mut Span),
    ) {
        let Some(mut facts) = previous.facts.get(&by).cloned() else {
            return;
        };
        for fact in &mut facts {
            relocate(&mut fact.span);
            match &mut fact.kind {
                FactKind::Name(Symbol::TypeArgument { declared, .. }) => relocate(declared),
                FactKind::Name(Symbol::Module(import)) => {
                    // Reuse checked the target, but the alias can move to another slot.
                    let name = self.file.slice(fact.span);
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
        self.facts.insert(by, facts);
    }
}

impl Checker<'_, '_> {
    /// Only a cursor query reads these facts.
    pub(crate) fn record_queried(&mut self, span: Span, kind: FactKind) {
        if matches!(self.tables.editor, Capture::Cursor { .. }) {
            self.record(span, kind);
        }
    }

    /// Only the declaration's own check publishes facts for its text.
    pub(crate) fn record(&mut self, span: Span, kind: FactKind) {
        if !matches!(self.tables.editor, Capture::Disabled)
            && let Some(frame) = self.tables.stack.last()
            && frame.is_original()
        {
            self.tables.module_checks[frame.result.definition().module.index()]
                .facts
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
        let Some(facts) = self.tables.module_checks[by.definition().module.index()]
            .facts
            .get_mut(&by)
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
        if let Capture::Cursor {
            definition,
            offset,
            body: kept,
        } = &mut self.tables.editor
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
        let Capture::Cursor {
            definition,
            body: declared,
            ..
        } = std::mem::replace(&mut self.tables.editor, Capture::Disabled)
        else {
            return Vec::new();
        };
        let facts = &mut self.tables.module_checks[definition.module.index()].facts;
        let own = DeclarationCopy {
            definition,
            arguments: ConstArguments::NONE,
        };
        if let Some(declared) = declared {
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
        let mut rest: Vec<_> = self.tables.module_checks[module.index()]
            .facts
            .drain()
            .collect();
        // A declaration's own facts before its body's, as they were found.
        rest.sort_unstable_by_key(|(by, _)| {
            (by.definition().index, matches!(by, Checking::Body(_)))
        });
        let checked = &self.modules[module.index()];
        let aliases = (checked.imports.iter().enumerate())
            .filter(|_| !matches!(self.tables.editor, Capture::Disabled))
            .filter_map(|(index, import)| {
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
        if matches!(self.checker.tables.editor, Capture::Disabled) {
            return;
        }
        // The signature's facts, which its own result found.
        let signature = Checking::Declaration(DeclarationCopy {
            definition,
            arguments: ConstArguments::NONE,
        });
        if let Some(facts) = self.checker.tables.module_checks[definition.module.index()]
            .facts
            .get_mut(&signature)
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
