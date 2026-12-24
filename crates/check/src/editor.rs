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
use model::semantic_types;
use model::thir::Body;
use model::thir::Local;
use model::thir::Symbol;
use source::Span;

use crate::Checker;
use crate::Checking;
use crate::Tables;
use crate::builder;

impl Tables {
    /// Records facts for an editor query. Between declarations only
    /// import aliases have a meaning, so there is no body to keep.
    pub fn record_at(&mut self, cursor: Option<(DefId, u32)>) {
        self.facts.get_or_insert_default();
        self.cursor = cursor;
    }
}

impl Checker<'_, '_> {
    /// Records the fact `kind` at `span` (`record`) for a query at a place
    /// (`Tables::cursor`), its only reader, so a compile keeps none.
    pub(crate) fn record_queried(&mut self, span: Span, kind: FactKind) {
        if self.tables.cursor.is_some() {
            self.record(span, kind);
        }
    }

    /// Only the declaration's own check publishes facts for its text.
    pub(crate) fn record(&mut self, span: Span, kind: FactKind) {
        if let Some(facts) = &mut self.tables.facts
            && let Some(frame) = self.tables.stack.last()
            && frame.is_original()
        {
            facts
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
        let Some(facts) = self.tables.facts.as_mut().and_then(|all| all.get_mut(&by)) else {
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
        if let Some((definition, offset)) = self.tables.cursor
            && self.current_declaration() == definition
            && span.start <= offset
            && offset <= span.end
            && self.frame().is_original()
        {
            self.tables.declaration_body = Some(Box::new(body));
        }
    }

    /// Takes the declaration's own facts and the checked body at the cursor.
    pub fn declaration_facts(&mut self, body: &mut Body) -> Vec<Fact> {
        let Some((definition, _)) = self.tables.cursor.take() else {
            return Vec::new();
        };
        let facts = self
            .tables
            .facts
            .as_mut()
            .expect("a cursor query records facts");
        let own = DeclarationCopy {
            definition,
            arguments: ConstArguments::NONE,
        };
        if let Some(declared) = self.tables.declaration_body.take() {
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
        let mut rest: Vec<(Checking, Vec<Fact>)> = (self.tables.facts.as_mut())
            .map(|facts| (facts.extract_if(|by, _| by.definition().module == module)).collect())
            .unwrap_or_default();
        // A declaration's own facts before its body's, as they were found.
        rest.sort_unstable_by_key(|(by, _)| {
            (by.definition().index, matches!(by, Checking::Body(_)))
        });
        let checked = &self.modules[module.index()];
        let aliases = (checked.imports.iter().enumerate())
            .filter(|_| self.tables.facts.is_some())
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
        let Some(by_result) = &mut self.checker.tables.facts else {
            return;
        };
        // The signature's facts, which its own result found.
        let signature = Checking::Declaration(DeclarationCopy {
            definition,
            arguments: ConstArguments::NONE,
        });
        if let Some(facts) = by_result.get_mut(&signature) {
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
