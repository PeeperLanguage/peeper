//! What an editor is told about the text: each name's meaning and each
//! expression's type (`editor_facts::Fact`), recorded during checking.

use ids::ConstArguments;
use ids::DeclarationCopy;
use ids::ModuleId;
use model::editor_facts::Fact;
use model::editor_facts::FactKind;
use model::program::ImportId;
use model::thir::Body;
use model::thir::Symbol;
use source::Span;

use crate::Checker;
use crate::Checking;
use crate::Context;

impl Checker<'_, '_> {
    /// Records the fact `kind` at `span` (`record`) for a query at a place
    /// (`Tables::cursor`), its only reader, so a compile keeps none.
    pub(crate) fn record_queried(&mut self, span: Span, kind: FactKind) {
        if self.tables.cursor.is_some() {
            self.record(span, kind);
        }
    }

    /// Records the fact `kind` about the text at `span` in the module being
    /// checked, under the result being built, when facts are recorded,
    /// unless this is a reread of already checked text
    /// or it is a copy (`in_copy`), whose facts are of what it is given
    /// only.
    pub(crate) fn record(&mut self, span: Span, kind: FactKind) {
        let Some(frame) = self
            .tables
            .stack
            .last()
            .filter(|_| self.tables.facts.is_some())
        else {
            return;
        };
        if matches!(frame.context, Context::Declaration) && !self.in_copy() {
            let by = (self.tables.building()).expect("a fact is found by the result being built");
            let facts = self.tables.facts.as_mut().expect("facts are recorded");
            facts.entry(by).or_default().push(Fact { span, kind });
        }
    }

    /// A constant initializer or a `where` clause owns its locals
    /// independently of the function body and any copies.
    pub(crate) fn record_declaration_body(&mut self, span: Span, body: Body) {
        if let Some((definition, offset)) = self.tables.cursor
            && self.current_declaration() == definition
            && span.start <= offset
            && offset <= span.end
            && !self.in_copy()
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
