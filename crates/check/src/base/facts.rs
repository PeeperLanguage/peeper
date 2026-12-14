//! What an editor is told about the text: each name's meaning and each
//! expression's type (`editor_facts::Fact`), recorded while an editor's checker
//! (`Checker::new`) checks.

use ids::ConstArguments;
use ids::DeclarationCopy;
use ids::DefId;
use ids::ModuleId;
use model::editor_facts::Fact;
use model::editor_facts::FactKind;
use model::program::ImportId;
use model::thir::Body;
use model::thir::Symbol;
use source::Span;

use crate::Checker;
use crate::Checking;

impl Checker<'_, '_> {
    /// Records the fact `kind` about the text at `span` in the module being
    /// checked, under the result being built, when facts are recorded
    /// (`new`), unless its declaration's are not (`Frame::records_facts`)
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
        if frame.records_facts && !self.in_copy() {
            let by = (self.tables.building()).expect("a fact is found by the result being built");
            let facts = self.tables.facts.as_mut().expect("facts are recorded");
            facts.entry(by).or_default().push(Fact { span, kind });
        }
    }

    /// The facts found in the text of `function`, its signature's and its
    /// body's, which declares each local they name, as its `where` does
    /// (`constraints_hold`); none for a copy, which records none and whose
    /// body is not the one they name.
    pub fn function_facts(&mut self, function: DeclarationCopy) -> Vec<Fact> {
        let Some(facts) = self.tables.facts.as_mut() else {
            return Vec::new();
        };
        if function.arguments != ConstArguments::NONE {
            return Vec::new();
        }
        let mut signature = facts
            .remove(&Checking::Declaration(function))
            .unwrap_or_default();
        signature.extend(facts.remove(&Checking::Body(function)).unwrap_or_default());
        signature
    }

    /// The facts found in the text of the module constant `definition`, and
    /// the body its value was checked in, which declares each local they
    /// name; none before its check.
    pub fn constant_facts(&mut self, definition: DefId) -> (Vec<Fact>, Body) {
        let own = Checking::Declaration(DeclarationCopy {
            definition,
            arguments: ConstArguments::NONE,
        });
        let facts = (self.tables.facts.as_mut())
            .and_then(|facts| facts.remove(&own))
            .unwrap_or_default();
        let body = self.tables.constant_bodies.remove(&definition);
        (facts, body.unwrap_or_default())
    }

    /// The facts of `module` no function or constant took (`function_facts`,
    /// `constant_facts`), by declaration: of its types and constants, and of
    /// functions with no body or an error in their signature, with no name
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
