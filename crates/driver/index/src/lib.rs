//! Source names retained across program checks.

use check::Checking;
use check::observe::recovery::Recovery;
use check::observe::{Event, Fact, FactKind, Observations, ProgramLifecycle, Sink};
use ids::ModuleId;
use model::program::Module;
use model::thir::Symbol;
use resolve::Scope;
use rustc_hash::FxHashMap;
use source::Span;

/// Group facts by the check that can replace them, including after an edit.
#[derive(Default)]
pub struct Index {
    modules: Box<[FxHashMap<Checking, Vec<Fact>>]>,
    previous: Box<[FxHashMap<Checking, Vec<Fact>>]>,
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

impl Observations for Index {
    fn begin_check(&mut self, modules: usize) -> Option<&mut dyn Sink> {
        self.previous = std::mem::take(&mut self.modules);
        self.modules = (0..modules).map(|_| FxHashMap::default()).collect();
        Some(self)
    }
}

impl Sink for Index {
    fn record(&mut self, by: Checking, event: Event<'_>) {
        match event {
            Event::Source(fact) => {
                if fact.is_name() {
                    self.modules[by.definition().module.index()]
                        .entry(by)
                        .or_default()
                        .push(fact);
                }
            }
            Event::Call { .. } | Event::RejectedMember(_) | Event::DeclarationBody(_) => {}
        }
    }

    fn discard(&mut self, by: Checking) {
        self.modules[by.definition().module.index()].remove(&by);
    }

    fn recovery(&mut self) -> Option<&mut Recovery> {
        None
    }

    fn program(&mut self) -> Option<&mut dyn ProgramLifecycle> {
        Some(self)
    }
}

impl ProgramLifecycle for Index {
    fn restore(&mut self, modules: &[Module], by: Checking, relocate: &dyn Fn(&mut Span)) {
        let module = by.definition().module.index();
        let Some(mut facts) = self.previous[module].remove(&by) else {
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
                        resolve::untracked(modules).lookup(Scope::Module(import.importer), name)
                    else {
                        unreachable!("a reused import still resolves to the same module")
                    };
                    *import = current;
                }
                _ => {}
            }
        }
        self.modules[module].insert(by, facts);
    }

    /// Release changed declarations as soon as this module has settled.
    fn finish_module(&mut self, module: ModuleId) {
        if let Some(old) = self.previous.get_mut(module.index()) {
            *old = FxHashMap::default();
        }
    }

    /// Release the old module slots, including those no longer reachable.
    fn finish(&mut self) {
        self.previous = Box::default();
    }
}
