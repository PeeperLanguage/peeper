//! Temporary answers for one cursor. Imported declarations can rule out
//! a member, but their source positions belong to a different file.

use check::Checking;
use check::observe::recovery::Recovery;
use check::observe::{Event, Fact, FactKind, ProgramLifecycle, Sink};
use ids::{ConstArguments, DeclarationCopy, DefId, ModuleId};
use model::thir::{BindingSite, Body, Local, Symbol};
use rustc_hash::{FxHashMap, FxHashSet};

/// A bad field in `P<T>` fails for all copies. One that fails in
/// `P<&i32>` alone must still be offered on `P<i32>`.
#[derive(Default)]
pub(super) struct RejectedMembers {
    slots: FxHashSet<(DeclarationCopy, u32)>,
}

impl RejectedMembers {
    pub(super) fn contains(
        &self,
        definition: DefId,
        arguments: ConstArguments,
        place: u32,
    ) -> bool {
        let rejected = |arguments| {
            let owner = DeclarationCopy {
                definition,
                arguments,
            };
            self.slots.contains(&(owner, place))
        };
        rejected(arguments) || arguments != ConstArguments::NONE && rejected(ConstArguments::NONE)
    }
}

pub(super) struct Query {
    recovery: Recovery,
    keep_body_of: Option<DefId>,
    pub(super) body: Option<Body>,
    pub(super) facts: FxHashMap<Checking, Vec<Fact>>,
    pub(super) rejected: RejectedMembers,
}

impl Query {
    pub(super) fn new(module: ModuleId, offset: u32, keep_body_of: Option<DefId>) -> Self {
        Query {
            recovery: Recovery::new(module, offset),
            keep_body_of,
            body: None,
            facts: FxHashMap::default(),
            rejected: RejectedMembers::default(),
        }
    }
}

impl Sink for Query {
    fn recovery(&mut self) -> Option<&mut Recovery> {
        Some(&mut self.recovery)
    }

    fn program(&mut self) -> Option<&mut dyn ProgramLifecycle> {
        None
    }

    fn record(&mut self, by: Checking, event: Event<'_>) {
        match event {
            Event::RejectedMember(place) => {
                self.rejected.slots.insert((by.copy(), place));
            }
            _ if !self.recovery.includes(by) => {}
            Event::Source(fact) => {
                // The signature already supplies ordinary parameters.
                if matches!(
                    fact.kind,
                    FactKind::Binding {
                        local: Local::Variable(_),
                        site: BindingSite::Parameter
                    }
                ) {
                    return;
                }
                self.facts.entry(by).or_default().push(fact);
            }
            Event::Call {
                name_end,
                function,
                signature,
            } => {
                let Some(facts) = self.facts.get_mut(&by) else {
                    return;
                };
                // Arguments follow the name, even for nested calls to the same function.
                if let Some(fact) = facts.iter_mut().rfind(|fact| {
                    fact.span.end == name_end
                        && matches!(fact.kind, FactKind::Name(Symbol::Function(id)) if id == function.definition)
                }) && let Some(ty) = signature()
                {
                    fact.kind = FactKind::Copy { function, ty };
                }
            }
            Event::DeclarationBody(body) => {
                if self.keep_body_of == Some(by.definition()) {
                    self.body = Some(std::mem::take(body));
                }
            }
        }
    }

    fn discard(&mut self, by: Checking) {
        self.facts.remove(&by);
        self.recovery.discard(by);
        if let Checking::Declaration(copy) = by {
            self.rejected.slots.retain(|&(owner, _)| owner != copy);
            if Some(copy.definition) == self.keep_body_of && copy.arguments == ConstArguments::NONE
            {
                self.body = None;
            }
        }
    }
}
