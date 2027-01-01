//! A result depends on declarations read while checking and on the
//! concrete functions its MIR names. Order both kinds of dependency
//! together so a recursive group is always reused or rebuilt as a unit.

use std::sync::Arc;

use arena::graphs;
use check::incremental::{Reuse, Snapshot};
use check::observe::Sink;
use check::{Checking, ModuleChecks, Tables};
use flow::loans;
use ids::{ConstArguments, DeclarationCopy, DefId, ModuleId};
use machine::Machine;
use model::program;
use model::program::Module;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::session::{Built, Session, has_body};
use crate::{Modules, Results};

impl Session<'_, '_> {
    /// Reuse needs access to the current program and earlier reads at the
    /// same time. Borrow them together only while validating a group.
    pub(super) fn reuse<'a>(&'a mut self, tables: &'a mut Tables) -> Reuse<'a> {
        Reuse {
            modules: self.modules,
            tables,
            tracking: self.tracking.as_mut().expect("reusing results"),
            index: self.observer.as_deref_mut().and_then(Sink::program),
        }
    }
}

#[derive(Default)]
pub(super) struct Cache {
    pub(super) modules: Vec<Option<ModuleResults>>,
    pub(super) loans: loans::Analysis,
}

impl Cache {
    /// Each module keeps only its own bodies, reads and source.
    pub(super) fn save(
        checked: impl Iterator<Item = Option<ModuleChecks>>,
        snapshots: impl Iterator<Item = Snapshot>,
        session: Session<'_, '_>,
    ) -> Self {
        let modules = checked
            .zip(snapshots.zip(session.bodies))
            .map(|(checks, (snapshot, bodies))| {
                Some(ModuleResults {
                    checks: checks?,
                    snapshot,
                    bodies,
                })
            })
            .collect();
        Cache {
            modules,
            loans: session.loans,
        }
    }
}

pub(super) struct ModuleResults {
    pub(super) checks: ModuleChecks,
    pub(super) snapshot: Snapshot,
    pub(super) bodies: FxHashMap<DeclarationCopy, Built>,
}

/// A reader reaches its declaration in source order. Once its checker
/// inputs hold, its calls can wait in dependency order for loan summaries.
pub(super) struct Reader {
    order: usize,
    group: Vec<Checking>,
}

enum GroupDecision {
    Restored,
    Rebuild,
    Wait(DeclarationCopy),
}

impl<O> Results<O> {
    /// Lets callers verify which checks were skipped across edits.
    pub fn reused(&self) -> impl Iterator<Item = DefId> + '_ {
        let (saved, all) = match &self.modules {
            Modules::Fresh(_) => (&[][..], false),
            Modules::Declarations(cache) => (cache.modules.as_slice(), false),
            Modules::WholeProgram(cache) => (cache.modules.as_slice(), true),
        };
        saved
            .iter()
            .flatten()
            .flat_map(|module| module.snapshot.reuse_status())
            .filter_map(move |(id, reused)| (all || reused).then_some(id))
    }

    /// A source object keeps its identity only with its tree and declaration slots.
    /// An edited program must revalidate the inputs of each declaration.
    pub(super) fn prepare(mut self, modules: &[Module], target: &Machine, reached: &[bool]) -> Self
    where
        O: Default,
    {
        let (Modules::Declarations(cache) | Modules::WholeProgram(cache)) = &self.modules else {
            return self.empty();
        };
        if self
            .types
            .as_ref()
            .is_none_or(|types| types.target != target)
            || cache.modules.len() > modules.len()
        {
            return self.empty();
        }
        let mut unchanged = cache.modules.len() == modules.len();
        for (index, saved) in cache.modules.iter().enumerate() {
            let Some(saved) = saved else {
                unchanged &= !reached[index];
                continue;
            };
            let file = &modules[index].ast.file;
            if saved.checks.file.disk_path() != file.disk_path()
                || saved.snapshot.resolution_changed(
                    &saved.checks,
                    modules,
                    ModuleId::from_index(index),
                )
            {
                return self.empty();
            }
            unchanged &= reached[index] && Arc::ptr_eq(&saved.checks.file, file);
        }
        self.modules = match self.modules {
            Modules::Declarations(cache) if unchanged => Modules::WholeProgram(cache),
            Modules::WholeProgram(cache) if !unchanged => Modules::Declarations(cache),
            current => current,
        };
        self.entry_error = None;
        self
    }
}

impl ModuleResults {
    fn callees(&self, result: Checking) -> &[DeclarationCopy] {
        match result {
            Checking::Declaration(_) => &[],
            Checking::Body(copy) => self.bodies.get(&copy).map_or(&[], |built| &built.calls),
        }
    }

    /// Restore independent groups first. Leave readers of a changed group
    /// for their turn in the current program, when its new result may be ready.
    pub(super) fn restore_unaffected(
        &mut self,
        tables: &mut Tables,
        session: &mut Session<'_, '_>,
        previous: &loans::Analysis,
    ) -> FxHashMap<DefId, Vec<Reader>> {
        let mut kept: Vec<_> = self.snapshot.kept_results().collect();
        kept.sort_by_key(|(result, _)| {
            (
                result.definition().index,
                result.copy().arguments.index(),
                matches!(result, Checking::Body(_)),
            )
        });
        let place: FxHashMap<_, _> = kept
            .iter()
            .enumerate()
            .map(|(place, (result, _))| (*result, place))
            .collect();
        let (results, edges): (Vec<_>, Vec<Vec<usize>>) = kept
            .into_iter()
            .map(|(result, reads)| {
                // Making a function copy schedules its body. Reuse both or
                // let the first surviving use request the copy again.
                let copy_body = match result {
                    Checking::Declaration(copy) if copy.arguments != ConstArguments::NONE => {
                        Some(Checking::Body(copy))
                    }
                    _ => None,
                };
                let bodies = self.callees(result).iter().copied().map(Checking::Body);
                let dependencies = reads
                    .chain(copy_body)
                    .chain(bodies)
                    .filter_map(|read| place.get(&read).copied())
                    .collect();
                (result, dependencies)
            })
            .unzip();
        let mut waiting = FxHashMap::default();
        let mut missing = vec![false; results.len()];
        for (order, group) in graphs::groups(&edges).into_iter().enumerate() {
            let blocked = group
                .iter()
                .any(|&i| edges[i].iter().any(|&dependency| missing[dependency]));
            let mut members: Vec<_> = group.iter().map(|&i| results[i]).collect();
            // Register each copy's module before restoring its body.
            members.sort_unstable_by_key(|member| matches!(member, Checking::Body(_)));
            if !blocked
                && matches!(
                    self.try_reuse(&members, tables, session, previous),
                    GroupDecision::Restored
                )
            {
                continue;
            }
            for i in group {
                missing[i] = true;
            }
            // Only a surviving use can request a copy again.
            if blocked
                && let Some(root) = members
                    .iter()
                    .find(|r| r.copy().arguments == ConstArguments::NONE)
            {
                waiting
                    .entry(root.definition())
                    .or_insert_with(Vec::new)
                    .push(Reader {
                        order,
                        group: members,
                    });
            }
        }
        waiting
    }

    /// A waiting caller needs its output position now, even if a callee's
    /// loan summary is still missing.
    pub(super) fn retry_readers(
        &mut self,
        readers: Vec<Reader>,
        tables: &mut Tables,
        session: &mut Session<'_, '_>,
        previous: &loans::Analysis,
    ) -> Option<(usize, usize)> {
        for reader in readers {
            if let GroupDecision::Wait(function) =
                self.try_reuse(&reader.group, tables, session, previous)
            {
                return Some((reader.order, session.defer(function)));
            }
        }
        None
    }

    /// Restore the whole group only when all its inputs are current.
    fn try_reuse(
        &mut self,
        group: &[Checking],
        tables: &mut Tables,
        session: &mut Session<'_, '_>,
        previous: &loans::Analysis,
    ) -> GroupDecision {
        let members: FxHashSet<_> = group.iter().copied().collect();
        if !session
            .reuse(tables)
            .group_holds(&self.checks, &self.snapshot, &members)
        {
            return GroupDecision::Rebuild;
        }
        self.restore(
            group,
            |callee| members.contains(&Checking::Body(callee)),
            tables,
            session,
            previous,
        )
    }

    /// Constants can request a waiting caller on demand. Retry only
    /// the remaining loan comparisons, callees before their callers.
    pub(super) fn restore_callers(
        &mut self,
        mut dependency_order: Vec<(usize, usize)>,
        tables: &mut Tables,
        session: &mut Session<'_, '_>,
        previous: &loans::Analysis,
    ) {
        session.settle_loans(tables, loans::Scope::Ready);
        dependency_order.sort_unstable_by_key(|&(order, _)| order);
        for (_, position) in dependency_order {
            let function = session.deferred[position];
            let body = Checking::Body(function);
            if !session.bodies[tables.result_module(body).index()].contains_key(&function) {
                self.restore(
                    &[body],
                    |callee| callee == function,
                    tables,
                    session,
                    previous,
                );
            }
        }
    }

    fn restore(
        &mut self,
        group: &[Checking],
        internal: impl Fn(DeclarationCopy) -> bool,
        tables: &mut Tables,
        session: &mut Session<'_, '_>,
        previous: &loans::Analysis,
    ) -> GroupDecision {
        let modules = session.modules;
        let available = |function| has_body(modules, tables, function);
        for &callee in group.iter().flat_map(|&result| self.callees(result)) {
            if internal(callee) {
                continue;
            }
            if session.loans.pending(callee, available) {
                if let [Checking::Body(function)] = group
                    && function.arguments == ConstArguments::NONE
                {
                    return GroupDecision::Wait(*function);
                }
                return GroupDecision::Rebuild;
            }
            if previous.summary(callee) != session.loans.summary(callee) {
                return GroupDecision::Rebuild;
            }
        }
        for &result in group {
            session
                .reuse(tables)
                .reuse_result(&self.checks, &self.snapshot, result);
            if let Checking::Body(function) = result {
                if let Some(mut built) = self.bodies.remove(&function) {
                    built.pending = None;
                    let module = tables.result_module(result).index();
                    session.bodies[module].insert(function, built);
                } else {
                    assert!(
                        function.arguments == ConstArguments::NONE
                            && !program::entry(modules, function.definition)
                                .copy_parameters
                                .is_empty(),
                        "only an open generic has no build result"
                    );
                }
                session.loans.restore(function, previous);
            }
        }
        GroupDecision::Restored
    }
}
