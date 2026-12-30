//! A result depends on declarations read while checking and on the
//! concrete functions its MIR names. Order both kinds of dependency
//! together so a recursive group is always reused or rebuilt as a unit.

use std::sync::Arc;

use arena::graphs;
use check::{Checker, Checking, Tables};
use flow::loans;
use ids::{ConstArguments, DeclarationCopy, DefId, ModuleId};
use machine::Machine;
use model::program;
use model::program::Module;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::session::Session;
use crate::session::has_body;
use crate::{ModuleResults, Results, ReuseMode};

/// A reader reaches its declaration in source order. Once its checker
/// inputs hold, its calls can wait in dependency order for loan summaries.
pub(super) struct Reader {
    pub(super) order: usize,
    pub(super) group: Vec<Checking>,
}

pub(super) enum GroupDecision {
    Restored,
    Rebuild,
    Wait(DeclarationCopy),
}

impl Results {
    /// The loader keeps the same source object only with its tree and
    /// declaration slots. A closed file can keep its slot without a check.
    pub(super) fn reuse_for(
        &self,
        modules: &[Module],
        target: &Machine,
        reached: &[bool],
    ) -> ReuseMode {
        let Some(types) = &self.types else {
            return ReuseMode::Disabled;
        };
        if self.reuse == ReuseMode::Disabled
            || types.target != target
            || self.modules.len() > modules.len()
        {
            return ReuseMode::Disabled;
        }
        let mut unchanged = self.modules.len() == modules.len();
        for (index, cached) in self.modules.iter().enumerate() {
            let Some(cached) = cached else {
                unchanged &= !reached[index];
                continue;
            };
            let checks = &cached.checks;
            let file = &modules[index].ast.file;
            if checks.file.path != file.path
                || checks.resolution_changed(modules, ModuleId::from_index(index))
            {
                return ReuseMode::Disabled;
            }
            unchanged &= reached[index] && Arc::ptr_eq(&checks.file, file);
        }
        if unchanged {
            ReuseMode::WholeProgram
        } else {
            ReuseMode::Declarations
        }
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
        session: &mut Session<'_>,
        previous: &loans::Analysis,
    ) -> FxHashMap<DefId, Vec<Reader>> {
        let mut kept: Vec<_> = self.checks.kept_results().collect();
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

    /// Restore the whole group only when all its inputs are current.
    pub(super) fn try_reuse(
        &mut self,
        group: &[Checking],
        tables: &mut Tables,
        session: &mut Session<'_>,
        previous: &loans::Analysis,
    ) -> GroupDecision {
        let modules = session.modules();
        let members: FxHashSet<_> = group.iter().copied().collect();
        if !Checker::new(modules, tables, session).group_holds(&self.checks, &members) {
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
        session: &mut Session<'_>,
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
        session: &mut Session<'_>,
        previous: &loans::Analysis,
    ) -> GroupDecision {
        let modules = session.modules();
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
            Checker::new(modules, tables, session).reuse_result(&self.checks, result);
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
