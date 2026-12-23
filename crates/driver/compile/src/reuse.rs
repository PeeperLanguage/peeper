//! A result depends on declarations read while checking and on the
//! concrete functions its MIR names. Order both kinds of dependency
//! together so a recursive group is always reused or rebuilt as a unit.

use std::sync::Arc;

use arena::graphs;
use check::Checker;
use check::Checking;
use check::Tables;
use flow::loans;
use ids::ConstArguments;
use ids::DeclarationCopy;
use ids::ModuleId;
use machine::Machine;
use model::program::Module;
use model::thir;
use rustc_hash::FxHashMap;
use rustc_hash::FxHashSet;

use crate::CheckedFunction;
use crate::ModuleResults;
use crate::Results;
use crate::Reuse;
use crate::build_pending_copies;
use crate::compile_declaration;
use crate::session::Session;
use crate::session::has_body;

impl Results {
    /// The loader keeps the same source object only with its tree and
    /// declaration slots. A closed file can keep its slot without a check.
    pub(super) fn reuse_for(
        &self,
        modules: &[Module],
        target: &Machine,
        reached: &[bool],
    ) -> Reuse {
        let Some(types) = &self.types else {
            return Reuse::Disabled;
        };
        if self.reuse == Reuse::Disabled
            || types.target != target
            || self.modules.len() > modules.len()
        {
            return Reuse::Disabled;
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
                return Reuse::Disabled;
            }
            unchanged &= reached[index] && Arc::ptr_eq(&checks.file, file);
        }
        if unchanged {
            Reuse::WholeProgram
        } else {
            Reuse::Declarations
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

    /// Other modules are already settled in import order. Only edges
    /// within this module participate in its groups.
    fn kept_groups(&self) -> impl Iterator<Item = Vec<Checking>> + use<> {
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
        graphs::groups(&edges).into_iter().map(move |mut group| {
            // Register each copy's module before restoring its body.
            group.sort_unstable_by_key(|&place| matches!(results[place], Checking::Body(_)));
            group.into_iter().map(|place| results[place]).collect()
        })
    }

    /// Reads inside a cycle hold together. Outside it, the current
    /// declarations and the effects of every callee must both agree.
    fn can_reuse(
        &self,
        group: &[Checking],
        tables: &mut Tables,
        session: &mut Session<'_>,
        previous: &loans::Analysis,
    ) -> bool {
        let modules = session.modules();
        let members: FxHashSet<_> = group.iter().copied().collect();
        if !Checker::new(modules, tables, session).group_holds(&self.checks, &members) {
            return false;
        }
        let available = |function| has_body(modules, tables, function);
        let mut calls = group.iter().flat_map(|&result| self.callees(result));
        calls.all(|&callee| {
            members.contains(&Checking::Body(callee))
                || (!session.loans.pending(callee, available)
                    && previous.summary(callee) == session.loans.summary(callee))
        })
    }
}

/// Reuse a whole group or recheck it before its callers. A body kept
/// after a failed check still carries the calls that can clear its errors.
pub(super) fn settle_kept(
    tables: &mut Tables,
    session: &mut Session<'_>,
    mut cached: ModuleResults,
    previous: &loans::Analysis,
    thir: &mut thir::Body,
    use_output: &mut Option<&mut dyn FnMut(CheckedFunction)>,
) {
    let modules = session.modules();
    for group in cached.kept_groups() {
        if cached.can_reuse(&group, tables, session, previous) {
            for result in group {
                Checker::new(modules, tables, session).reuse_result(&cached.checks, result);
                if let Checking::Body(function) = result {
                    if let Some(mut built) = cached.bodies.remove(&function) {
                        built.thir = None;
                        let module = tables.result_module(result).index();
                        session.bodies[module].insert(function, built);
                    }
                    session.loans.restore(function, previous);
                }
            }
            continue;
        }
        for result in group {
            if result.copy().arguments != ConstArguments::NONE {
                continue;
            }
            match result {
                Checking::Body(copy) => {
                    let definition = copy.definition;
                    let module = &modules[definition.module.index()];
                    let Some(entry) = module.declarations.get(definition.index) else {
                        continue; // the edit removed this declaration
                    };
                    compile_declaration(tables, session, definition, entry, thir, use_output);
                }
                Checking::Declaration(copy) => {
                    Checker::new(modules, tables, session).check_declaration(copy.definition);
                }
            }
        }
        // Later groups can reuse their callers if the new loans are unchanged.
        build_pending_copies(tables, session, thir, use_output);
    }
}
