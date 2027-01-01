//! A result depends on declarations read while checking and on the
//! concrete functions its MIR names. Order both kinds of dependency
//! together so a recursive group is always reused or rebuilt as a unit.

mod fingerprint;
mod reuse;
mod snapshot;
mod tracking;

use std::path::PathBuf;
use std::sync::Arc;

use arena::graphs;
use check::observe::{ProgramLifecycle, Sink};
use check::{Checking, ModuleChecks, Tables};
use flow::loans;
use ids::{ConstArguments, DeclarationCopy, DefId, ModuleId};
use machine::Machine;
use model::program;
use model::program::Module;
use model::semantic_types::TypeId;
use resolve::Scope;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::session::{Built, Session, has_body};
use crate::{Modules, Results};

/// Retained inputs belong to the driver that requested reuse. They live
/// across nested checker requests, but only snapshots survive a compile.
pub(super) struct Tracking {
    modules: Box<[Dependencies]>,
    projections: FxHashMap<DeclarationCopy, FxHashSet<Read>>,
    resumed: FxHashSet<DeclarationCopy>,
}

/// Reads collected until the module finishes and can fingerprint each result.
#[derive(Default)]
struct Dependencies {
    snapshot: Snapshot,
    reads: FxHashMap<Checking, FxHashSet<Read>>,
    /// Each result walks a type's reachable declarations only once.
    read_types: FxHashSet<(Checking, TypeId)>,
}

/// Inputs needed to validate one module on the next edit. Pending
/// reads belong to this compile and never enter the snapshot.
#[derive(Default)]
struct Snapshot {
    resolution: Option<ModuleResolution>,
    results: FxHashMap<Checking, Kept>,
    /// A generic name stays the same when a field, payload or distinct target changes.
    open_part_fingerprints: FxHashMap<u32, u64>,
}

/// What one result read, kept between compiles.
struct Kept {
    /// Its source and the signatures containing its other source positions.
    text: u64,
    /// Start of each declaration containing a diagnostic, generic use or
    /// editor fact. Reuse shifts those positions when a declaration moves.
    places: Vec<(DefId, u32)>,
    /// Bodies need their own reuse check. Failed copies cannot be reused.
    /// Only comparable reads have a fingerprint.
    reads: Box<[(Read, Option<u64>)]>,
    /// Taken from a compile before, not checked in this one.
    reused: bool,
}

/// Stable identities of a module and the files its imports resolved to.
struct ModuleResolution {
    path: String,
    imports: Box<[PathBuf]>,
}

/// What a result reads, by a key that outlives a compile.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Read {
    /// A declaration's type, signature or value, or a body needed at compile time.
    Result(Checking),
    /// Restore the definition of `Number<T>` alongside its declaration or
    /// the reader that supplied its open arguments.
    Projection(DeclarationCopy),
    /// The declaration's own name still finds it in this scope.
    Found(Scope, DefId),
    /// A miss, import or enum case needs the spelling to look it up again.
    Name(Scope, Box<str>),
    /// Suggestions and alias selection depend on the full set of names.
    Names(Scope),
}

/// The driver can validate and restore results only when it owns a
/// dependency collection. No evaluation or new checks happen here.
pub(super) struct Reuse<'a> {
    modules: &'a [Module],
    tables: &'a mut Tables,
    tracking: &'a mut Tracking,
    index: Option<&'a mut dyn ProgramLifecycle>,
}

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

impl Modules {
    /// Each module keeps only its own bodies, reads and source.
    pub(super) fn finish(
        checked: impl Iterator<Item = Option<ModuleChecks>>,
        session: Session<'_, '_>,
    ) -> Self {
        let Some(tracking) = session.tracking else {
            return Modules::Fresh(checked.collect());
        };
        let modules = checked
            .zip(tracking.modules.into_iter().zip(session.bodies))
            .map(|(checks, (inputs, bodies))| {
                Some(ModuleResults {
                    checks: checks?,
                    snapshot: inputs.snapshot,
                    bodies,
                })
            })
            .collect();
        Modules::Declarations(Cache {
            modules,
            loans: session.loans,
        })
    }
}

pub(super) struct ModuleResults {
    pub(super) checks: ModuleChecks,
    snapshot: Snapshot,
    bodies: FxHashMap<DeclarationCopy, Built>,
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
            .flat_map(|module| &module.snapshot.results)
            .filter_map(move |(result, kept)| (all || kept.reused).then_some(result.definition()))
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
        let mut entries: Vec<_> = self.snapshot.results.iter().collect();
        entries.sort_by_key(|(result, _)| {
            (
                result.definition().index,
                result.copy().arguments.index(),
                matches!(result, Checking::Body(_)),
            )
        });
        let place: FxHashMap<_, _> = entries
            .iter()
            .enumerate()
            .map(|(place, (result, _))| (**result, place))
            .collect();
        let (results, edges): (Vec<_>, Vec<Vec<usize>>) = entries
            .into_iter()
            .map(|(&result, kept)| {
                // Name lookups use the current program. Only checks add graph edges.
                let reads = kept.reads.iter().filter_map(|(read, _)| match *read {
                    Read::Result(result) => Some(result),
                    Read::Projection(_) | Read::Found(..) | Read::Name(..) | Read::Names(..) => {
                        None
                    }
                });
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
            let module = session
                .reuse(tables)
                .reuse_result(&self.checks, &self.snapshot, result);
            if let Checking::Body(function) = result {
                if let Some(mut built) = self.bodies.remove(&function) {
                    built.pending = None;
                    session.bodies[module.index()].insert(function, built);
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
