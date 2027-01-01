//! Validate a group before restoring any member. A restored result
//! carries its diagnostics, generic uses and any requested editor facts.

use ids::{ConstArguments, ModuleId};
use model::semantic_types::{Type, TypeId};
use rustc_hash::FxHashSet;
use source::Span;

use super::{Kept, Read, Reuse, Snapshot};
use crate::{Checking, ModuleChecks, Tables};

impl Tables {
    /// Failed copies keep their diagnostics for this compile only. A function
    /// can also keep its usable parameter and result types.
    pub(super) fn copy_failed(&self, ty: TypeId) -> bool {
        ty == TypeId::INVALID
            || matches!(self.types[ty], Type::Function { .. })
                && self.types.function_signature(ty).is_none()
    }
}

impl Reuse<'_> {
    /// Validate a whole group without starting new checks out of source order.
    pub fn group_holds(
        &self,
        previous: &ModuleChecks,
        snapshot: &Snapshot,
        group: &FxHashSet<Checking>,
    ) -> bool {
        for &member in group {
            let kept = &snapshot.results[&member];
            let cycle = previous
                .diagnostics
                .for_check(member)
                .any(|diagnostic| diagnostic.code == diagnostics::CIRCULAR_DEPENDENCY);
            // A copy with an error is made again: what its use reports, as a
            // false `where`, is worked out anew (`use_copy`).
            let failed_copy = previous
                .copies
                .get(&member.copy())
                .is_some_and(|&ty| self.tables.copy_failed(ty));
            if self.tracking.has_record(self.tables, member)
                || self.text_fingerprint(member, &kept.places) != Some(kept.text)
                || cycle
                || failed_copy
            {
                return false;
            }
        }
        for &member in group {
            for (read, fingerprint) in &snapshot.results[&member].reads {
                if matches!(read, Read::Projection(_)) {
                    continue; // Its inputs are checked in this same list.
                }
                if let Read::Result(Checking::Body(copy)) = *read {
                    if !self.tracking.reused_body(self.tables, copy) {
                        return false;
                    }
                    continue;
                }
                if let Read::Result(result @ Checking::Declaration(copy)) = *read {
                    if group.contains(&result) {
                        continue;
                    }
                    // A caller must request an interrupted body again.
                    if self.tracking.interrupted(self.tables, copy) {
                        return false;
                    }
                }
                if fingerprint.is_none() || self.fingerprint(read) != *fingerprint {
                    return false;
                }
            }
        }
        true
    }

    /// Restore a validated result and return the module that now holds it.
    pub fn reuse_result(
        &mut self,
        previous: &ModuleChecks,
        snapshot: &Snapshot,
        result: Checking,
    ) -> ModuleId {
        let kept = &snapshot.results[&result];
        let places: Vec<_> = kept
            .places
            .iter()
            .map(|&(owner, _)| (owner, self.declaration_start(owner)))
            .collect();
        let relocate = |owner, span: &mut Span| {
            let Some(i) = places.iter().position(|&(id, _)| id == owner) else {
                return;
            };
            let shift = i64::from(places[i].1) - i64::from(kept.places[i].1);
            let moved = |offset: u32| {
                usize::try_from(i64::from(offset) + shift)
                    .expect("a place lies in its owner's text")
            };
            *span = Span::new(moved(span.start), moved(span.end));
        };
        let module = self.tables.restore_result(previous, result, relocate);
        if let Some(index) = self.index.as_deref_mut() {
            index.restore(self.modules, result, &|span| {
                relocate(result.definition(), span);
            });
        }
        let reads = kept.reads.iter().map(|entry| {
            if let (Read::Projection(copy), _) = *entry {
                self.tables.types.reuse_definition(copy);
            }
            entry.clone()
        });
        let kept = Kept {
            text: kept.text,
            places,
            reads: reads.collect(),
            reused: true,
        };
        let current = &mut self.tracking.modules[module.index()].snapshot;
        if let Checking::Declaration(copy) = result
            && copy.arguments == ConstArguments::NONE
            && let Some(&fingerprint) = snapshot.open_part_fingerprints.get(&copy.definition.index)
        {
            current
                .open_part_fingerprints
                .insert(copy.definition.index, fingerprint);
        }
        current.results.insert(result, kept);
        module
    }
}
