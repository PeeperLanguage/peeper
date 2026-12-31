//! Validate a group before restoring any member. A restored result
//! carries its diagnostics, generic uses and any requested editor facts.

use diagnostics::Diagnostic;
use ids::{ConstArguments, DefId};
use model::semantic_types::{Type, TypeId};
use rustc_hash::FxHashSet;
use source::{Origin, Owner, Span};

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

impl Reuse<'_, '_> {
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

    /// Takes `result` from `previous` whole: its type or constant, what it
    /// found, each place moved as its declaration moved since, and what it
    /// read. Only a fresh check finds a place anew.
    pub fn reuse_result(&mut self, previous: &ModuleChecks, snapshot: &Snapshot, result: Checking) {
        // A kept copy joins this compile's table, kept by the module whose
        // results are settled, before anything asks for its module.
        if let Checking::Declaration(copy) = result {
            self.tables.types.reuse_definition(copy);
            if copy.arguments != ConstArguments::NONE {
                // A restored copy starts its own expansion, without a caller.
                let root = self.tables.expansion(copy, None);
                self.tables.insert_copy(copy, root);
            }
        }
        let kept = &snapshot.results[&result];
        let mut places = Vec::with_capacity(kept.places.len());
        let mut shifts = Vec::with_capacity(kept.places.len());
        for &(definition, then) in &kept.places {
            let now = self.declaration_start(definition);
            places.push((definition, now));
            shifts.push((definition, i64::from(now) - i64::from(then)));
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
        let module = self.tables.result_module(result).index();
        if let Some(observer) = self.observer.as_deref_mut() {
            observer.restore(self.modules, result, &|span| {
                move_span(result.definition(), span, &shifts);
            });
        }
        let checks = &mut self.tables.module_checks[module];
        let current = &mut self.tracking.modules[module].snapshot;
        match result {
            Checking::Declaration(copy) if copy.arguments == ConstArguments::NONE => {
                let slot = copy.definition.index;
                checks.declarations[slot as usize] = previous.declarations[slot as usize].clone();
                if let Some(&fingerprint) = snapshot.open_part_fingerprints.get(&slot) {
                    current.open_part_fingerprints.insert(slot, fingerprint);
                }
            }
            Checking::Declaration(copy) => {
                checks.copies.insert(copy, previous.copies[&copy]);
            }
            Checking::Body(_) => {}
        }
        for mut diagnostic in previous.diagnostics.for_check(result).cloned() {
            move_places(&mut diagnostic, &shifts);
            checks.diagnostics.push(result, diagnostic);
        }
        if let Some(mut uses) = previous.generic_uses.get(&result).cloned() {
            for used in &mut uses {
                self.tables.expansions.request(used);
                move_span(used.owner, &mut used.span, &shifts);
            }
            checks.generic_uses.insert(result, uses);
        }
        current.results.insert(result, kept);
    }
}

/// Moves each place of `diagnostic` owned by a declaration of `shifts` by
/// that declaration's bytes. A place lies in its owner's text, so it stays
/// in the file.
fn move_places(diagnostic: &mut Diagnostic, shifts: &[(DefId, i64)]) {
    let move_origin = |origin: &mut Origin| {
        if let Owner::Declaration(definition) = origin.owner {
            move_span(definition, &mut origin.span, shifts);
        }
    };
    for label in &mut diagnostic.labels {
        move_origin(&mut label.at);
    }
    for note in &mut diagnostic.notes {
        for edit in &mut note.shown_edits {
            move_origin(&mut edit.at);
        }
    }
}

/// Shift a fact, use or diagnostic by the movement of its declaration.
fn move_span(definition: DefId, span: &mut Span, shifts: &[(DefId, i64)]) {
    let Some(&(_, shift)) = shifts.iter().find(|&&(owner, _)| owner == definition) else {
        return;
    };
    let moved = |offset: u32| {
        let moved = i64::from(offset) + shift;
        usize::try_from(moved).expect("a place lies in its owner's text")
    };
    *span = Span::new(moved(span.start), moved(span.end));
}
