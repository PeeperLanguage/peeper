//! Where a generic check was required. A call owns its signature errors.
//! A shared check owns its errors until the first remaining use is known.

use diagnostics::Diagnostic;
use ids::ConstArguments;
use ids::DeclarationCopy;
use ids::DefId;
use model::program::Module;
use model::program::Program;
use model::semantic_types::Types;
use rustc_hash::FxHashMap;
use source::Owner;
use source::Span;

use super::copies::SignatureCheck;
use crate::Checker;
use crate::Checking;
use crate::ModuleChecks;
use crate::base::stack::Frame;

/// A result required a copy or an open type check at this place.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Use {
    copy: DeclarationCopy,
    pub(crate) owner: DefId,
    pub(crate) span: Span,
    /// The function whose signature required the type at this call.
    call: Option<DefId>,
}

impl Checker<'_, '_> {
    /// Reading a signature can itself require another call's signature.
    pub(crate) fn label_calls(&self, index: usize, mut diagnostic: Diagnostic) -> Diagnostic {
        for pair in self.tables.stack[..=index].windows(2).rev() {
            let (caller, frame) = (&pair[0], &pair[1]);
            let Some(check) = frame.call else { break };
            let usage = Use::at_call(frame.source, caller, frame);
            let copy = matches!(check, SignatureCheck::Deferred).then_some(frame.source);
            diagnostic = usage.label(diagnostic, self.modules, &self.tables.types, copy);
        }
        diagnostic
    }

    pub(super) fn record_use(&mut self, copy: DeclarationCopy, span: Span) {
        let Some(frame) = self.tables.stack.last() else {
            return; // settling a check outside any caller
        };
        let usage = match &self.tables.stack[..] {
            [.., caller, frame] if frame.call.is_some() => Use::at_call(copy, caller, frame),
            _ => Use {
                copy,
                owner: frame.source.definition,
                span,
                call: None,
            },
        };
        let module = self.tables.result_module(frame.result).index();
        self.tables.module_checks[module]
            .reports
            .entry(frame.result)
            .or_default()
            .uses
            .push(usage);
    }
}

impl ModuleChecks {
    /// Gather the checks in program order. A reused result can have a new
    /// first caller, so attach the use label only to the reported diagnostic.
    pub fn diagnostics<'a>(
        checks: impl Iterator<Item = &'a Self> + Clone,
        program: &Program,
        types: &Types,
    ) -> Vec<Diagnostic> {
        if checks.clone().all(|module| module.findings.is_empty()) {
            return Vec::new();
        }
        let first = first_uses(checks.clone(), program, types);
        let mut found = Vec::new();
        for module in checks {
            for (&by, reports) in &module.reports {
                if reports.finding_indices.is_empty() {
                    continue;
                }
                let copy = by.copy();
                let used = first.get(&copy);
                if copy.arguments != ConstArguments::NONE && used.is_none() {
                    continue;
                }
                let concrete = (!types.arguments_open(copy.arguments)).then_some(copy);
                for &index in &reports.finding_indices {
                    let mut diagnostic = module.findings[index].clone();
                    if let Some(used) = used {
                        diagnostic = used.label(diagnostic, &program.modules, types, concrete);
                    }
                    found.push(diagnostic);
                }
            }
        }
        found
    }
}

/// Only declarations checked in their own right start a chain of uses.
/// An abandoned copy can still be cached, even in a mutually recursive group.
fn first_uses<'a>(
    checks: impl Iterator<Item = &'a ModuleChecks>,
    program: &Program,
    types: &Types,
) -> FxHashMap<DeclarationCopy, &'a Use> {
    let mut sites: Vec<&Use> = Vec::new();
    let mut nested = FxHashMap::default();
    for (&by, reports) in checks.flat_map(|module| &module.reports) {
        if by.copy().arguments == ConstArguments::NONE {
            sites.extend(&reports.uses);
        } else if !reports.uses.is_empty() {
            nested.insert(by, reports.uses.as_slice());
        }
    }

    // Each live body and signature contributes its written sites once.
    // Only open parts inherit the site that requested their parent.
    let mut parts = FxHashMap::default();
    let mut pending: Vec<_> = sites.iter().map(|used| used.copy).collect();
    while let Some(copy) = pending.pop() {
        for result in [Checking::Declaration(copy), Checking::Body(copy)] {
            let Some(uses) = nested.remove(&result) else {
                continue;
            };
            pending.extend(uses.iter().map(|used| used.copy));
            if types.arguments_open(copy.arguments) {
                parts.insert(copy, uses);
            } else {
                sites.extend(uses);
            }
        }
    }

    // The module storing a reused copy need not contain its source text.
    let mut order = vec![0; program.modules.len()];
    for (place, id) in program.order.iter().enumerate() {
        order[id.index()] = place;
    }
    sites.sort_unstable_by_key(|used| {
        (
            order[used.owner.module.index()],
            used.span.start,
            used.span.end,
        )
    });
    let mut first = FxHashMap::default();
    for site in sites {
        pending.push(site.copy);
        while let Some(copy) = pending.pop() {
            first.entry(copy).or_insert(site);
            if let Some(uses) = parts.remove(&copy) {
                pending.extend(uses.iter().map(|used| used.copy));
            }
        }
    }
    first
}

impl Use {
    fn at_call(copy: DeclarationCopy, caller: &Frame, frame: &Frame) -> Self {
        Self {
            copy,
            owner: caller.source.definition,
            span: frame.used_at,
            call: Some(frame.source.definition),
        }
    }

    /// A cycle can already mark the use. A type checked with open arguments
    /// has no copy to name, but the call that required it can still be shown.
    fn label(
        &self,
        diagnostic: Diagnostic,
        modules: &[Module],
        types: &Types,
        copy: Option<DeclarationCopy>,
    ) -> Diagnostic {
        if diagnostic.labels.iter().any(|label| {
            label.at.owner == Owner::Declaration(self.owner) && label.at.span == self.span
        }) {
            return diagnostic;
        }
        let message = if let Some(copy) = copy {
            let name = model::program::copy_name(modules, types, copy);
            format!("in `{name}`, the copy made here")
        } else if let Some(call) = self.call {
            let name = model::program::declared_path(modules, call);
            format!("in this call to `{name}`")
        } else {
            return diagnostic;
        };
        diagnostic.label(self.owner, self.span, message)
    }
}
