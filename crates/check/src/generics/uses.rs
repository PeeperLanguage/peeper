//! Where a generic check was required. A call owns its signature errors.
//! A shared check owns its errors until the first remaining use is known.

use diagnostics::Diagnostic;
use ids::DeclarationCopy;
use ids::DefId;
use model::program::Module;
use model::semantic_types::Types;
use rustc_hash::FxHashMap;
use source::Origin;
use source::Owner;
use source::Span;

use crate::Checker;
use crate::Checking;
use crate::Context;
use crate::Finding;
use crate::ModuleChecks;

/// A result required a copy or an open type check at this place.
#[derive(Clone, Debug)]
pub(crate) struct Use {
    pub(crate) by: Checking,
    pub(super) copy: DeclarationCopy,
    pub(crate) at: Origin,
    /// The function whose signature required the type at this call.
    pub(super) call: Option<DefId>,
}

impl Checker<'_, '_> {
    /// Label the caller's new findings once. Gathering labels a real type
    /// copy's findings at its first use, not whichever call checked it.
    pub(super) fn label_since(&mut self, mark: usize, usage: Use) {
        let by = usage.by;
        let module = self.tables.result_module(by).index();
        let found = &mut self.tables.module_checks[module].findings;
        let new: Vec<Finding> = found.drain(mark..).collect();
        for finding in new {
            if finding.by != by {
                found.push(finding);
                continue;
            }
            let diagnostic = finding.diagnostic;
            if found
                .iter()
                .any(|earlier| earlier.by == by && earlier.diagnostic.reports_same(&diagnostic))
            {
                continue;
            }
            let copy = usage.call.is_none().then_some(usage.copy);
            let diagnostic = usage.label(diagnostic, self.modules, &self.tables.types, copy);
            found.push(Finding { by, diagnostic });
        }
    }

    pub(super) fn record_use(&mut self, copy: DeclarationCopy, span: Span) {
        let Some(by) = self.tables.building() else {
            return; // settling a check outside any caller
        };
        let frame = self.tables.stack.last().expect("a use is in a declaration");
        let (owner, span, call) = match frame.context {
            Context::Call { caller } => (caller, frame.used_at, Some(frame.definition)),
            Context::Declaration | Context::Reread => (frame.definition, span, None),
        };
        let at = Origin {
            owner: Owner::Declaration(owner),
            span,
        };
        let module = self.tables.result_module(by).index();
        self.tables.module_checks[module]
            .uses
            .push(Use { by, copy, at, call });
    }
}

impl ModuleChecks {
    /// Gather the checks in program order. A reused result can have a new
    /// first caller, so attach the use label only to the reported diagnostic.
    pub fn diagnostics<'a>(
        checks: impl Iterator<Item = &'a Self> + Clone,
        modules: &[Module],
        types: &Types,
    ) -> Vec<Diagnostic> {
        let mut found = checks
            .clone()
            .flat_map(|module| &module.findings)
            .peekable();
        if found.peek().is_none() {
            return Vec::new();
        }
        let first = first_uses(checks, types);
        found
            .map(|finding| {
                let copy = finding.by.copy();
                let diagnostic = finding.diagnostic.clone();
                let Some(used) = first.get(&copy) else {
                    return diagnostic;
                };
                let concrete = (!types.arguments_open(copy.arguments)).then_some(copy);
                used.label(diagnostic, modules, types, concrete)
            })
            .collect()
    }
}

/// A nested part is required at the use of its open parent. Order the
/// actual sites first, so field declaration order never picks the caller.
fn first_uses<'a>(
    checks: impl Iterator<Item = &'a ModuleChecks>,
    types: &Types,
) -> FxHashMap<DeclarationCopy, &'a Use> {
    let mut sites = Vec::new();
    let mut nested: FxHashMap<DeclarationCopy, Vec<DeclarationCopy>> = FxHashMap::default();
    for (place, module) in checks.enumerate() {
        for used in &module.uses {
            let parent = used.by.copy();
            if types.arguments_open(parent.arguments) {
                nested.entry(parent).or_default().push(used.copy);
            } else {
                sites.push((place, used.at.span.start, used));
            }
        }
    }
    sites.sort_by_key(|&(place, start, _)| (place, start));
    let mut first = FxHashMap::default();
    let mut pending = Vec::new();
    for (_, _, used) in sites {
        pending.push(used.copy);
        while let Some(copy) = pending.pop() {
            first.entry(copy).or_insert(used);
            if let Some(parts) = nested.remove(&copy) {
                pending.extend(parts);
            }
        }
    }
    first
}

impl Use {
    /// A cycle can already mark the use. A type checked with open arguments
    /// has no copy to name, but the call that required it can still be shown.
    fn label(
        &self,
        diagnostic: Diagnostic,
        modules: &[Module],
        types: &Types,
        copy: Option<DeclarationCopy>,
    ) -> Diagnostic {
        if diagnostic
            .labels
            .iter()
            .any(|label| label.at.owner == self.at.owner && label.at.span == self.at.span)
        {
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
        diagnostic.label(self.at.owner.clone(), self.at.span, message)
    }
}
