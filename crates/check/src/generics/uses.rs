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
use rustc_hash::FxHashSet;
use source::Owner;
use source::Span;

use super::copies::SignatureCheck;
use crate::Checker;
use crate::Checking;
use crate::ModuleChecks;
use crate::stack::Frame;

/// A result required a copy or an open type check at this place.
#[derive(Clone, Copy, Debug)]
pub(crate) struct GenericUse {
    pub(super) copy: DeclarationCopy,
    /// The arguments written at this use, including any aliases.
    written: ConstArguments,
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
            let (copy, written) = match check {
                SignatureCheck::Deferred(written) => (Some(frame.source), written),
                SignatureCheck::Project(_) | SignatureCheck::Constant(_) => {
                    (None, frame.source.arguments)
                }
            };
            let usage = GenericUse::at_call(frame.source, written, caller, frame);
            diagnostic = usage.label(diagnostic, self.modules, &self.tables.types, copy);
        }
        diagnostic
    }

    pub(super) fn record_use(&mut self, copy: DeclarationCopy, at: Span, written: ConstArguments) {
        let Some(frame) = self.tables.stack.last() else {
            return; // settling a check outside any caller
        };
        let usage = match &self.tables.stack[..] {
            [.., caller, frame] if frame.call.is_some() => {
                GenericUse::at_call(copy, written, caller, frame)
            }
            _ => GenericUse {
                copy,
                written,
                owner: frame.source.definition,
                span: at,
                call: None,
            },
        };
        let module = self.tables.result_module(frame.result).index();
        self.tables.expansions.request(&usage);
        self.tables.module_checks[module]
            .generic_uses
            .entry(frame.result)
            .or_default()
            .push(usage);
    }
}

impl ModuleChecks {
    /// A reused copy can have a different first caller or no callers left.
    pub fn live_diagnostics<'a>(
        checks: impl Iterator<Item = &'a Self> + Clone,
        program: &Program,
        types: &Types,
    ) -> Vec<Diagnostic> {
        if checks
            .clone()
            .all(|module| module.emitted_diagnostics().is_empty())
        {
            return Vec::new();
        }
        // A copy may fail on a different variable in the same initializer.
        // Keep errors from a callee's signature with their individual calls.
        let source_place = |check: Checking, diagnostic: &Diagnostic| {
            let definition = check.definition();
            let site = diagnostic
                .label_sites()
                .find(|site| site.owner == Owner::Declaration(definition))?;
            Some((definition, site.span))
        };
        let mut originals: FxHashMap<_, Vec<_>> = FxHashMap::default();
        let mut live = Vec::new();
        let mut copies: FxHashMap<_, Vec<_>> = FxHashMap::default();
        let mut cycles = FxHashSet::default();
        let has_uses = checks.clone().any(|module| !module.generic_uses.is_empty());
        for (check, diagnostic) in checks
            .clone()
            .flat_map(|module| module.diagnostics.with_owners())
        {
            let copy = check.copy();
            if copy.arguments == ConstArguments::NONE {
                if has_uses && let Some(at) = source_place(check, diagnostic) {
                    let body = matches!(check, Checking::Body(_));
                    originals.entry(at).or_default().push((body, diagnostic));
                }
                live.push(diagnostic.clone());
            } else {
                if diagnostic.code == diagnostics::CIRCULAR_DEPENDENCY {
                    for label in &diagnostic.labels {
                        if let Owner::Declaration(owner) = label.at.owner {
                            cycles.insert((copy, owner, label.at.span));
                        }
                    }
                }
                copies.entry(copy).or_default().push((check, diagnostic));
            }
        }
        if copies.is_empty() {
            return live;
        }
        visit_sites(checks, program, types, &cycles, |copy, used| {
            let Some(errors) = copies.get_mut(&copy) else {
                return;
            };
            errors.retain(|&(check, diagnostic)| {
                let body = matches!(check, Checking::Body(_));
                if let Some(at) = source_place(check, diagnostic)
                    && let Some(earlier) = originals.get(&at)
                    && earlier
                        .iter()
                        .any(|&(was_body, own)| body == was_body && own.reports_same(diagnostic))
                {
                    return false;
                }
                // A generic caller can already have reported a bad signature
                // here. Keep the error for an independent use of the same copy.
                if !body
                    && let Some(earlier) = originals.get(&(used.owner, used.span))
                    && earlier.iter().any(|&(_, own)| own.reports_same(diagnostic))
                {
                    return true;
                }
                // A concrete field can inherit an open parent's use site.
                let concrete = (!types.arguments_open(copy.arguments)).then_some(copy);
                live.push(used.label(diagnostic.clone(), &program.modules, types, concrete));
                false
            });
        });
        live
    }
}

/// Only declarations checked in their own right start a chain of uses.
/// An abandoned copy can still be cached, even in a mutually recursive group.
fn visit_sites<'a>(
    checks: impl Iterator<Item = &'a ModuleChecks>,
    program: &Program,
    types: &Types,
    cycles: &FxHashSet<(DeclarationCopy, DefId, Span)>,
    mut visit: impl FnMut(DeclarationCopy, &GenericUse),
) {
    let mut sites: Vec<&GenericUse> = Vec::new();
    let mut parts = FxHashMap::default();
    visit_live(checks, |copy, uses| {
        if types.arguments_open(copy.arguments) {
            parts.insert(copy, uses);
        } else {
            sites.extend(uses);
        }
    });

    // The module storing a reused copy need not contain its source text.
    let mut order = vec![0; program.modules.len()];
    for (place, id) in program.order.iter().enumerate() {
        order[id.index()] = place;
    }
    // A recursive call can precede the caller that started the cycle.
    // Keep it live, but prefer a site outside the already marked path.
    sites.sort_unstable_by_key(|used| {
        (
            cycles.contains(&(used.copy, used.owner, used.span)),
            order[used.owner.module.index()],
            used.span.start,
            used.span.end,
        )
    });
    let mut pending = Vec::new();
    for site in sites {
        pending.push(site.copy);
        while let Some(copy) = pending.pop() {
            visit(copy, site);
            if let Some(uses) = parts.remove(&copy) {
                pending.extend(uses.iter().map(|used| used.copy));
            }
        }
    }
}

/// Visit each live signature and body once. Return the uses left unreachable.
pub(super) fn visit_live<'a>(
    checks: impl Iterator<Item = &'a ModuleChecks>,
    mut visit: impl FnMut(DeclarationCopy, &'a [GenericUse]),
) -> FxHashMap<Checking, &'a [GenericUse]> {
    let mut pending = Vec::new();
    let mut nested = FxHashMap::default();
    for (&by, uses) in checks.flat_map(|module| &module.generic_uses) {
        if by.copy().arguments == ConstArguments::NONE {
            visit(by.copy(), uses);
            pending.extend(uses.iter().map(|used| used.copy));
        } else {
            nested.insert(by, uses.as_slice());
        }
    }
    while let Some(copy) = pending.pop() {
        for result in [Checking::Declaration(copy), Checking::Body(copy)] {
            if let Some(uses) = nested.remove(&result) {
                visit(copy, uses);
                pending.extend(uses.iter().map(|used| used.copy));
            }
        }
    }
    nested
}

impl GenericUse {
    fn at_call(copy: DeclarationCopy, written: ConstArguments, from: &Frame, call: &Frame) -> Self {
        Self {
            copy,
            written,
            owner: from.source.definition,
            span: call.used_at,
            call: Some(call.source.definition),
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
        let message = if let Some(mut copy) = copy {
            if copy == self.copy {
                copy.arguments = self.written;
            }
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
