//! What the check of each of a module's declarations found, by its slot,
//! and asking for it. A declaration is checked on first use in its own
//! module. A rejected constant can invalidate its readers. Results are in
//! the compile's one type table, so any module reads them as they are.

use arena::graphs;
use ids::{ConstArguments, DeclarationCopy, DefId, ModuleId};
use model::editor_facts::FactKind;
use model::entries;
use model::semantic_types;
use model::semantic_types::{Constant, TypeId};
use model::thir::Symbol;
use source::Span;

use crate::functions::Signature;
use crate::reuse::Snapshot;
use crate::{Checker, Checking, ModuleChecks, Tables};

/// One checked result per occupied declaration slot. A failed constant is
/// still a completed check. An empty slot has no result yet.
#[derive(Clone)]
pub(crate) enum Declaration {
    Type(TypeId),
    Function(Signature),
    Constant(Option<Constant>),
}

impl Declaration {
    /// What a use can see. A failed constraint never exposes the signature
    /// kept for checking the function's own body.
    pub(super) fn declared_type(&self) -> Option<TypeId> {
        match self {
            Declaration::Type(ty) => Some(*ty),
            Declaration::Function(signature) => Some(signature.call_type()),
            Declaration::Constant(_) => None,
        }
    }
}

impl ModuleChecks {
    /// The type or signature already checked at this slot.
    pub fn declaration_type(&self, index: u32) -> Option<TypeId> {
        self.declarations[index as usize].as_ref()?.declared_type()
    }
}

impl Checker<'_, '_> {
    /// Recheck a declaration by slot. A previous load may have kept a
    /// result for a declaration that has since been removed.
    pub fn check_declaration(&mut self, definition: DefId) {
        let module = &self.modules[definition.module.index()];
        if let Some(entry) = module.declarations.get(definition.index) {
            self.check_once(definition, entry.name.span);
        }
    }

    /// Rebuild a withdrawn declaration, unless another reader already asked for it.
    pub fn retry_declaration(&mut self, copy: DeclarationCopy) {
        if copy.arguments == ConstArguments::NONE {
            self.check_declaration(copy.definition);
        } else if self.tables.copies.contains_key(&copy) {
            let name = model::program::entry(self.modules, copy.definition)
                .name
                .span;
            self.copy_result(copy, name);
        }
    }

    /// The type declared by a type, alias, function or method.
    pub fn declared_type(&mut self, definition: DefId, used_at: Span) -> TypeId {
        self.check_once(definition, used_at)
            .and_then(Declaration::declared_type)
            .unwrap_or(TypeId::INVALID)
    }

    /// Top-level requests, including hover, see only validated constants.
    pub fn constant(&mut self, definition: DefId, used_at: Span) -> Option<Constant> {
        let Declaration::Constant(value) = self.check_once(definition, used_at)? else {
            unreachable!("a constant name resolves to a constant declaration")
        };
        value.clone()
    }

    /// Both cached and new results belong to the declaration. The asking
    /// result reads the declaration and everything its type reaches.
    fn check_once(&mut self, definition: DefId, used_at: Span) -> Option<&Declaration> {
        let own = DeclarationCopy {
            definition,
            arguments: ConstArguments::NONE,
        };
        let (module, index) = (definition.module.index(), definition.index as usize);
        if self.tables.module_checks[module].declarations[index].is_none() {
            if let Some(start) = self
                .tables
                .stack
                .iter()
                .position(|frame| frame.source.definition == definition)
            {
                self.tables.read_result(Checking::Declaration(own));
                self.report_cycle(start, used_at);
                return None;
            }
            // Declarations such as a long chain of constants can nest deeply.
            let checked = source::grow_stack(|| {
                self.in_result(Checking::Declaration(own), used_at, Self::check_slot)
            });
            self.tables.module_checks[module].declarations[index] = Some(checked);
            if !self.tables.pending_readers.is_empty() && self.tables.building().is_none() {
                self.evaluator.finish_constants(self.tables);
            }
        }
        // Its first check may itself have discovered an unfinished value.
        let declaration = Checking::Declaration(own);
        self.tables.read_result(declaration);
        let result = self.tables.module_checks[module].declarations[index].as_ref();
        let ty = match result? {
            Declaration::Constant(value) => {
                if self.tables.building().is_none() && self.tables.is_provisional(declaration) {
                    return None;
                }
                value.as_ref().map(|constant| constant.ty)
            }
            other => other.declared_type(),
        };
        self.read_types(ty);
        self.tables.module_checks[module].declarations[index].as_ref()
    }

    fn check_slot(&mut self) -> Declaration {
        let DeclarationCopy {
            definition,
            arguments,
        } = self.frame().source;
        // A type parameter's name where it is declared means what its uses
        // do (`resolve_global`).
        let entry = model::program::entry(self.modules, definition);
        for (place, &declared) in entry.copy_parameters.iter().enumerate() {
            if let Some(declared) = declared
                && let semantic_types::ConstArgument::Type(ty) =
                    self.tables.types.arguments(arguments)[place]
            {
                let symbol = Symbol::TypeArgument { ty, declared };
                self.record(declared, FactKind::Name(symbol));
            }
        }
        self.check_attributes(definition);
        match entry.kind {
            entries::EntryKind::Constant => Declaration::Constant(self.check_constant(definition)),
            entries::EntryKind::Function(_) => {
                Declaration::Function(self.check_function(definition))
            }
            _ => Declaration::Type(self.check_type_declaration(definition)),
        }
    }

    /// Makes `module` the one being compiled: a copy made between its
    /// results is its own.
    pub fn begin_module(&mut self, module: ModuleId) {
        self.tables.compiling = module;
    }

    /// Checks each type declaration and alias of `module`. A `*T` only
    /// names `T`, so a module's structs are complete before any body or
    /// constant goes through a pointer to one; naming a type checks nothing,
    /// so a value of a type not checked yet would have the placeholder
    /// `Type::Named`.
    pub fn declare_types(&mut self, module: ModuleId) {
        let modules = self.modules;
        for (slot, entry) in modules[module.index()].declarations.in_order() {
            if entry.is_type() || matches!(entry.kind, entries::EntryKind::Alias) {
                let definition = DefId {
                    module,
                    index: slot,
                };
                self.declared_type(definition, entry.name.span);
            }
        }
        let pending = self
            .tables
            .forward_arguments
            .remove(&module)
            .unwrap_or_default();
        for (frame, ty, span) in pending {
            self.in_frame(frame, |checker| checker.type_argument(ty, span));
        }
    }
}

impl Tables {
    /// Multiple expressions in one result can need the same final decision.
    pub fn defer_result(&mut self, by: Checking) {
        self.pending_readers.entry(by).or_default();
    }

    pub fn is_provisional(&self, by: Checking) -> bool {
        self.pending_readers.contains_key(&by)
            || self
                .pending_readers
                .values()
                .any(|readers| readers.contains(&by))
    }

    /// Remember which unfinished results can change this decision. A
    /// borrow check can consume a callee's effects even on a skipped call.
    pub fn read_pending(&mut self, by: Checking, reads: impl Fn(Checking) -> bool) -> bool {
        let mut pending = false;
        for (&root, readers) in &mut self.pending_readers {
            if by != root && (reads(root) || readers.iter().copied().any(&reads)) {
                pending = true;
                if !readers.contains(&by) {
                    readers.push(by);
                }
            }
        }
        pending
    }

    /// Clear the whole affected set before rechecking even the first reader.
    /// Otherwise a reader can still see an invalid value through another reader.
    pub fn finish_results(
        &mut self,
        retry: &mut Vec<Checking>,
        waiting: impl Fn(Checking) -> bool,
        mut withdraw: impl FnMut(Checking),
    ) {
        // Only the initial entries have failures the session could replay.
        let failed = retry.len();
        let mut inputs = Vec::new();
        let mut i = 0;
        while i < retry.len() {
            if let Some(readers) = self.pending_readers.remove(&retry[i]) {
                for reader in readers {
                    match retry.iter().position(|&by| by == reader) {
                        None => retry.push(reader),
                        Some(j) if i < failed && j < failed => {
                            inputs.resize_with(failed, Vec::new);
                            inputs[j].push(i);
                        }
                        Some(_) => {}
                    }
                }
            }
            i += 1;
        }
        // A failure that relied on another rejected group needs a fresh
        // decision. Keep failures inside a cycle so the retry can finish.
        for group in graphs::groups(&inputs) {
            if group
                .iter()
                .any(|&i| inputs[i].iter().any(|j| !group.contains(j)))
            {
                for i in group {
                    withdraw(retry[i]);
                }
            }
        }
        for &by in retry.iter() {
            self.discard_result(by);
        }
        self.pending_readers.retain(|by, _| waiting(*by));
    }

    /// Replace observations of a result whose input failed late. Keep the
    /// original reads so that an edit to that input can fix the failure.
    fn discard_result(&mut self, by: Checking) {
        self.discard_facts(by);
        self.withdraw_calls(by);
        let module = self.result_module(by).index();
        let checks = &mut self.module_checks[module];
        if let Checking::Declaration(copy) = by {
            if copy.arguments == ConstArguments::NONE {
                checks.declarations[copy.definition.index as usize] = None;
            } else {
                checks.copies.remove(&copy);
            }
        }
        checks.diagnostics.discard(by);
    }

    /// A one-off compile has no snapshots. Release the scratch reads as
    /// the driver pairs each saved module with its compiled bodies.
    pub fn into_results(
        self,
    ) -> (
        Vec<ModuleChecks>,
        semantic_types::Types,
        impl Iterator<Item = Snapshot>,
    ) {
        debug_assert!(self.pending_readers.is_empty());
        let snapshots = self.dependencies.into_iter().map(|module| module.snapshot);
        (self.module_checks, self.types, snapshots)
    }
}
