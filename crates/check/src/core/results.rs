//! What the check of each of a module's declarations found, by its slot,
//! and asking for it. A declaration is checked on first use in its own
//! module. A rejected constant can invalidate its readers. Results are in
//! the compile's one type table, so any module reads them as they are.

use arena::{Id, graphs};
use ids::{ConstArguments, DeclarationCopy, DefId, ModuleId};
use model::entries;
use model::semantic_types;
use model::semantic_types::{Constant, FunctionSignature, TypeId};
use source::Span;
use tree::ast;

use super::functions::Signature;
use crate::{Callable, Checker, Checking, ModuleChecks, Receiver, Tables};

/// One checked result per occupied declaration slot. A failed constant is
/// still a completed check. An empty slot has no result yet.
#[derive(Clone)]
pub(crate) enum Declaration {
    Type(TypeId),
    /// A generic interface can only be named. A failed one has no usable
    /// type. Both preserve receivers for valid methods only.
    InterfaceReceivers {
        ty: TypeId,
        receivers: Box<[TypeId]>,
    },
    Function(Signature),
    Constant(Option<Constant>),
}

impl Declaration {
    /// What a use can see. A failed constraint never exposes the signature
    /// kept for checking the function's own body.
    pub(crate) fn declared_type(&self) -> Option<TypeId> {
        match self {
            Declaration::Type(ty) | Declaration::InterfaceReceivers { ty, .. } => Some(*ty),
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

impl Checking {
    /// Both current and future reads of an open generic depend on its declaration.
    pub fn for_declaration(types: &semantic_types::Types, mut copy: DeclarationCopy) -> Self {
        if types.arguments_open(copy.arguments) {
            copy.arguments = ConstArguments::NONE;
        }
        Checking::Declaration(copy)
    }
}

impl Checker<'_, '_> {
    /// Resumed copies can still carry an error from an earlier caller.
    /// Report them during expansion so tracking never has to find them again.
    pub(crate) fn resume_shared_copies(
        &mut self,
        pending: Vec<(DeclarationCopy, DeclarationCopy)>,
    ) {
        #[cfg(feature = "incremental")]
        let mut reads = self.services.dependencies();
        #[cfg(feature = "incremental")]
        let resumed = |copy| {
            if let Some(sink) = &mut reads {
                sink.resumed(copy);
            }
        };
        #[cfg(not(feature = "incremental"))]
        let resumed = |_| {};
        self.tables.resume_shared_copies(pending, resumed);
    }

    /// A declaration can still change in this run, even without an edit cache.
    pub(crate) fn read_result(&mut self, used: Checking) {
        self.tables.depend_on_pending(used);
        #[cfg(feature = "incremental")]
        if let Some(reads) = self.services.dependencies() {
            reads.result(self.tables, used);
        }
    }

    /// Swapping two fields or enum payloads can leave the layout unchanged.
    /// A use such as `pair.left` depends on the selected type as well.
    pub(crate) fn member_type(
        &mut self,
        owner: TypeId,
        place: usize,
        span: Span,
    ) -> Option<TypeId> {
        let ty = self.member_types(owner, span)[place]?;
        #[cfg(feature = "incremental")]
        if let Some(reads) = self.services.dependencies() {
            reads.selected_type(self.tables, ty);
        }
        Some(ty)
    }

    pub(crate) fn read_copy_type(&mut self, copy: DeclarationCopy, ty: TypeId) -> TypeId {
        self.read_result(Checking::Declaration(copy));
        #[cfg(feature = "incremental")]
        if let Some(reads) = self.services.dependencies() {
            reads.copy_type(self.tables, ty);
        }
        ty
    }

    /// An inferred owner can first be read through a member, as in `p.x`.
    pub(crate) fn read_declaration(&mut self, ty: TypeId) -> DefId {
        let owner = &self.tables.types[ty];
        let definition = owner
            .definition()
            .expect("a member belongs to a declared type");
        let copy = DeclarationCopy {
            definition,
            arguments: owner.arguments(),
        };
        self.read_result(Checking::for_declaration(&self.tables.types, copy));
        definition
    }

    /// A signature can be ready before its constraints. A second caller
    /// still depends on the types the first caller resolved.
    pub(crate) fn deferred_signature(
        &mut self,
        copy: DeclarationCopy,
    ) -> Option<semantic_types::FunctionSignature> {
        let signature = self.tables.deferred_signatures.get(&copy).copied()?;
        #[cfg(feature = "incremental")]
        if let Some(reads) = self.services.dependencies() {
            reads.selected_type(self.tables, signature.ty());
        }
        Some(signature)
    }

    /// Resolve every field or case, even after a duplicate, so each gets
    /// its own diagnostics. Only a valid concrete copy has a layout.
    /// A value or reference back to this type forms a cycle. A raw
    /// pointer need not resolve its target yet (`resolve_type`).
    pub(crate) fn define_members<M, T: Copy + Into<Option<TypeId>>>(
        &mut self,
        definition: DefId,
        members: impl ExactSizeIterator<Item = M>,
        resolve: impl Fn(&mut Self, M) -> T,
        lay_out: impl FnOnce(&mut Self, TypeId, Vec<T>) -> TypeId,
    ) -> TypeId {
        let named = self.declared_name(definition);
        let mut parts = Vec::with_capacity(members.len());
        let mut invalid = false;
        for (place, member) in members.enumerate() {
            let unique = self.declare_member(definition, place);
            let part = resolve(self, member);
            if !unique || part.into() == Some(TypeId::INVALID) {
                invalid = true;
                self.record_rejected_member(place);
            }
            parts.push(part);
        }
        if invalid {
            return TypeId::INVALID;
        }
        if self.tables.types.is_open(named) {
            #[cfg(feature = "incremental")]
            self.record_open_parts(named, parts.into_iter().map(Into::into));
            return named;
        }
        lay_out(self, named, parts)
    }

    /// The target is the single part of a distinct declaration, including
    /// when checking it with another declaration's open arguments.
    pub(crate) fn resolve_distinct_target(
        &mut self,
        named: TypeId,
        written: Id<ast::Type>,
    ) -> TypeId {
        let target = self.resolve_value_type(written);
        if target == TypeId::INVALID {
            return target;
        }
        self.tables.types.define_distinct(named, target);
        #[cfg(feature = "incremental")]
        if self.tables.types.is_open(named) {
            self.record_open_parts(named, std::iter::once(Some(target)));
        }
        target
    }

    /// For `Pair<i32, T>`, resolve the parts once. A later use needs the
    /// same inputs even when there are no diagnostics to attribute to it.
    pub(crate) fn part_types_given(
        &mut self,
        given: DeclarationCopy,
        span: Span,
    ) -> &[Option<TypeId>] {
        let result = Checking::Declaration(given);
        let fresh = !self.tables.open_part_types.contains_key(&given);
        if fresh {
            let parts = self.in_result(result, span, Self::check_open_parts);
            self.tables.open_part_types.insert(given, parts);
        }
        let checks = &self.tables.module_checks[self.tables.result_module(result).index()];
        if checks.generic_uses.contains_key(&result)
            || checks.diagnostics.for_check(result).next().is_some()
        {
            self.record_use(given, span, given.arguments);
        }
        #[cfg(feature = "incremental")]
        if let Some(reads) = self.services.dependencies() {
            reads.projection(self.tables, given, fresh);
        }
        &self.tables.open_part_types[&given]
    }

    /// Open types have no layout. Their members use the arguments known so far.
    pub(crate) fn member_types(&mut self, owner: TypeId, span: Span) -> &[Option<TypeId>] {
        if let semantic_types::Type::Named {
            definition,
            arguments,
            ..
        } = self.tables.types[owner]
        {
            self.part_types_given(
                DeclarationCopy {
                    definition,
                    arguments,
                },
                span,
            )
        } else {
            let types = &self.tables.types;
            types.declared_part_types(&types[owner])
        }
    }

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

    /// Check a type's functions even for a name alone. Free functions need
    /// their signature only if a parameter could supply a type argument.
    pub fn callable(
        &mut self,
        definition: DefId,
        path_owner: Option<TypeId>,
        receiver: Option<Receiver>,
        span: Span,
    ) -> Option<Callable> {
        let owner = receiver.map(|r| r.method_owner).or(path_owner);
        let function = model::program::entry(self.modules, definition).function();
        let signature = if function.owner.is_some() {
            Some(self.declared_signature(definition, owner, span)?)
        } else {
            None
        };
        if let Some(receiver) = receiver {
            let types = &self.tables.types;
            let (parameters, _) = types.parameters_and_result(signature?);
            if !receiver.permits(types, receiver.method_owner, *parameters.first()?) {
                return None;
            }
        }
        Some(Callable {
            definition,
            owner,
            signature,
            receiver_bound: receiver.is_some(),
        })
    }

    /// A partial signature can help check a body but cannot supply a call.
    /// Check the concrete signature and `where` when the owner supplies
    /// every argument. `Box<T>::Get<U>` still needs a call to determine U.
    pub(crate) fn declared_signature(
        &mut self,
        definition: DefId,
        owner: Option<TypeId>,
        used_at: Span,
    ) -> Option<FunctionSignature> {
        let ty = self.declared_type(definition, used_at);
        let signature = self.tables.types.function_signature(ty)?;
        let Some(owner) = owner else {
            return Some(signature);
        };
        let arguments = self.tables.types.identity(owner).arguments();
        if arguments == ConstArguments::NONE
            || self.tables.types.arguments_open(arguments)
            || self.tables.types.arguments(arguments).len()
                != model::program::entry(self.modules, definition)
                    .copy_parameters
                    .len()
        {
            return Some(signature);
        }
        let copy = DeclarationCopy {
            definition,
            arguments,
        };
        let ty = self.copy_type(copy, used_at, arguments);
        self.tables.types.function_signature(ty)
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
                self.read_result(Checking::Declaration(own));
                self.report_cycle(start, used_at);
                return None;
            }
            // Declarations such as a long chain of constants can nest deeply.
            let checked = source::grow_stack(|| {
                self.in_result(Checking::Declaration(own), used_at, Self::check_slot)
            });
            self.tables.module_checks[module].declarations[index] = Some(checked);
            if !self.tables.pending_readers.is_empty() && self.tables.building().is_none() {
                self.services.finish_constants(self.tables);
            }
        }
        // Its first check may itself have discovered an unfinished value.
        let declaration = Checking::Declaration(own);
        self.read_result(declaration);
        let result = self.tables.module_checks[module].declarations[index].as_ref()?;
        if matches!(result, Declaration::Constant(_))
            && self.tables.building().is_none()
            && self.tables.is_provisional(declaration)
        {
            return None;
        }
        #[cfg(feature = "incremental")]
        if let Some(reads) = self.services.dependencies() {
            let ty = match result {
                Declaration::Constant(value) => value.as_ref().map(|constant| constant.ty),
                other => other.declared_type(),
            };
            if let Some(ty) = ty {
                reads.selected_type(self.tables, ty);
            }
        }
        Some(result)
    }

    fn check_slot(&mut self) -> Declaration {
        let definition = self.frame().source.definition;
        let entry = model::program::entry(self.modules, definition);
        self.record_type_parameters(&entry.copy_parameters);
        self.check_attributes(definition);
        match entry.kind {
            entries::EntryKind::Constant => Declaration::Constant(self.check_constant(definition)),
            entries::EntryKind::Function(_) => {
                Declaration::Function(self.check_function(definition))
            }
            _ => self.check_type_declaration(definition),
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
    /// Track unfinished inputs even when no results will survive this compile.
    pub fn depend_on_pending(&mut self, used: Checking) {
        if !self.pending_readers.is_empty()
            && let Some(by) = self.building()
        {
            self.read_pending(by, |input| input == used);
        }
    }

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

    /// Restore a validated group in declaration-before-body order. A body
    /// needs its copy registered in the module accepting the group.
    #[cfg(feature = "incremental")]
    pub fn restore_result(
        &mut self,
        previous: &ModuleChecks,
        result: Checking,
        relocate: impl Fn(DefId, &mut Span),
    ) -> ModuleId {
        let module = match result {
            Checking::Declaration(copy) => {
                self.types.reuse_definition(copy);
                if copy.arguments == ConstArguments::NONE {
                    let module = copy.definition.module;
                    let slot = copy.definition.index as usize;
                    self.module_checks[module.index()].declarations[slot] =
                        previous.declarations[slot].clone();
                    module
                } else {
                    let module = self.insert_copy(copy, self.expansion(copy, None));
                    self.module_checks[module.index()]
                        .copies
                        .insert(copy, previous.copies[&copy]);
                    module
                }
            }
            Checking::Body(_) => self.result_module(result),
        };
        let checks = &mut self.module_checks[module.index()];
        checks
            .diagnostics
            .restore(&previous.diagnostics, result, &relocate);
        if let Some(mut uses) = previous.generic_uses.get(&result).cloned() {
            for used in &mut uses {
                self.expansions.request(used);
                relocate(used.owner, &mut used.span);
            }
            checks.generic_uses.insert(result, uses);
        }
        module
    }

    /// A finished compile has no readers awaiting a decision.
    pub fn into_results(self) -> (Vec<ModuleChecks>, semantic_types::Types) {
        debug_assert!(self.pending_readers.is_empty());
        (self.module_checks, self.types)
    }
}
