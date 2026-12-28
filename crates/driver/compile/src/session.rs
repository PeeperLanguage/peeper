//! The session of one compile: it holds what the phases after checking make
//! of the compile's bodies, and decides when they make it. A checker asks it
//! for a value at compile time (`check::ConstEvaluator`); the compile asks it for
//! each function in order (`hand_on`). The first request builds the body.
//! A late constant failure can invalidate the remainder of its checked tree.

use std::cell::RefCell;
use std::sync::Arc;

use arena::Id;
use check::Checker;
use check::Checking;
use check::ConstEvaluator;
use check::Tables;
use diagnostics::Diagnostic;
use eval::interpreter;
use flow::loans;
use ids::ConstArguments;
use ids::DeclarationCopy;
use ids::DefId;
use ids::ModuleId;
use lower::TableDebugTypes;
use mir::constant;
use model::entries::EntryKind;
use model::entries::Runs;
use model::layout;
use model::program;
use model::semantic_types;
use model::thir;
use rustc_hash::FxHashMap;
use rustc_hash::FxHashSet;
use source::Span;

use crate::CheckedFunction;
use crate::Output;

/// What the phases after checking made of a compile's bodies.
pub struct Session<'p> {
    modules: &'p [program::Module],
    /// By the module whose compile builds them (`builder`).
    pub(super) bodies: Vec<FxHashMap<DeclarationCopy, Built>>,
    pub(super) loans: loans::Analysis,
    /// Only calls back into an unfinished body can delay a constant.
    waiting_constants: Vec<WaitingConstant>,
    /// A retry replaces checker messages. Attach independent flow errors afterwards.
    pending_flow: Vec<(DeclarationCopy, Vec<Diagnostic>)>,
    /// Replay a rejected demand at its original site without executing it again.
    rejected: FxHashMap<(Checking, Span), Vec<Diagnostic>>,
    /// The compile's debug types, in a debug build alone.
    debug_types: Option<TableDebugTypes>,
    output: Option<Output<'p>>,
    /// Each copy given to the output of a module other than the one that
    /// built it, which calls it: a module's machine code holds each copy it
    /// calls, and holds it once.
    handed: FxHashSet<(ModuleId, DeclarationCopy)>,
    /// Waiting callers and subsequent output, in source order.
    pub(super) deferred: Vec<DeclarationCopy>,
}

struct WaitingConstant {
    owner: Checking,
    span: Span,
    entry: Option<(Arc<mir::Body>, flow::ConstantPath)>,
    /// Executed callees whose bodies can still fail their own checks.
    calls: Vec<DeclarationCopy>,
}

impl WaitingConstant {
    fn dependencies(&self) -> impl Iterator<Item = DeclarationCopy> {
        self.entry
            .iter()
            .flat_map(|(body, ..)| loans::dependencies(body))
            .chain(self.calls.iter().copied())
    }
}

/// One concrete function. Its calls survive even when an error rules
/// out execution, so an edit to a callee can clear the error.
#[derive(Default)]
pub(super) struct Built {
    mir: Option<Arc<mir::Body>>,
    pub(super) calls: Box<[DeclarationCopy]>,
    /// A constant built this body early, or its output is waiting for flow.
    pub(super) pending: Option<Pending>,
}

pub(super) enum Pending {
    Mir,
    WithThir(Box<thir::Body>),
}

impl<'p> Session<'p> {
    /// Nothing built yet of `modules`; with `debug_info`, each function
    /// built also gets what a debugger shows of its variables.
    pub fn new(
        modules: &'p [program::Module],
        debug_info: bool,
        output: Option<Output<'p>>,
    ) -> Session<'p> {
        Session {
            modules,
            output,
            bodies: (0..modules.len()).map(|_| FxHashMap::default()).collect(),
            loans: loans::Analysis::default(),
            waiting_constants: Vec::new(),
            pending_flow: Vec::new(),
            rejected: FxHashMap::default(),
            debug_types: debug_info.then(TableDebugTypes::default),
            handed: FxHashSet::default(),
            deferred: Vec::new(),
        }
    }

    /// The modules of the program compiled.
    pub(crate) fn modules(&self) -> &'p [program::Module] {
        self.modules
    }

    /// Keep a function once in source order. Reuse can visit its position
    /// in dependency order without rearranging the output.
    pub(super) fn defer(&mut self, function: DeclarationCopy) -> usize {
        let position = self.deferred.len();
        self.deferred.push(function);
        position
    }

    /// Retry in source order. A caller rebuilt after reuse can still
    /// need a later borrow check before its MIR is final.
    pub(super) fn resume_deferred(&mut self, tables: &mut Tables, thir: &mut thir::Body) {
        for function in std::mem::take(&mut self.deferred) {
            self.hand_on(tables, function, thir);
        }
    }

    fn keep_for_output(
        &mut self,
        module: ModuleId,
        function: DeclarationCopy,
        thir: &mut thir::Body,
    ) -> &Built {
        let built = self.bodies[module.index()]
            .get_mut(&function)
            .expect("a checked body has a build result");
        built.pending = self.output.as_ref().map(|output| match output {
            Output::Mir(_) => Pending::Mir,
            Output::WithThir(_) => Pending::WithThir(Box::new(std::mem::take(thir))),
        });
        built
    }

    /// Build once, then hand on the checked body and its cross-module copies.
    /// A constant may already have built the body before its turn.
    pub(crate) fn hand_on(
        &mut self,
        tables: &mut Tables,
        function: DeclarationCopy,
        thir: &mut thir::Body,
    ) {
        let module = builder(tables, function);
        if let Some(built) = self.bodies[module.index()].get_mut(&function) {
            match built.pending.take() {
                None => return,
                Some(Pending::Mir) => {}
                Some(Pending::WithThir(kept)) => *thir = *kept,
            }
        } else if tables.is_settled(Checking::Body(function))
            && function.arguments == ConstArguments::NONE
        {
            return; // reused from an earlier compile without a body
        } else {
            let used_at = program::declared_name(self.modules, function.definition)
                .0
                .span;
            if !self.build(tables, function, used_at, thir) {
                return;
            }
            if !self.waiting_constants.is_empty() {
                self.validate_constants(tables, Some((function, thir)));
            }
        }
        if self.output.is_none() {
            return;
        }
        // Output includes copies from other modules whose checks may still be pending.
        if !self.deferred.is_empty() || !self.loans.is_settled() {
            self.keep_for_output(module, function, thir);
            self.defer(function);
            return;
        }
        let mir = self.bodies[module.index()][&function].mir.clone();
        let calls = mir.iter().flat_map(|mir| mir.named_functions()).collect();
        self.emit(tables, module, function, Some(thir), mir);
        self.hand_on_copies(tables, module, calls);
    }

    fn emit(
        &mut self,
        tables: &Tables,
        module: ModuleId,
        function: DeclarationCopy,
        thir: Option<&thir::Body>,
        mir: Option<Arc<mir::Body>>,
    ) {
        let (write, thir) = match &mut self.output {
            Some(Output::Mir(write)) => (write, None),
            Some(Output::WithThir(write)) => (write, thir),
            None => return,
        };
        write(CheckedFunction {
            function,
            module,
            thir,
            mir,
            types: &tables.types,
            debug_types: self
                .debug_types
                .as_ref()
                .map(|debug_types| &debug_types.table),
        });
    }

    /// Gives each copy of `calls`, and each copy those call, that a module
    /// other than `module` built, to the output for `module` too, once:
    /// built once for the program, a copy is written into each module that
    /// calls it (docs/reuse-per-declaration.md, 3.3).
    fn hand_on_copies(
        &mut self,
        tables: &Tables,
        module: ModuleId,
        mut calls: Vec<DeclarationCopy>,
    ) {
        while let Some(copy) = calls.pop() {
            if copy.arguments == ConstArguments::NONE {
                continue;
            }
            let Some(built_by) = tables.instance_module(copy) else {
                continue;
            };
            if built_by == module {
                continue;
            }
            let built = self.bodies[built_by.index()].get(&copy);
            let Some(mir) = built.and_then(|built| built.mir.as_ref()) else {
                continue; // a later caller may find the body
            };
            if !self.handed.insert((module, copy)) {
                continue;
            }
            calls.extend(mir.named_functions());
            self.emit(tables, module, copy, None, Some(Arc::clone(mir)));
        }
    }

    /// Editor requests and generic declarations need only the checked tree.
    /// A concrete body can still supply effects for a waiting constant.
    pub fn check_tree(
        &mut self,
        tables: &mut Tables,
        function: DeclarationCopy,
        used_at: Span,
        thir: &mut thir::Body,
    ) -> bool {
        let mut checker = Checker::new(self.modules, tables, self);
        let Some(signature) = checker.check_body(function, used_at, thir) else {
            return false;
        };
        if !self.waiting_constants.is_empty() {
            if program::entry(self.modules, function.definition)
                .copy_parameters
                .is_empty()
            {
                self.finish_body(tables, function, signature, used_at, thir);
            }
            self.validate_constants(tables, Some((function, thir)));
        }
        true
    }

    /// Checks the body of the function `function`, asked for at `used_at`,
    /// into `thir`, lowers it, runs the path checks and its loan check, and
    /// records the result. A checked body with errors still has THIR.
    /// Only a missing body or unusable signature has nothing to hand on.
    fn build(
        &mut self,
        tables: &mut Tables,
        function: DeclarationCopy,
        used_at: Span,
        thir: &mut thir::Body,
    ) -> bool {
        let module = builder(tables, function).index();
        // Checking a reused body again would duplicate its diagnostics.
        assert!(
            !tables.is_settled(Checking::Body(function)),
            "a body is built once a compile"
        );
        let mut checker = Checker::new(self.modules, tables, self);
        let Some(signature) = checker.check_body(function, used_at, thir) else {
            self.loans.unavailable(function);
            self.bodies[module].insert(function, Built::default());
            return false;
        };
        self.finish_body(tables, function, signature, used_at, thir);
        true
    }

    fn finish_body(
        &mut self,
        tables: &mut Tables,
        function: DeclarationCopy,
        signature: semantic_types::TypeId,
        used_at: Span,
        thir: &mut thir::Body,
    ) {
        let modules = self.modules;
        let module = builder(tables, function).index();
        let waiting = tables.is_provisional(Checking::Body(function));
        let incomplete = thir.has_errors;
        let mir = if incomplete && !waiting {
            None
        } else {
            lower::lower_function(
                thir,
                function.definition,
                signature,
                &tables.types,
                modules,
                self.debug_types.as_mut().filter(|_| !incomplete),
            )
            .map(Arc::new)
        };
        if waiting && let Some(body) = &mir {
            // Use the selected calls even if flow later rules out execution.
            // The body itself cannot run during this preparation.
            self.bodies[module].entry(function).or_default();
            let mut reached = FxHashSet::from_iter([function]);
            let mut skipped = Vec::new();
            for callee in loans::dependencies(body) {
                if !self.prepare(tables, used_at, callee, &mut reached, &mut skipped) {
                    self.loans.unavailable(function);
                    return;
                }
            }
        }
        let types = &tables.types;
        let mut found = Vec::new();
        let mut failed = incomplete;
        match &mir {
            Some(mir) => {
                let pointer_bytes = types.target.pointer_bytes();
                if !incomplete {
                    let semantic_types::Type::Function { result, .. } = &types[signature] else {
                        unreachable!("a checked body has a function type")
                    };
                    flow::variable_state::report_variable_state_errors(mir, &mut found);
                    flow::unreachable::warn_unreachable_code(mir, &mut found);
                    flow::returned_addresses::report_returned_addresses(
                        mir,
                        pointer_bytes,
                        &mut found,
                    );
                    // The missing-return label points at the closing brace.
                    let result_text = || program::type_text(modules, types, *result);
                    flow::missing_return::report_missing_return(mir, result_text, &mut found);
                    if waiting && !found.is_empty() {
                        failed = found.iter().any(Diagnostic::is_error);
                        self.pending_flow
                            .push((function, std::mem::take(&mut found)));
                    }
                }
                self.loans.check_function(
                    function,
                    mir,
                    pointer_bytes,
                    |callee| has_body(modules, tables, callee),
                    &mut found,
                );
            }
            None => self.loans.unavailable(function),
        }
        let built = self.bodies[module].entry(function).or_default();
        if tables.records_reads()
            && let Some(mir) = &mir
        {
            let calls: FxHashSet<_> = mir.named_functions().collect();
            built.calls = calls.into_iter().collect();
        }
        built.mir = mir.filter(|_| !failed);
        self.record_flow(tables, function, found);
        if waiting {
            self.settle_loans(tables, loans::Scope::Ready);
            if incomplete {
                self.loans.unavailable(function);
            }
        }
    }

    /// A skipped callee can depend on the outermost reader of a module
    /// constant. Finish the reader before asking for those callees.
    fn prepare_module_constants(&mut self, tables: &mut Tables) -> FxHashSet<DeclarationCopy> {
        let mut affected = FxHashSet::default();
        let mut next = 0;
        while let Some(check) = self.waiting_constants.get(next) {
            next += 1;
            let owner @ Checking::Declaration(_) = check.owner else {
                continue;
            };
            let span = check.span;
            let needed: Vec<_> = check.dependencies().collect();
            let mut reached = FxHashSet::default();
            let mut skipped = Vec::new();
            for function in needed {
                if !self.prepare(tables, span, function, &mut reached, &mut skipped) {
                    self.rejected.insert((owner, span), Vec::new());
                    break;
                }
            }
            tables.record_run_bodies(owner, reached.iter().copied());
            if tables.read_pending(
                owner,
                |input| matches!(input, Checking::Body(copy) if reached.contains(&copy)),
            ) {
                affected.extend(reached);
            }
        }
        affected
    }

    /// Execution itself can finish the last callee. Only an unfinished
    /// borrow check needs to keep the path and its result private.
    fn check_or_defer(
        &mut self,
        tables: &mut Tables,
        check: WaitingConstant,
        errors: &mut Vec<Diagnostic>,
    ) -> bool {
        if check.dependencies().any(|callee| {
            self.loans
                .pending(callee, |f| has_body(self.modules, tables, f))
        }) {
            tables.defer_result(check.owner);
            self.waiting_constants.push(check);
            return true;
        }
        if let Some((body, path)) = check.entry {
            self.loans
                .check_path(&body, path, tables.types.target.pointer_bytes(), errors);
        }
        !errors.iter().any(Diagnostic::is_error)
            && check.calls.iter().all(|&callee| {
                self.bodies[builder(tables, callee).index()][&callee]
                    .mir
                    .is_some()
            })
    }

    fn validate_constants(
        &mut self,
        tables: &mut Tables,
        mut current: Option<(DeclarationCopy, &mut thir::Body)>,
    ) {
        let modules = self.modules;
        let affected = self.prepare_module_constants(tables);
        self.settle_loans(tables, loans::Scope::Ready);
        let mut retry = Vec::new();
        for check in std::mem::take(&mut self.waiting_constants) {
            let owner = check.owner;
            let key = (owner, check.span);
            if !self.rejected.contains_key(&key) {
                let mut errors = Vec::new();
                if self.check_or_defer(tables, check, &mut errors) {
                    continue;
                }
                self.rejected.insert(key, errors);
            }
            if !retry.contains(&owner) {
                retry.push(owner);
            }
        }
        tables.finish_results(
            &mut retry,
            |owner| {
                self.waiting_constants
                    .iter()
                    .any(|check| check.owner == owner)
            },
            |reader| self.rejected.retain(|(owner, _), _| *owner != reader),
        );
        for &reader in &retry {
            if let Checking::Body(owner) = reader
                && let Some(built) = self.bodies[builder(tables, owner).index()].get_mut(&owner)
            {
                built.mir = None;
                self.loans.unavailable(owner);
            }
        }
        if !retry.is_empty() && !affected.is_empty() {
            for function in affected {
                if let Some(mir) = self.bodies[builder(tables, function).index()]
                    .get(&function)
                    .and_then(|built| built.mir.as_ref())
                {
                    self.loans.reconsider(function, mir);
                }
            }
            self.settle_loans(tables, loans::Scope::Ready);
        }
        for reader in retry {
            let Checking::Body(owner) = reader else {
                Checker::new(modules, tables, self).retry_declaration(reader.copy());
                continue;
            };
            if let Some((function, thir)) = &mut current
                && owner == *function
            {
                self.retry_body(tables, owner, thir);
            } else {
                let mut nested = thir::Body::default();
                self.retry_body(tables, owner, &mut nested);
                self.keep_for_output(builder(tables, owner), owner, &mut nested);
            }
        }
        for (function, diagnostics) in std::mem::take(&mut self.pending_flow) {
            tables.record_body_diagnostics(function, diagnostics);
        }
    }

    /// Only surviving calls can still cause a borrow error. This recovery
    /// body supplies neither executable MIR nor a summary.
    fn retry_body(&mut self, tables: &mut Tables, owner: DeclarationCopy, thir: &mut thir::Body) {
        let modules = self.modules;
        let name = program::declared_name(modules, owner.definition).0.span;
        let mut checker = Checker::new(modules, tables, self);
        let Some(signature) = checker.check_body(owner, name, thir) else {
            thir.clear();
            return;
        };
        if self.bodies[builder(tables, owner).index()].contains_key(&owner)
            && let Some(mir) = lower::lower_function(
                thir,
                owner.definition,
                signature,
                &tables.types,
                modules,
                None,
            )
        {
            let mut found = Vec::new();
            self.loans
                .check_now(&mir, tables.types.target.pointer_bytes(), &mut found);
            tables.record_body_diagnostics(owner, found);
        }
    }

    /// Execution can need this body before its uncalled dependencies.
    fn load_body(
        &mut self,
        tables: &mut Tables,
        span: Span,
        function: DeclarationCopy,
    ) -> Option<&Built> {
        let module = builder(tables, function);
        if self.bodies[module.index()].contains_key(&function) {
            return self.bodies[module.index()].get(&function);
        }
        if tables.is_checking(function) {
            return None;
        }
        let mut thir = thir::Body::default();
        if !self.build(tables, function, span, &mut thir) {
            return None;
        }
        Some(self.keep_for_output(module, function, &mut thir))
    }

    /// A broken callee can hide a store through a parameter. Recovery can
    /// keep checking its callers, but cannot justify an automatic edit.
    pub(super) fn edit_passes(&mut self, tables: &mut Tables, definition: DefId) -> bool {
        let function = DeclarationCopy {
            definition,
            arguments: ConstArguments::NONE,
        };
        if !has_body(self.modules, tables, function) {
            return false;
        }
        let span = program::entry(self.modules, definition).name.span;
        Checker::new(self.modules, tables, self).begin_module(definition.module);
        let mut reached = FxHashSet::default();
        if !self.prepare(tables, span, function, &mut reached, &mut Vec::new()) {
            return false;
        }
        self.finish_constants(tables);
        reached.into_iter().all(|body| {
            self.loans.summary(body).is_some()
                && !tables.is_provisional(Checking::Body(body))
                && self.bodies[builder(tables, body).index()]
                    .get(&body)
                    .is_some_and(|built| built.mir.is_some())
        })
    }

    /// Prepare a body for execution. Calls behind branches can wait until
    /// execution reaches them unless their effects matter to the borrow check.
    fn prepare(
        &mut self,
        tables: &mut Tables,
        span: Span,
        function: DeclarationCopy,
        reached: &mut FxHashSet<DeclarationCopy>,
        skipped_calls: &mut Vec<DeclarationCopy>,
    ) -> bool {
        if reached.contains(&function) {
            return true;
        }
        let mut pending = vec![function];
        while let Some(next) = pending.pop() {
            if tables.blocked_by_limit(next) {
                return false; // reported
            }
            if !reached.insert(next) {
                continue;
            }
            let Some(built) = self.load_body(tables, span, next) else {
                continue;
            };
            let Some(callee) = &built.mir else {
                skipped_calls.extend_from_slice(&built.calls);
                continue;
            };
            pending.extend(loans::dependencies(callee));
        }
        self.settle_loans(tables, loans::Scope::Reached(reached));
        true
    }

    /// A late error rules out execution just like an early one.
    pub(super) fn settle_loans(&mut self, tables: &mut Tables, scope: loans::Scope<'_>) {
        let modules = self.modules;
        let pointer_bytes = tables.types.target.pointer_bytes();
        let found = self.loans.settle(pointer_bytes, scope, |callee| {
            has_body(modules, tables, callee)
        });
        for (function, diagnostics) in found {
            self.record_flow(tables, function, diagnostics);
        }
    }

    fn record_flow(
        &mut self,
        tables: &mut Tables,
        function: DeclarationCopy,
        diagnostics: Vec<Diagnostic>,
    ) {
        if diagnostics.is_empty() {
            return;
        }
        if diagnostics.iter().any(Diagnostic::is_error) {
            self.bodies[builder(tables, function).index()]
                .get_mut(&function)
                .expect("a checked body was built")
                .mir = None;
        }
        tables.record_body_diagnostics(function, diagnostics);
    }
}

/// Whether the current program can supply a body. Saved dependencies can
/// refer to deleted declarations or copies that are no longer made.
pub(super) fn has_body(
    modules: &[program::Module],
    tables: &Tables,
    function: DeclarationCopy,
) -> bool {
    if tables.instance_module(function).is_none() {
        return false;
    }
    let DefId { module, index } = function.definition;
    let Some(entry) = modules[module.index()].declarations.get(index) else {
        return false;
    };
    matches!(&entry.kind, EntryKind::Function(function) if function.runs == Runs::Body)
}

impl check::ConstEvaluator for Session<'_> {
    fn finish_constants(&mut self, tables: &mut Tables) {
        if !self.waiting_constants.is_empty() {
            self.validate_constants(tables, None);
        }
    }

    /// Check the entry expression along the path taken by the interpreter.
    fn evaluate(
        &mut self,
        tables: &mut Tables,
        definition: DefId,
        body: &thir::Body,
        expression: Id<thir::Expr>,
        captures: &[Id<thir::Variable>],
        temporaries: &[Id<thir::Variable>],
    ) -> Result<Option<interpreter::Evaluation>, interpreter::Failure> {
        let modules = self.modules;
        let span = body.exprs.span(expression);
        let owner = tables.building();
        let module_value = matches!(owner, Some(Checking::Declaration(copy)) if
            matches!(program::entry(modules, copy.definition).kind, EntryKind::Constant));
        if !self.rejected.is_empty()
            && let Some(owner) = owner
            && let Some(errors) = self.rejected.remove(&(owner, span))
        {
            let mut checker = Checker::new(modules, tables, self);
            errors.into_iter().for_each(|error| checker.report(error));
            return Ok(None);
        }
        let ty = body.exprs[expression].ty;
        let mut remaining = constant::AGGREGATE_BUDGET + constant::AGGREGATE_VALUE_COST;
        let depth = constant::MAX_AGGREGATE_DEPTH;
        let result = match constant_shape(&tables.types, ty, depth, &mut remaining) {
            Ok(result) => result,
            Err(message) => {
                let mut checker = Checker::new(modules, tables, self);
                checker.error(diagnostics::INVALID_OPERATION, message, span);
                return Ok(None);
            }
        };
        let types = &tables.types;
        let lowered = lower::lower_constant(
            body,
            definition,
            expression,
            captures,
            temporaries,
            types,
            modules,
        );
        let Some(mir) = lowered.map(Arc::new) else {
            return Ok(None);
        };
        let mut reached = FxHashSet::default();
        let mut skipped_calls = Vec::new();
        // The entry check keeps its summaries while the interpreter can
        // ask the session to prepare more bodies.
        let mut entry_loans = Some(loans::Analysis::default());
        for function in loans::dependencies(&mir) {
            if !module_value
                && !self.prepare(tables, span, function, &mut reached, &mut skipped_calls)
            {
                return Ok(None);
            }
            if (module_value || matches!(owner, Some(Checking::Body(_))))
                && self
                    .loans
                    .pending(function, |f| has_body(modules, tables, f))
            {
                entry_loans = None;
            } else if let Some(ready) = &mut entry_loans {
                ready.restore(function, &self.loans);
            }
        }
        let target = tables.types.target;
        // Looking up a callee and copying a captured argument are separate
        // interpreter operations. Only the first can start another check.
        let shared = RefCell::new(&mut *tables);
        let mut calls = Vec::new();
        let mut mir_of = |copy| {
            let mut current = shared.borrow_mut();
            if module_value {
                if current.blocked_by_limit(copy) {
                    return None;
                }
                reached.insert(copy);
                let built = self.load_body(&mut current, span, copy)?;
                if built.mir.is_none() {
                    skipped_calls.extend_from_slice(&built.calls);
                }
            } else if !self.prepare(&mut current, span, copy, &mut reached, &mut skipped_calls) {
                return None;
            }
            let module = builder(&current, copy).index();
            current.read_result(Checking::Body(copy));
            // An active function has no MIR. The checker already reports
            // that cycle, and no result from the function needs validation.
            let mir = self.bodies[module].get(&copy)?.mir.clone()?;
            if !self.loans.is_settled()
                && self.loans.pending(copy, |f| has_body(modules, &current, f))
            {
                calls.push(copy);
            }
            Some(mir)
        };
        let mark_bytes = |index: usize, parts: &[u64], bytes: &mut [bool]| {
            let types = &shared.borrow().types;
            let ty = parts
                .iter()
                .fold(body.variables[captures[index]].ty, |ty, &part| {
                    layout::part_placed(types, ty, part).1
                });
            layout::mark_value_bytes(types, ty, bytes);
        };
        let runtime_variables = interpreter::Captures::new(captures.len(), &mark_bytes);
        let mut found = Vec::new();
        let (mut evaluated, path) = flow::check_constant(
            &mir,
            entry_loans.as_ref(),
            target.pointer_bytes(),
            &mut found,
            |check| {
                interpreter::run_function(
                    &mir,
                    &result,
                    runtime_variables,
                    target,
                    &mut mir_of,
                    check,
                )
            },
        );
        // A rejected body still depends on its callees. Follow saved
        // edges for invalidation only, without preparing them to run.
        while let Some(next) = skipped_calls.pop() {
            if reached.insert(next)
                && let Some(built) = self.bodies[builder(tables, next).index()].get(&next)
            {
                skipped_calls.extend_from_slice(&built.calls);
            }
        }
        if let Some(owner) = owner {
            tables.record_run_bodies(owner, reached);
        }
        if (path.is_some() || !calls.is_empty())
            && let Some(owner) = owner
            && (module_value || matches!(owner, Checking::Body(_)))
        {
            let check = WaitingConstant {
                owner,
                span,
                entry: path.map(|path| (mir, path)),
                calls,
            };
            if !self.check_or_defer(tables, check, &mut found) {
                evaluated = Ok(None);
            }
        }
        let mut checker = Checker::new(modules, tables, self);
        found.into_iter().for_each(|found| checker.report(found));
        evaluated
    }
}

/// The module whose compile builds the body of `function`: its own; a copy's,
/// the module that made it, once for the program.
fn builder(tables: &Tables, function: DeclarationCopy) -> ModuleId {
    tables.result_module(Checking::Body(function))
}

/// How the interpreter holds a value of `ty` and what it refers to, at most
/// `depth` values in values deep and within the `remaining` budget; the
/// error says why no constant can hold one.
fn constant_shape(
    types: &semantic_types::Types,
    ty: semantic_types::TypeId,
    depth: usize,
    remaining: &mut usize,
) -> Result<interpreter::ConstantShape, &'static str> {
    use interpreter::ConstantShape;
    use semantic_types::Type;

    *remaining = remaining
        .checked_sub(constant::AGGREGATE_VALUE_COST)
        .ok_or(interpreter::AGGREGATE_LIMIT)?;
    let nests = matches!(types[ty], Type::Reference { .. } | Type::Slice { .. })
        || matches!(
            types.representation(ty),
            Some(
                layout::Representation::Record { .. }
                    | layout::Representation::Repeat { .. }
                    | layout::Representation::Variants { .. }
            )
        );
    if nests && depth == 0 {
        return Err(interpreter::AGGREGATE_LIMIT);
    }
    let mut nested = |ty| constant_shape(types, ty, depth.saturating_sub(1), remaining);
    Ok(match &types[ty] {
        Type::Bool => ConstantShape::Bool,
        Type::Integer(integer) => ConstantShape::Integer(integer.bits),
        Type::Float(float) => ConstantShape::Float(float.class()),
        Type::RawPointer { .. } => ConstantShape::RawPointer,
        Type::CString => ConstantShape::CString,
        Type::Str => ConstantShape::Str,
        Type::Array {
            element, length, ..
        } => {
            let length = length.laid_out_length();
            if length == 0 {
                return Ok(ConstantShape::Record(Box::default()));
            }
            ConstantShape::Array {
                length,
                stride: layout::layout(types, *element).0,
                element: Box::new(nested(*element)?),
            }
        }
        _ if let Some(layout::Representation::Record { offsets, .. }) =
            types.representation(ty) =>
        {
            ConstantShape::Record(
                (offsets.iter().copied().zip(types.field_types(ty)))
                    .map(|(offset, ty)| Ok((offset, nested(ty)?)))
                    .collect::<Result<_, _>>()?,
            )
        }
        _ if let Some(layout::Representation::Variants { payload_offset, .. }) =
            types.representation(ty) =>
        {
            let (tag, _) = layout::enum_placed(types, ty);
            let semantic_types::Type::Integer(tag) = types[tag] else {
                unreachable!("a tag is an integer")
            };
            ConstantShape::Variants {
                tag: tag.bits,
                payload_offset: *payload_offset,
                payloads: (types.part_types(ty))
                    .map(|payload| payload.map(&mut nested).transpose())
                    .collect::<Result<_, _>>()?,
            }
        }
        ty if ty.borrows() == Some(true) => {
            return Err(
                "a constant cannot hold a mutable reference, as all its uses would share one value",
            );
        }
        &Type::Reference { target, .. } => ConstantShape::Reference {
            size: layout::layout(types, target).0,
            target: Box::new(nested(target)?),
        },
        &Type::Slice { element, .. } => ConstantShape::Slice {
            stride: layout::layout(types, element).0,
            element: Box::new(nested(element)?),
        },
        _ => return Err(interpreter::ADDRESS_NOT_KNOWN),
    })
}
