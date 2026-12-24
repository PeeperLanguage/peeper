//! The session of one compile: it holds what the phases after checking make
//! of the compile's bodies, and decides when they make it. A checker asks it
//! for a value at compile time (`check::ConstEvaluator`); the compile asks it for
//! each function in order (`hand_on`). Each body is checked, lowered and
//! path-checked once, by whichever comes first.

use std::cell::RefCell;
use std::sync::Arc;

use arena::Id;
use check::Checker;
use check::Checking;
use check::Tables;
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
        let modules = self.modules;
        let module = builder(tables, function).index();
        // Checking a reused body again would duplicate its diagnostics.
        assert!(
            !tables.is_settled(Checking::Body(function)),
            "a body is built once a compile"
        );
        let mut checker = Checker::new(modules, tables, self);
        let signature = checker.body_signature(function, used_at);
        if !checker.check_body(function, signature, used_at, thir) {
            self.loans.unavailable(function);
            self.bodies[module].insert(function, Built::default());
            return false;
        }
        let types = &tables.types;
        let mir = lower::lower_function(
            thir,
            function.definition,
            signature,
            types,
            modules,
            self.debug_types.as_mut(),
        )
        .map(Arc::new);
        let mut found = Vec::new();
        match &mir {
            Some(mir) => {
                let semantic_types::Type::Function { result, .. } = &types[signature] else {
                    unreachable!("a checked body has a function type")
                };
                flow::variable_state::report_variable_state_errors(mir, &mut found);
                flow::unreachable::warn_unreachable_code(mir, &mut found);
                let pointer_bytes = types.target.pointer_bytes();
                flow::returned_addresses::report_returned_addresses(mir, pointer_bytes, &mut found);
                // The missing-return label points at the closing brace.
                let result_text = || program::type_text(modules, types, *result);
                flow::missing_return::report_missing_return(mir, result_text, &mut found);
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
        let failed = tables.record_body_diagnostics(function, found);
        let built = self.bodies[module].entry(function).or_default();
        if tables.records_reads()
            && let Some(mir) = &mir
        {
            let calls: FxHashSet<_> = mir.named_functions().collect();
            built.calls = calls.into_iter().collect();
        }
        built.mir = mir.filter(|_| !failed);
        true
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
            let module = builder(tables, next);
            let built = if let Some(built) = self.bodies[module.index()].get(&next) {
                built
            } else {
                if tables.is_checking(next) {
                    continue;
                }
                let mut thir = thir::Body::default();
                if !self.build(tables, next, span, &mut thir) {
                    continue;
                }
                self.keep_for_output(module, next, &mut thir)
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
            if tables.record_body_diagnostics(function, diagnostics) {
                let module = builder(tables, function).index();
                let built = self.bodies[module]
                    .get_mut(&function)
                    .expect("a waiting body was built");
                built.mir = None;
            }
        }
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
        let mut entry_loans = loans::Analysis::default();
        for function in loans::dependencies(&mir) {
            if !self.prepare(tables, span, function, &mut reached, &mut skipped_calls) {
                return Ok(None);
            }
            entry_loans.restore(function, &self.loans);
        }
        let target = tables.types.target;
        // Looking up a callee and copying a captured argument are separate
        // interpreter operations. Only the first can start another check.
        let shared = RefCell::new(&mut *tables);
        let mut mir_of = |copy| {
            let mut current = shared.borrow_mut();
            if !self.prepare(&mut current, span, copy, &mut reached, &mut skipped_calls) {
                return None;
            }
            let module = builder(&current, copy).index();
            self.bodies[module].get(&copy)?.mir.clone()
        };
        let mark_bytes = |index: usize, bytes: &mut [bool]| {
            let ty = body.variables[captures[index]].ty;
            layout::mark_value_bytes(&shared.borrow().types, ty, bytes);
        };
        let runtime_variables = interpreter::Captures::new(captures.len(), &mark_bytes);
        let mut found = Vec::new();
        let evaluated = flow::check_constant(
            &mir,
            &entry_loans,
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
        tables.record_run_bodies(reached);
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
