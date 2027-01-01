//! A compile of a program: checks every declaration in the
//! order declarations ask for each other (docs/ir-design.md), and lowers each
//! function. What each declaration's check finds is kept in `check::Tables`,
//! so a declaration is checked the first time anything needs it; what the
//! phases after checking make of each body is kept in the `session`.
//!
//! On an edit, reuse settles each group of dependent results together.
//! Each reused body brings back its executable MIR and loan summary.

use std::collections::HashMap;
use std::sync::Arc;

#[cfg(any(test, feature = "incremental"))]
use check::incremental::Tracking;
use check::observe::{Observations, Sink};
use check::{Checker, ModuleChecks, Tables};
use diagnostics::Diagnostic;
use diagnostics::fix;
use diagnostics::fix::Fix;
use eval::interpreter::Failure;
use eval::interpreter::program::{Stream, Written};
use flow::loans;
use ids::{ConstArguments, DeclarationCopy, DefId, ModuleId};
#[cfg(any(test, feature = "incremental"))]
use incremental::{Cache, ModuleResults};
use machine::Machine;
use mir::DebugTypes;
use model::entries::{Entry, EntryKind, Runs};
use model::semantic_types::{Type, TypeId, Types};
use model::thir;
use runtime_abi::abi::PANIC_EXIT_CODE;
use runtime_abi::messages::panic_text;
use rustc_hash::{FxHashMap, FxHashSet};
use session::Session;
use source::{Origin, Owner, SourceMap, Span};

#[cfg(any(test, feature = "incremental"))]
mod incremental;
pub mod session;

/// A module keeps its slot when an edit removes its last import.
/// Only incremental builds carry bodies and loan summaries forward.
enum Modules {
    Fresh(Vec<Option<ModuleChecks>>),
    #[cfg(any(test, feature = "incremental"))]
    Declarations(Cache),
    #[cfg(any(test, feature = "incremental"))]
    WholeProgram(Cache),
}

/// The consumer travels with its results so reuse cannot pair observations
/// from one compile with the declarations of another.
pub struct Results<O = ()> {
    modules: Modules,
    /// The type table the results are in; `None` before a compile.
    types: Option<Types>,
    /// A startup error from `run_hosted`, outside the reusable modules.
    entry_error: Option<Diagnostic>,
    observer: O,
}

impl Default for Results {
    fn default() -> Self {
        Results {
            modules: Modules::Fresh(Vec::new()),
            types: None,
            entry_error: None,
            observer: (),
        }
    }
}

impl Results {
    #[cfg(any(test, feature = "incremental"))]
    /// No results yet, of a session that gives each compile's results to
    /// the next: its compiles record what each result reads, so the next
    /// can reuse what it did not change.
    pub fn reusable() -> Results {
        Results {
            modules: Modules::Declarations(Cache::default()),
            ..Results::default()
        }
    }
    /// Attach once. A new consumer needs all declarations, including
    /// those a previous plain check could otherwise have reused.
    pub fn observe<O: Observations>(self) -> Results<O> {
        self.empty()
    }
}

impl<O> Results<O> {
    pub fn observer(&self) -> &O {
        &self.observer
    }

    fn checks(&self, module: ModuleId) -> &ModuleChecks {
        let slot = module.index();
        let checks = match &self.modules {
            Modules::Fresh(checks) => checks[slot].as_ref(),
            #[cfg(any(test, feature = "incremental"))]
            Modules::Declarations(cache) | Modules::WholeProgram(cache) => {
                cache.modules[slot].as_ref().map(|result| &result.checks)
            }
        };
        checks.expect("the compile reached this module")
    }

    fn empty<T: Default>(self) -> Results<T> {
        let modules = match self.modules {
            Modules::Fresh(_) => Modules::Fresh(Vec::new()),
            #[cfg(any(test, feature = "incremental"))]
            Modules::Declarations(_) | Modules::WholeProgram(_) => {
                Modules::Declarations(Cache::default())
            }
        };
        Results {
            modules,
            types: None,
            entry_error: None,
            observer: T::default(),
        }
    }
}

/// What a consumer needs after a function passes through flow.
pub enum Output<'a> {
    Mir(&'a mut dyn FnMut(CheckedFunction)),
    WithThir(&'a mut dyn FnMut(CheckedFunction)),
}

/// One checked body, delivered once even if several modules call it.
#[derive(Clone)]
pub struct CheckedFunction<'c> {
    pub function: DeclarationCopy,
    /// The module that built it.
    pub module: ModuleId,
    /// The checked tree when requested.
    pub thir: Option<&'c thir::Body>,
    /// Its path-checked MIR, `None` when checking it found an error.
    pub mir: Option<Arc<mir::Body>>,
    /// Checked MIR of a body built by another module, when available.
    pub imported_mir: &'c dyn Fn(DeclarationCopy) -> Option<&'c Arc<mir::Body>>,
    pub types: &'c Types, // the compile's types so far, which the bodies name
    /// The compile's debug types so far, which `mir` names; only in a debug
    /// build.
    pub debug_types: Option<&'c DebugTypes>,
}

/// What a program did when `interpret` ran it.
pub struct Interpreted {
    pub output: Vec<Written>, // with the panic text last, if it stopped with one
    pub exit_code: u8,        // as a program's parent on Linux sees it: the low 8 bits
}

/// Compiles `program` as `run` does, then runs it from its entry
/// file's `main` with no backend or system (`eval::interpreter::program`).
/// Gives what the compile found and, when that left a program to start, what
/// it did. A program that cannot be checked has only loading's errors, and
/// does not start.
pub fn interpret(
    program: &model::program::Program,
    target: &'static Machine,
) -> (Results, Option<Interpreted>) {
    let mut bodies = HashMap::new();
    let (results, entry) = run_hosted(
        program,
        target,
        false,
        Some(Output::Mir(&mut |checked| {
            if let Some(body) = checked.mir {
                bodies.insert(checked.function, body);
            }
        })),
    );
    let Some((main, _)) = entry else {
        return (results, None);
    };
    let main_function = DeclarationCopy {
        definition: main,
        arguments: ConstArguments::NONE,
    };
    let mut mir_of = |function| bodies.get(&function).cloned();
    let outcome = eval::interpreter::program::run(&bodies[&main_function], target, &mut mir_of);
    let mut output = outcome.output;
    let exit_code = match outcome.ending {
        Ok(code) => code as u8,
        Err(Failure::Stopped {
            message,
            function,
            span,
        }) => {
            let origin = Origin {
                owner: Owner::Declaration(function),
                span,
            };
            let map = program.source_map();
            let (file, span) = map.locate(&origin);
            let text = panic_text(&program.root, file, message.as_bytes(), span);
            output.push(Written {
                stream: Stream::Stderr,
                text,
            });
            PANIC_EXIT_CODE as u8
        }
        Err(Failure::NoMir { .. }) => unreachable!("each function of a checked program has MIR"),
        Err(Failure::RuntimeVariable { .. }) => {
            unreachable!("only compile-time entries can have unavailable captures")
        }
    };
    let interpreted = Interpreted { output, exit_code };
    (results, Some(interpreted))
}

/// Diagnostics and the files their labels and fixes refer to in this load.
/// An editor keeps `Results` across edits and discards the report.
#[derive(Default)]
pub struct Report {
    pub diagnostics: Vec<Diagnostic>,
    pub sources: SourceMap,
}

impl Report {
    /// A project error found before any modules were loaded.
    pub fn project_error(problem: Diagnostic) -> Report {
        Report {
            diagnostics: vec![problem],
            ..Report::default()
        }
    }
}

/// Loading diagnostics first, then each check diagnostic once in label,
/// code and message order. Reusing results can change the order of checks.
/// A failed load or incomplete tree shows only loading diagnostics, even
/// if an editor kept results from an earlier check.
pub fn reported<O>(program: &model::program::Program, results: &Results<O>) -> Report {
    let complete = |id: &ModuleId| program.modules[id.index()].ast.complete;
    let mut checked = Vec::new();
    if program.checkable
        && program.order.iter().all(complete)
        && let Some(types) = &results.types
    {
        let checks = program.order.iter().map(|&id| results.checks(id));
        checked = ModuleChecks::live_diagnostics(checks, program, types);
        checked.extend(results.entry_error.clone());
    }
    if checked.is_empty() && program.diagnostics.is_empty() {
        return Report::default();
    }
    let mut shown = program.diagnostics.clone();
    let map = program.source_map();
    fn places<'a>(
        map: &'a SourceMap,
        diagnostic: &'a Diagnostic,
    ) -> impl Iterator<Item = (&'a std::ffi::OsStr, u32, u32)> {
        diagnostic.labels.iter().map(|label| {
            let (file, span) = map.locate(&label.at);
            (file.disk_path().as_os_str(), span.start, span.end)
        })
    }
    let order = |a: &Diagnostic, b: &Diagnostic| {
        places(&map, a)
            .cmp(places(&map, b))
            .then_with(|| a.code.id.cmp(b.code.id))
            .then_with(|| a.message.cmp(&b.message))
            .then_with(|| {
                a.labels
                    .iter()
                    .map(|l| &l.message)
                    .cmp(b.labels.iter().map(|l| &l.message))
            })
    };
    // The checker already filters errors shared with a generic declaration.
    // Different call sites can explain independent errors on the same line.
    checked.sort_by(order);
    checked.dedup_by(|a, b| order(a, b).is_eq());
    if let Some(types) = &results.types {
        fix::verify(&mut checked, &program.root, &map, |edits| {
            let passed = checked_edits(program, types.target, edits);
            move |owner| matches!(owner, Owner::Declaration(id) if passed.contains(id))
        });
    }
    shown.extend(checked);
    Report {
        diagnostics: shown,
        sources: map,
    }
}

/// A type error can prevent lowering. Only the edited body can tell us if
/// the proposed reads and writes pass flow. Never reuse this trial in the editor.
fn checked_edits(
    program: &model::program::Program,
    target: &'static Machine,
    edits: &[&Fix],
) -> FxHashSet<DefId> {
    let mut by_module = FxHashMap::<ModuleId, Vec<&Fix>>::default();
    let mut functions = FxHashSet::default();
    for &edit in edits {
        let Owner::Declaration(id) = edit.at.owner else {
            continue;
        };
        // No single body can prove an edit for every copy of a generic.
        let entry = model::program::entry(&program.modules, id);
        if !matches!(entry.kind, EntryKind::Function(_)) || !entry.copy_parameters.is_empty() {
            continue;
        }
        functions.insert(id);
        by_module.entry(id.module).or_default().push(edit);
    }
    if functions.is_empty() {
        return functions;
    }
    let mut trial = program.modules.clone();
    for (id, mut edits) in by_module {
        let module = &program.modules[id.index()];
        edits.sort_unstable_by_key(|edit| std::cmp::Reverse(edit.at.span.start));
        let text = fix::edited(
            &module.ast.file.text,
            edits
                .into_iter()
                .map(|edit| (edit.at.span, edit.new_text.as_str())),
        );
        let Some(edited) = project::loading::with_edits(module, text) else {
            return FxHashSet::default();
        };
        trial[id.index()] = edited;
    }
    let mut tables = Tables::new(&trial, Types::new(target));
    let mut session = Session::new(&trial, false, None);
    for &id in &program.order {
        let mut checker = Checker::new(&trial, &mut tables, &mut session);
        checker.begin_module(id);
        checker.declare_types(id);
    }
    functions.retain(|&id| session.edit_passes(&mut tables, id));
    functions
}

/// Check the program for `target`, lowering concrete bodies to MIR.
/// `debug_info` requests debugger types. The target determines the width
/// of `isize` and `usize`. A missing module or import cycle prevents
/// checking and leaves only the program's loading diagnostics.
///
/// Start with `Results::default()` or pass back reusable results from the
/// previous run. Reused bodies keep their diagnostics and MIR without
/// calling `output` again. For complete output, start fresh. A body built
/// early for a constant waits for its turn. Only `Output::WithThir` keeps
/// its checked tree until delivery.
pub fn run<'p, O: Observations>(
    program: &'p model::program::Program,
    target: &'static Machine,
    previous: Results<O>,
    debug_info: bool,
    output: Option<Output<'p>>,
) -> Results<O> {
    if !program.checkable {
        return previous.empty();
    }
    let modules = program.modules.as_slice();
    let mut reached = vec![false; modules.len()];
    for id in &program.order {
        reached[id.index()] = true;
    }
    #[cfg(any(test, feature = "incremental"))]
    let previous = previous.prepare(modules, target, &reached);
    #[cfg(not(any(test, feature = "incremental")))]
    let previous = previous.empty::<O>();
    #[cfg(any(test, feature = "incremental"))]
    let mut kept = match previous.modules {
        Modules::WholeProgram(_) => return previous,
        Modules::Declarations(cache) => Some(cache),
        Modules::Fresh(_) => None,
    };
    let types = match previous.types {
        #[cfg(any(test, feature = "incremental"))]
        Some(mut types) => {
            types.begin_reuse();
            types
        }
        _ => Types::new(target),
    };
    let mut tables = Tables::new(modules, types);
    let mut observer = previous.observer;
    let mut session =
        Session::new(modules, debug_info, output).observe(observer.begin_check(modules.len()));
    #[cfg(any(test, feature = "incremental"))]
    if kept.is_some() {
        session.tracking = Some(Tracking::new(modules.len()));
    }
    // One THIR body for every function, so its memory is reused.
    let mut thir = thir::Body::default();
    for &id in &program.order {
        #[cfg(any(test, feature = "incremental"))]
        let cached = kept.as_mut().and_then(|cache| {
            let module = cache.modules.get_mut(id.index())?.take()?;
            Some((module, &cache.loans))
        });
        Checker::new(modules, &mut tables, &mut session).begin_module(id);
        compile_module(
            &mut tables,
            &mut session,
            id,
            #[cfg(any(test, feature = "incremental"))]
            cached,
            &mut thir,
        );
        #[cfg(any(test, feature = "incremental"))]
        if kept.is_some() {
            session.reuse(&mut tables).finish_module(id);
        }
    }
    if let Some(index) = session.observer.take().and_then(Sink::program) {
        index.finish();
    }
    let (checks, types) = tables.into_results();
    // A disconnected file keeps its module id but no results.
    let checked = checks
        .into_iter()
        .zip(reached)
        .map(|(checks, reached)| reached.then_some(checks));
    #[cfg(any(test, feature = "incremental"))]
    let modules = match session.tracking.take() {
        Some(tracking) => {
            Modules::Declarations(Cache::save(checked, tracking.snapshots(), session))
        }
        None => Modules::Fresh(checked.collect()),
    };
    #[cfg(not(any(test, feature = "incremental")))]
    let modules = Modules::Fresh(checked.collect());
    Results {
        modules,
        types: Some(types),
        entry_error: None,
        observer,
    }
}

/// Compiles every body for a hosted executable and validates startup.
/// Gives `main` and whether it returns an exit code when the program can
/// start. A library has no entry module, and a program with errors cannot
/// start. Reports an invalid `main` outside the reusable module checks.
pub fn run_hosted<'p>(
    program: &'p model::program::Program,
    target: &'static Machine,
    debug_info: bool,
    output: Option<Output<'p>>,
) -> (Results, Option<(DefId, bool)>) {
    let mut results = run(program, target, Results::default(), debug_info, output);
    let entry = hosted_entry(program, &mut results);
    (results, entry)
}

fn hosted_entry(program: &model::program::Program, results: &mut Results) -> Option<(DefId, bool)> {
    let entry = program.entry?;
    let checked = program
        .order
        .iter()
        .flat_map(|&id| results.checks(id).emitted_diagnostics());
    if !program.checkable
        || program
            .diagnostics
            .iter()
            .chain(checked)
            .any(Diagnostic::is_error)
    {
        return None;
    }
    let module = &program.modules[entry.index()];
    let main = module.names.declarations.get("main").and_then(|&index| {
        let declared = module.declarations.entry(index);
        let EntryKind::Function(function) = &declared.kind else {
            return None;
        };
        let definition = DefId {
            module: entry,
            index,
        };
        let takes_nothing = function.parameters.is_empty() && declared.copy_parameters.is_empty();
        (function.runs == Runs::Body).then_some((definition, declared.name, takes_nothing))
    });
    let checks = results.checks(entry);
    let no_entry_point = |span: Span| {
        Diagnostic::new(
            diagnostics::INVALID_ENTRY_POINT,
            "program entrypoint must be a local body-backed `fn main()` or `fn main() -> i32`",
        )
        .label(&checks.file, span, "")
    };
    let Some((definition, name, takes_nothing)) = main else {
        results.entry_error = Some(no_entry_point(Span::at(0)));
        return None;
    };
    let signature = checks
        .declaration_type(definition.index)
        .expect("a fresh compile checked the entry signature");
    let types = (results.types.as_ref()).expect("a compile that checked keeps its types");
    let exit_code = match &types[signature] {
        Type::Function { result, .. } if takes_nothing => match types.real(*result) {
            TypeId::VOID => Some(false),
            TypeId::I32 => Some(true),
            _ => None,
        },
        _ => None,
    };
    if exit_code.is_none() {
        results.entry_error = Some(no_entry_point(name.span));
    }
    exit_code.map(|code| (definition, code))
}

/// Checks each declaration of `module` where it is declared, used or not,
/// and hands each function with a body on (`Session::hand_on`).
fn compile_module<'p>(
    tables: &mut Tables,
    session: &mut Session<'p, '_>,
    module: ModuleId,
    #[cfg(any(test, feature = "incremental"))] mut cached: Option<(
        ModuleResults,
        &loans::Analysis,
    )>,
    thir: &mut thir::Body,
) {
    let modules = session.modules;
    // New dependencies can change which declaration first reaches a cycle.
    // Restore proven groups early, but start new checks only in source order.
    #[cfg(any(test, feature = "incremental"))]
    let mut waiting = cached
        .as_mut()
        .map(|(old, previous)| old.restore_unaffected(tables, session, previous))
        .unwrap_or_default();
    Checker::new(modules, tables, session).declare_types(module);
    #[cfg(any(test, feature = "incremental"))]
    let mut dependency_order = Vec::new();
    for (index, entry) in modules[module.index()].declarations.in_order() {
        let definition = DefId { module, index };
        #[cfg(any(test, feature = "incremental"))]
        if let Some((cached, previous)) = &mut cached
            && let Some(groups) = waiting.remove(&definition)
        {
            // Earlier checks can give a caller the same signature and loans.
            build_pending_copies(tables, session, thir);
            if let Some(waiting) = cached.retry_readers(groups, tables, session, previous) {
                dependency_order.push(waiting);
                continue;
            }
        }
        compile_declaration(tables, session, definition, entry, thir);
    }
    build_pending_copies(tables, session, thir);
    #[cfg(any(test, feature = "incremental"))]
    if let Some((cached, previous)) = &mut cached
        && !dependency_order.is_empty()
    {
        cached.restore_callers(dependency_order, tables, session, previous);
        session.resume_deferred(tables, thir);
        build_pending_copies(tables, session, thir);
    }
    session.settle_loans(tables, loans::Scope::ModuleEnd);
    session.resume_deferred(tables, thir);
}

/// Build only copies requested by this compile. Each body may request more.
fn build_pending_copies(tables: &mut Tables, session: &mut Session<'_, '_>, thir: &mut thir::Body) {
    while let Some(copy) = tables.next_copy() {
        session.hand_on(tables, copy, thir);
    }
}

/// Concrete functions go through the build session. An open generic
/// gets a tree check even if nothing calls it.
fn compile_declaration<'p>(
    tables: &mut Tables,
    session: &mut Session<'p, '_>,
    definition: DefId,
    entry: &Entry,
    thir: &mut thir::Body,
) {
    let modules = session.modules;
    let EntryKind::Function(_) = entry.kind else {
        Checker::new(modules, tables, session).check_declaration(definition);
        return;
    };
    let function = DeclarationCopy {
        definition,
        arguments: ConstArguments::NONE,
    };
    if entry.copy_parameters.is_empty() {
        session.hand_on(tables, function, thir);
        return;
    }
    #[cfg(any(test, feature = "incremental"))]
    if session
        .tracking
        .as_ref()
        .is_some_and(|tracking| tracking.reused_body(tables, function))
    {
        Checker::new(modules, tables, session).check_declaration(definition);
        return;
    }
    session.check_tree(tables, function, entry.name.span, thir);
}

#[cfg(test)]
mod tests;
