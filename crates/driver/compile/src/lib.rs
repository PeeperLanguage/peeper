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

use check::Checker;
use check::Checking;
use check::ModuleChecks;
use check::Tables;
use diagnostics::Diagnostic;
use diagnostics::fix;
use diagnostics::fix::Fix;
use eval::interpreter::Failure;
use eval::interpreter::program::Stream;
use eval::interpreter::program::Written;
use flow::loans;
use ids::ConstArguments;
use ids::DeclarationCopy;
use ids::DefId;
use ids::ModuleId;
use machine::Machine;
use mir::DebugTypes;
use model::editor_facts::Fact;
use model::entries::Entry;
use model::entries::EntryKind;
use model::entries::Runs;
use model::semantic_types::Type;
use model::semantic_types::TypeId;
use model::semantic_types::Types;
use model::thir;
use reuse::GroupDecision;
use runtime_abi::abi::PANIC_EXIT_CODE;
use runtime_abi::messages::panic_text;
use rustc_hash::FxHashMap;
use rustc_hash::FxHashSet;
use session::Session;
use source::Origin;
use source::Owner;
use source::SourceMap;
use source::Span;

mod reuse;
pub mod session;

/// What a compile found, kept for the next compile of the same program.
#[derive(Default)]
pub struct Results {
    /// By module id; `None` for a module the compile did not reach.
    modules: Vec<Option<ModuleResults>>,
    /// One result per concrete function, shared across module boundaries.
    loans: loans::Analysis,
    /// The type table the results are in; `None` before a compile.
    types: Option<Types>,
    /// A startup error from `run_hosted`, outside the reusable modules.
    entry_error: Option<Diagnostic>,
    reuse: ReuseMode,
    editor: bool,
}

/// A one-off build records no reads. An editor can reuse individual
/// declarations after an edit or keep the whole check on an unchanged save.
#[derive(Default, PartialEq, Eq)]
enum ReuseMode {
    #[default]
    Disabled,
    Declarations,
    WholeProgram,
}

impl Results {
    /// No results yet, of a session that gives each compile's results to
    /// the next: its compiles record what each result reads, so the next
    /// can reuse what it did not change.
    pub fn reusable() -> Results {
        Results {
            reuse: ReuseMode::Declarations,
            ..Results::default()
        }
    }

    /// Collect editor facts, with or without reuse. Enabling this on a
    /// previous compile without facts requires a fresh check of its text.
    pub fn with_editor(self) -> Results {
        if self.editor {
            return self;
        }
        Results {
            editor: true,
            reuse: self.reuse,
            ..Results::default()
        }
    }

    /// Facts written in one module, or the whole program for `None`.
    /// Only the original check records facts, even for an imported generic.
    pub fn facts(&self, only: Option<ModuleId>) -> impl Iterator<Item = (Checking, &Fact)> {
        let modules = match only {
            Some(id) => {
                let index = id.index();
                self.modules.get(index..=index).unwrap_or_default()
            }
            None => &self.modules,
        };
        (modules.iter().flatten()).flat_map(|module| module.checks.facts())
    }

    /// The declarations with a result this compile reused instead of
    /// checking it again. Only tests read it: it is how a test outside this
    /// crate sees that an edit leaves what it does not touch unchecked.
    pub fn reused(&self) -> impl Iterator<Item = DefId> + '_ {
        let all = self.reuse == ReuseMode::WholeProgram;
        self.modules
            .iter()
            .flatten()
            .flat_map(|module| module.checks.reuse_status())
            .filter_map(move |(id, reused)| (all || reused).then_some(id))
    }

    /// What the compile found of `module`, one it reached.
    fn checks(&self, module: ModuleId) -> &ModuleChecks {
        &(self.modules[module.index()].as_ref())
            .expect("the compile checked each module of its order")
            .checks
    }
}

/// What a compile found of one module.
struct ModuleResults {
    checks: ModuleChecks,
    /// The bodies it built and the functions they name, kept only when `reusable`.
    bodies: FxHashMap<DeclarationCopy, session::Built>,
}

/// What a consumer needs after a function passes through flow.
pub enum Output<'a> {
    Mir(&'a mut dyn FnMut(CheckedFunction)),
    WithThir(&'a mut dyn FnMut(CheckedFunction)),
}

/// A function body or one of its copies, ready for `run` to hand on.
pub struct CheckedFunction<'c> {
    pub function: DeclarationCopy,
    /// The module whose output it goes in: its own, or, for a copy, the one
    /// that built it and each other that calls it.
    pub module: ModuleId,
    /// The checked tree when requested, only on the first hand-off.
    pub thir: Option<&'c thir::Body>,
    /// Its path-checked MIR, `None` when checking it found an error.
    pub mir: Option<Arc<mir::Body>>,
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
pub fn reported(program: &model::program::Program, results: &Results) -> Report {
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
    ) -> impl Iterator<Item = (&'a str, u32, u32)> {
        diagnostic.labels.iter().map(|label| {
            let (file, span) = map.locate(&label.at);
            (file.path.as_str(), span.start, span.end)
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
    let mut tables = Tables::new(&trial, Types::new(target), false);
    let mut session = Session::new(&trial, false, None);
    for &id in &program.order {
        let mut checker = Checker::new(&trial, &mut tables, &mut session);
        checker.begin_module(id);
        checker.declare_types(id);
    }
    functions.retain(|&id| session.edit_passes(&mut tables, id));
    functions
}

/// Checks every declaration of `program`, lowers each function to MIR, with
/// debug types for a debugger when `debug_info`, and gives what it found. A
/// module of `previous` (a compile of the same program for the same
/// `target`, or `Results::default()`) whose text is unchanged
/// and whose reads find what they found keeps its diagnostics, and its
/// bodies are not checked again. Each function with a body goes to
/// `output` in declaration order, module by module, after its checks finish.
/// Only a consumer requesting THIR keeps the tree until delivery. MIR stays
/// available until the end of the compile for runs at compile time.
/// Integers as wide as a
/// pointer (`isize`, `usize`) have
/// `target`'s `pointer_bits` bits. A program with a missing module or an
/// import cycle (`Program::checkable`) is not checked: its errors would
/// follow from those, so it finds nothing.
pub fn run<'p>(
    program: &'p model::program::Program,
    target: &'static Machine,
    previous: Results,
    debug_info: bool,
    output: Option<Output<'p>>,
) -> Results {
    let reusable = previous.reuse != ReuseMode::Disabled;
    if !program.checkable {
        return Results {
            editor: previous.editor,
            reuse: previous.reuse,
            ..Results::default()
        };
    }
    let modules = program.modules.as_slice();
    let mut reached = vec![false; modules.len()];
    for id in &program.order {
        reached[id.index()] = true;
    }
    let reuse = previous.reuse_for(modules, target, &reached);
    if reuse == ReuseMode::WholeProgram {
        return Results {
            entry_error: None,
            reuse,
            ..previous
        };
    }
    let (types, mut kept) = match previous.types {
        Some(mut types) if reuse == ReuseMode::Declarations => {
            types.begin_reuse();
            (types, previous.modules)
        }
        _ => (Types::new(target), Vec::new()),
    };
    let mut tables = Tables::new(modules, types, reusable);
    if previous.editor {
        tables.record_at(None);
    }
    let mut session = Session::new(modules, debug_info, output);
    // One THIR body for every function, so its memory is reused.
    let mut thir = thir::Body::default();
    for &id in &program.order {
        let cached = kept.get_mut(id.index()).and_then(Option::take);
        Checker::new(modules, &mut tables, &mut session).begin_module(id);
        compile_module(
            &mut tables,
            &mut session,
            id,
            cached,
            &previous.loans,
            &mut thir,
        );
        Checker::new(modules, &mut tables, &mut session).finish_module(id);
    }
    let (checks, types) = tables.into_checks_and_types();
    // A compile no other follows keeps no bodies.
    let bodies = session
        .bodies
        .into_iter()
        .map(|bodies| if reusable { bodies } else { Default::default() });
    let found = (checks.into_iter().zip(bodies)).zip(reached);
    Results {
        modules: found
            .map(|((checks, bodies), reached)| reached.then_some(ModuleResults { checks, bodies }))
            .collect(),
        loans: if reusable {
            session.loans
        } else {
            loans::Analysis::default()
        },
        types: Some(types),
        entry_error: None,
        editor: previous.editor,
        reuse: if reusable {
            ReuseMode::Declarations
        } else {
            ReuseMode::Disabled
        },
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
    let checked = results
        .modules
        .iter()
        .flatten()
        .flat_map(|module| module.checks.emitted_diagnostics());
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
    session: &mut Session<'p>,
    module: ModuleId,
    mut cached: Option<ModuleResults>,
    previous: &loans::Analysis,
    thir: &mut thir::Body,
) {
    let modules = session.modules();
    // New dependencies can change which declaration first reaches a cycle.
    // Restore proven groups early, but start new checks only in source order.
    let mut waiting = cached
        .as_mut()
        .map(|old| old.restore_unaffected(tables, session, previous))
        .unwrap_or_default();
    Checker::new(modules, tables, session).declare_types(module);
    let mut dependency_order = Vec::new();
    'declarations: for (index, entry) in modules[module.index()].declarations.in_order() {
        let definition = DefId { module, index };
        if let Some(cached) = &mut cached
            && let Some(groups) = waiting.remove(&definition)
        {
            // Earlier checks can give a caller the same signature and loans.
            build_pending_copies(tables, session, thir);
            for reader in groups {
                if let GroupDecision::Wait(function) =
                    cached.try_reuse(&reader.group, tables, session, previous)
                {
                    let position = session.defer(function);
                    dependency_order.push((reader.order, position));
                    continue 'declarations;
                }
            }
        }
        compile_declaration(tables, session, definition, entry, thir);
    }
    build_pending_copies(tables, session, thir);
    if let Some(cached) = &mut cached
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
fn build_pending_copies(tables: &mut Tables, session: &mut Session<'_>, thir: &mut thir::Body) {
    while let Some(copy) = tables.next_copy() {
        session.hand_on(tables, copy, thir);
    }
}

/// Checks the declaration `definition` by its kind, and hands a function
/// with a body on (`Session::hand_on`), unless what it would check is
/// settled already.
fn compile_declaration<'p>(
    tables: &mut Tables,
    session: &mut Session<'p>,
    definition: DefId,
    entry: &Entry,
    thir: &mut thir::Body,
) {
    let modules = session.modules();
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
    // Report errors common to every copy even when the function is never called.
    if tables.is_settled(Checking::Body(function)) {
        Checker::new(modules, tables, session).check_declaration(definition);
    } else {
        session.check_tree(tables, function, entry.name.span, thir);
    }
}

#[cfg(test)]
mod tests;
