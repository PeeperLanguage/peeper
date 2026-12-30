//! Building a program: what `peeper build` and `peeper run` do between
//! loading and linking. It is here, not in the command, so the compile
//! benchmark times the work a build does.

use compile::{CheckedFunction, Output};
use ids::DeclarationCopy;
use llvm::BuildMode;
use machine::Machine;
use model::program::Program;

/// Checks and lowers `program` for `target` and writes each module's LLVM
/// text, in the program's order, built in `mode`. With `require_main`, the
/// entry file must declare a `main` (`compile::run_hosted`) and gets a C
/// `main` that starts it. Only a requested THIR dump needs the checked tree.
pub fn write_program<'p>(
    program: &'p Program,
    target: &'static Machine,
    mode: BuildMode,
    require_main: bool,
    dump: Option<Output>,
) -> (Vec<llvm::Module<'p>>, compile::Results) {
    // Only a debug build's machine code holds what a debugger reads.
    let debug_info = mode == llvm::BuildMode::Debug;
    let (mut modules, (results, entry)) = llvm::write::write_modules(
        &program.root,
        &program.source_map(),
        target,
        mode,
        |queue| {
            let (include_thir, mut dump) = match dump {
                Some(Output::WithThir(write)) => (true, Some(write)),
                Some(Output::Mir(write)) => (false, Some(write)),
                None => (false, None),
            };
            let mut write = |checked: CheckedFunction| {
                if let Some(dump) = &mut dump {
                    dump(checked.clone());
                }
                let Some(body) = checked.mir else {
                    return; // it has errors
                };
                let modules = &program.modules;
                let debug_name = |copy: DeclarationCopy| {
                    let (name, _) = model::program::declared_name(modules, copy.definition);
                    (
                        model::program::copy_name(modules, checked.types, copy),
                        name.span,
                    )
                };
                queue.add(
                    checked.module,
                    checked.function,
                    body,
                    checked.imported_mir,
                    |copy| model::program::copy_symbol(modules, checked.types, copy),
                    checked.debug_types.map(|types| (types, debug_name)),
                );
            };
            let output = Some(if include_thir {
                Output::WithThir(&mut write)
            } else {
                Output::Mir(&mut write)
            });
            if require_main {
                compile::run_hosted(program, target, debug_info, output)
            } else {
                (
                    compile::run(
                        program,
                        target,
                        compile::Results::default(),
                        debug_info,
                        output,
                    ),
                    None,
                )
            }
        },
    );
    if let Some((main, exit_code)) = entry {
        let symbol = model::program::symbol(&program.modules, main);
        modules[main.module.index()].add_entry_point(&symbol, exit_code);
    }
    (modules, results)
}
