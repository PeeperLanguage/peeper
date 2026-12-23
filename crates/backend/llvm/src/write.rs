//! Writing a program's modules on worker threads while the compile that
//! gives their functions goes on: a module's functions are kept until the
//! next module's start, then one worker writes them while the compile checks
//! the next module.

use std::num::NonZero;
use std::path::Path;
use std::sync::Arc;
use std::sync::Mutex;
use std::sync::mpsc;

use ids::DeclarationCopy;
use ids::ModuleId;
use machine::Machine;
use mir::DebugTypes;
use rustc_hash::FxHashMap;
use source::SourceMap;
use source::Span;

use crate::BuildMode;
use crate::Module;
use crate::body::Defined;

/// One module's functions, with the symbol of each function they define or
/// name and, in a debug build, the debug types they name.
struct Batch {
    module: ModuleId,
    functions: Vec<Defined>,
    /// Made on the compile's thread, not by a worker: a copy's symbol names
    /// its `const` arguments, which only its module's types tell.
    symbols: FxHashMap<DeclarationCopy, String>,
    /// The worker may still need these types after the compile ends.
    debug_types: DebugTypes,
}

/// Where a compile puts each function it checked, to be written in its
/// module's LLVM text.
pub struct FunctionQueue {
    pending: Option<Batch>,
    sent: Vec<bool>, // by module: whether its functions went to a worker
    batches: mpsc::Sender<Batch>,
}

impl FunctionQueue {
    /// Adds the function `copy`, whose MIR is `body`, to the LLVM module of
    /// `module`, the module whose compile built it: its own, or one that
    /// calls a copy of another module's function. `symbol_of` names a
    /// copy for the linker; `debug_name` gives, for a debugger, the name
    /// this one is shown by and where its name is declared; `debug_types`,
    /// in a debug build alone, are those of `module`'s type table so far. A
    /// program's functions come module by module, so a function of another
    /// module sends the one before to a worker.
    pub fn add(
        &mut self,
        module: ModuleId,
        copy: DeclarationCopy,
        body: Arc<mir::Body>,
        symbol_of: impl Fn(DeclarationCopy) -> String,
        debug_name: impl FnOnce() -> (String, Span),
        debug_types: Option<&DebugTypes>,
    ) {
        let batch = match &mut self.pending {
            Some(batch) if batch.module == module => batch,
            _ => {
                self.send();
                assert!(
                    !self.sent[module.index()],
                    "a module's functions come together"
                );
                self.pending.insert(Batch {
                    module,
                    functions: Vec::new(),
                    symbols: FxHashMap::default(),
                    debug_types: DebugTypes::default(),
                })
            }
        };
        let mut name = |copy: DeclarationCopy| {
            batch.symbols.entry(copy).or_insert_with(|| symbol_of(copy));
        };
        name(copy);
        body.named_functions().for_each(name);
        let (shown_name, declared_at) = match debug_types {
            Some(debug_types) => {
                batch.debug_types.copy_new(debug_types);
                debug_name()
            }
            None => (String::new(), Span::default()),
        };
        batch.functions.push(Defined {
            copy,
            shown_name,
            declared_at,
            body,
        });
    }

    /// Sends the functions kept so far, with what they name, to a worker.
    fn send(&mut self) {
        if let Some(batch) = self.pending.take() {
            self.sent[batch.module.index()] = true;
            _ = self.batches.send(batch);
        }
    }
}

/// The LLVM text of each module of the project in `root`, whose source
/// files `map` holds by module id, built in `mode` for `target`,
/// in that order, and what `compile` gave.
/// `compile` runs on this thread and puts each function it checks in the
/// queue; up to one worker per core writes the modules meanwhile.
pub fn write_modules<'p, T>(
    root: &'p Path,
    map: &SourceMap,
    target: &'static Machine,
    mode: BuildMode,
    compile: impl FnOnce(&mut FunctionQueue) -> T,
) -> (Vec<Module<'p>>, T) {
    let (sender, receiver) = mpsc::channel::<Batch>();
    let receiver = Mutex::new(receiver);
    let files = map.files();
    let count = files.len();
    let workers = std::thread::available_parallelism().map_or(1, NonZero::get);
    let (written, compiled) = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..workers.min(count))
            .map(|_| {
                scope.spawn(|| {
                    let mut written = Vec::new();
                    loop {
                        // The lock is held only to take a batch, not to write it.
                        let next = receiver.lock().expect("no worker panics").recv();
                        let Ok(batch) = next else {
                            return written; // the channel is closed and empty
                        };
                        let file = files[batch.module.index()].clone();
                        let mut module = Module::new(root, file, batch.module, target, mode);
                        for defined in &batch.functions {
                            module.add_body(defined, map, &batch.symbols, &batch.debug_types);
                        }
                        written.push(module);
                    }
                })
            })
            .collect(); // every worker starts before any is waited for
        let mut queue = FunctionQueue {
            pending: None,
            sent: vec![false; count],
            batches: sender,
        };
        let compiled = compile(&mut queue);
        queue.send();
        drop(queue); // closes the channel, so each worker stops when it is empty
        let written: Vec<Module> = handles
            .into_iter()
            .flat_map(|handle| handle.join().expect("a writing worker does not panic"))
            .collect();
        (written, compiled)
    });
    // A module with no function to write is empty.
    let mut modules: Vec<Module> = (files.iter().enumerate())
        .map(|(index, file)| {
            Module::new(
                root,
                file.clone(),
                ModuleId::from_index(index),
                target,
                mode,
            )
        })
        .collect();
    for module in written {
        let index = module.module.index();
        modules[index] = module;
    }
    (modules, compiled)
}
