//! Semantic analysis: what each name means, the type of each expression and
//! the value of each constant, built into THIR in one walk per body
//! (docs/ir-design.md). It starts with each module's scope.

mod core;
#[cfg(feature = "incremental")]
pub mod dependencies;
pub mod fold;
#[cfg(feature = "incremental")]
pub mod incremental;
pub mod observe;

use std::sync::Arc;

use arena::Id;
use eval::interpreter;
use ids::{ConstArguments, DeclarationCopy, DefId, ModuleId};
use model::semantic_types::{FunctionSignature, TypeId, Types};
use model::thir;
use rustc_hash::FxHashMap;
use source::{SourceFile, Span};

use crate::core::generics::copies;
use crate::core::generics::uses::GenericUse;
use crate::core::reporting::Diagnostics;
use crate::core::results::Declaration;
use crate::core::stack::Frame;

/// The tables a compile's checks fill: what each declaration's check
/// found, by module, the one type table of every module, which a compile
/// that reuses this one's results starts from (`into_results`),
/// and the active checks. The driver owns these tables. A `Checker`
/// borrows them for each request.
pub struct Tables {
    pub module_checks: Vec<ModuleChecks>,
    pub types: Types,
    /// Check forward type arguments once their declarations have a kind.
    forward_arguments: FxHashMap<ModuleId, Vec<(Frame, TypeId, Span)>>,
    /// The module being compiled: the copies made while no result is
    /// built, at its end, are its.
    compiling: ModuleId,
    /// Readers of unfinished values in this compile, even without incremental reuse.
    pending_readers: FxHashMap<Checking, Vec<Checking>>,
    /// Each copy of a declaration with type or `const` parameters that
    /// this compile made or reused: one for the program, made by the first
    /// module that uses it (docs/reuse-per-declaration.md, 3.3).
    copies: FxHashMap<DeclarationCopy, copies::Copied>,
    /// Body requests and nesting limits shared by all modules in this compile.
    expansions: copies::GenericExpansions,
    /// Exact types without a checked `where` or a scheduled body.
    deferred_signatures: FxHashMap<DeclarationCopy, FunctionSignature>,
    /// Open arguments need checked parts only for this compile. Each user
    /// inherits their reads instead of keeping a result for every nesting.
    open_part_types: FxHashMap<DeclarationCopy, Box<[Option<TypeId>]>>,
    /// Outermost first. A declaration asked for again while on it depends
    /// on itself.
    stack: Vec<Frame>,
}

/// Checks a program's declarations, each module-scope one once, the first
/// time anything asks for it, into the session's `tables`. `modules` and
/// the tables' module checks are indexed by `ModuleId`. It keeps nothing
/// between requests. The session evaluates constant expressions on request.
pub struct Checker<'s, 'p> {
    pub modules: &'p [model::program::Module],
    tables: &'s mut Tables,
    services: &'s mut dyn Services,
}

/// What the place before a dot can supply. Flow still checks live loans and moves.
#[derive(Clone, Copy, Debug)]
pub struct Receiver {
    pub ty: TypeId,
    pub field_owner: TypeId,
    pub method_owner: TypeId,
    writable: bool,
    indirect: bool,
}

/// A signature checked for `Box<i32>::Get` cannot be reused for `Box<bool>::Get`.
pub struct Callable {
    definition: DefId,
    owner: Option<TypeId>,
    signature: Option<FunctionSignature>,
    receiver_bound: bool,
}

/// Nested checks use the same session. Borrow each optional consumer
/// only while delivering an answer, never across a call to the evaluator.
pub trait Services {
    fn observer(&mut self) -> Option<&mut (dyn observe::Sink + '_)> {
        None
    }

    #[cfg(feature = "incremental")]
    fn dependencies(&mut self) -> Option<&mut (dyn dependencies::Sink + '_)> {
        None
    }

    /// The value of `expression` of `body`, checked for `definition`, run
    /// at compile time with the given `captures` and `temporaries`
    /// (`thir::Body::expression_variables`), through `tables`. `Ok(None)`
    /// when what stopped it is reported already.
    fn evaluate(
        &mut self,
        tables: &mut Tables,
        definition: DefId,
        body: &thir::Body,
        expression: Id<thir::Expr>,
        captures: &[Id<thir::Variable>],
        temporaries: &[Id<thir::Variable>],
    ) -> Result<Option<interpreter::Evaluation>, interpreter::Failure>;

    /// The outermost declaration can now supply values to waiting checks.
    fn finish_constants(&mut self, _: &mut Tables) {}
}

/// What a check builds: the type, signature or value of a declaration or
/// a copy of one, or the body of a function or a copy of one; a
/// declaration's own is the copy given nothing. What it reads and finds is
/// filed under it, so that a later compile can take it alone
/// (docs/reuse-per-declaration.md, 3.2, 3.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Checking {
    Declaration(DeclarationCopy),
    Body(DeclarationCopy),
}

impl Checking {
    /// The declaration or copy whose result it is.
    pub fn copy(self) -> DeclarationCopy {
        match self {
            Checking::Declaration(copy) | Checking::Body(copy) => copy,
        }
    }

    /// The declaration whose result, or whose copy's, it is.
    pub fn definition(self) -> DefId {
        self.copy().definition
    }
}

/// Semantic results for one module. The optional index and reuse
/// snapshot follow the same module ids outside these checks.
pub struct ModuleChecks {
    /// The source these declarations and diagnostics describe.
    pub file: Arc<SourceFile>,
    /// A stable slot for each module declaration. Bodies are checked separately.
    declarations: Vec<Option<Declaration>>,
    diagnostics: Diagnostics,
    /// Calls and type applications required by each check, even when it succeeds.
    generic_uses: FxHashMap<Checking, Vec<GenericUse>>,
    /// Each copy whose results the module keeps, with the type its check
    /// found, once that check ends: the module that made it first
    /// (`Copied::kept_in`).
    copies: FxHashMap<DeclarationCopy, TypeId>,
}

impl Tables {
    /// Start a check with a fresh type table or the table from the previous build.
    pub fn new(modules: &[model::program::Module], types: Types) -> Tables {
        let module_checks = modules
            .iter()
            .map(|module| ModuleChecks {
                file: module.ast.file.clone(),
                declarations: vec![None; module.declarations.slots()],
                diagnostics: Diagnostics::default(),
                generic_uses: FxHashMap::default(),
                copies: FxHashMap::default(),
            })
            .collect();
        Tables {
            module_checks,
            types,
            forward_arguments: FxHashMap::default(),
            compiling: ModuleId::from_index(0),
            pending_readers: FxHashMap::default(),
            copies: FxHashMap::default(),
            expansions: copies::GenericExpansions::default(),
            deferred_signatures: FxHashMap::default(),
            open_part_types: FxHashMap::default(),
            stack: Vec::new(),
        }
    }

    /// A plain declaration uses its source module. A saved copy may
    /// have no owner yet if this compile hasn't requested it.
    pub fn instance_module(&self, copy: DeclarationCopy) -> Option<ModuleId> {
        if copy.arguments == ConstArguments::NONE {
            return Some(copy.definition.module);
        }
        self.copies.get(&copy).map(|copied| copied.kept_in)
    }

    /// Declarations and open projections belong to their source module.
    /// A concrete copy stays with the module that made it.
    pub fn result_module(&self, result: Checking) -> ModuleId {
        let copy = result.copy();
        if let Some(module) = self.instance_module(copy) {
            return module;
        }
        assert!(
            self.types.arguments_open(copy.arguments),
            "a concrete copy has a checking module"
        );
        copy.definition.module
    }

    /// The type found for `copy`, or `None` until its check finishes.
    /// A failed function signature can still hold usable parameter and
    /// result types.
    pub(crate) fn checked_copy_type(&self, copy: DeclarationCopy) -> Option<TypeId> {
        let copied = self.copies.get(&copy)?;
        (self.module_checks[copied.kept_in.index()].copies.get(&copy)).copied()
    }
}

impl<'s, 'p> Checker<'s, 'p> {
    fn resolver(&mut self) -> resolve::Resolver<'p, impl FnMut(resolve::Lookup<'_>) + '_> {
        #[cfg(feature = "incremental")]
        {
            resolve::Resolver {
                modules: self.modules,
                record: |lookup: resolve::Lookup<'_>| {
                    if let Some(reads) = self.services.dependencies() {
                        reads.lookup(self.tables, lookup);
                    }
                },
            }
        }
        #[cfg(not(feature = "incremental"))]
        resolve::untracked(self.modules)
    }

    /// Checks declarations and bodies with the session's constant evaluator.
    pub fn new(
        modules: &'p [model::program::Module],
        tables: &'s mut Tables,
        services: &'s mut dyn Services,
    ) -> Checker<'s, 'p> {
        Checker {
            modules,
            tables,
            services,
        }
    }
}
