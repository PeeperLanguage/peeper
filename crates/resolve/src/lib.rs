//! Resolve names from the tables built by `project::names::module_names`.
//! `utils::Run` looks only in `utils`. An unqualified `Run` can fall back
//! to the prelude. Each scope queried reports its own answer to the caller.

use ids::DefId;
use ids::ModuleId;
use model::entries::EntryKind;
use model::program;
use model::program::Import;
use model::program::ImportId;
use model::program::Module;
use model::semantic_types::{Fields, Type, TypeId, Types};
use model::thir::Symbol;
use rustc_hash::FxHashMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Scope {
    Module(ModuleId),
    /// `Point::name`, including functions without a receiver and enum cases.
    Type(DefId),
    /// `point.name()` searches the same declarations but suggests only methods.
    Receiver(DefId),
}

pub const LENGTH: &str = "len";

/// Declaration, original slot and spelling of a field or interface method.
/// Hiding an earlier name must never renumber the remaining ones.
pub type MemberName<'p> = (DefId, u32, &'p str);

pub fn fields(modules: &[Module], ty: &Type) -> Fields {
    ty.fields(|id| matches!(program::entry(modules, id).kind, EntryKind::Struct { .. }))
}

/// Aliases share functions with the original type. A distinct type has its own.
pub fn functions_of(modules: &[Module], types: &Types, ty: TypeId) -> Option<DefId> {
    types
        .identity(ty)
        .definition()
        .filter(|&owner| program::entry(modules, owner).is_type())
}

/// A local miss matters even when the prelude supplies the name.
pub enum Lookup<'a> {
    Name(Scope, &'a str, Option<Symbol>),
    Names(Scope),
}

pub struct Resolver<'p, R> {
    pub modules: &'p [Module],
    pub record: R,
}

/// Plain checking, cache validation and index restoration need no record of reads.
pub fn untracked(modules: &[Module]) -> Resolver<'_, impl FnMut(Lookup<'_>)> {
    Resolver {
        modules,
        record: |_: Lookup<'_>| {},
    }
}

impl<'p, R: FnMut(Lookup<'_>)> Resolver<'p, R> {
    /// Look only in this scope. Imports and enum cases precede declarations.
    pub fn lookup(&mut self, scope: Scope, name: &str) -> Option<Symbol> {
        let found = scope
            .imports_and_cases(self.modules)
            .find(|&(candidate, _)| candidate == name)
            .map(|(_, symbol)| symbol)
            .or_else(|| {
                let &index = scope.declarations(self.modules)?.get(name)?;
                Some(Symbol::declared(
                    self.modules,
                    DefId {
                        module: scope.module(),
                        index,
                    },
                ))
            });
        (self.record)(Lookup::Name(scope, name, found));
        found
    }

    /// Even a private function or one without `self` hides the interface method.
    /// Record the miss too, so adding a function later invalidates the call.
    pub fn inherits_method(&mut self, owner: DefId, name: &str) -> bool {
        self.lookup(Scope::Receiver(owner), name).is_none()
    }

    /// Completion and typo suggestions need both lists. For `type D &I`,
    /// `D` owns the functions and `I` supplies the numbered methods.
    pub fn methods(
        &mut self,
        owner: DefId,
        viewed: Option<DefId>,
        from: ModuleId,
    ) -> (
        Option<impl Iterator<Item = MemberName<'p>> + 'p + use<'p, R>>,
        impl Iterator<Item = (&'p str, Symbol)> + 'p + use<'p, R>,
    ) {
        let functions = self.visible_members(Scope::Receiver(owner), from);
        // The list read covers all shadows, including private and static functions.
        let mut shadows = untracked(self.modules);
        let inherited = viewed.and_then(|interface| {
            let names = program::method_names(self.modules, interface)?;
            Some((0..).zip(names).filter_map(move |(slot, name)| {
                shadows
                    .inherits_method(owner, name)
                    .then_some((interface, slot, name))
            }))
        });
        (inherited, functions)
    }

    /// An unqualified name can fall back to the prelude.
    pub fn resolve(&mut self, module: ModuleId, name: &str) -> Option<Symbol> {
        if let Some(symbol) = self.lookup(Scope::Module(module), name) {
            return Some(symbol);
        }
        let prelude = self.modules[module.index()].prelude()?;
        self.lookup(Scope::Module(prelude), name)
            .filter(|&symbol| prelude_shares(self.modules, name, symbol))
    }

    /// Keep duplicate names so a change to any candidate is observable.
    /// Recording ends here so the caller can inspect types while iterating.
    pub fn names(
        &mut self,
        scope: Scope,
    ) -> impl Iterator<Item = (&'p str, Symbol)> + 'p + use<'p, R> {
        (self.record)(Lookup::Names(scope));
        let modules = self.modules;
        let module = scope.module();
        let declared =
            scope
                .declarations(modules)
                .into_iter()
                .flatten()
                .map(move |(name, &index)| {
                    (&**name, Symbol::declared(modules, DefId { module, index }))
                });
        scope.imports_and_cases(modules).chain(declared)
    }

    pub fn visible_members(
        &mut self,
        scope: Scope,
        from: ModuleId,
    ) -> impl Iterator<Item = (&'p str, Symbol)> + 'p + use<'p, R> {
        let modules = self.modules;
        self.names(scope).filter(move |&(name, symbol)| {
            scope.visible(name, from)
                && match scope {
                    Scope::Module(_) | Scope::Type(_) => true,
                    Scope::Receiver(_) => symbol.is_method(modules),
                }
        })
    }

    /// Names available without a qualifier, including exported prelude names.
    pub fn visible_symbols(
        &mut self,
        module: ModuleId,
    ) -> impl Iterator<Item = (&'p str, Symbol)> + use<'p, R> {
        let modules = self.modules;
        let prelude = modules[module.index()]
            .prelude()
            .map(|id| self.names(Scope::Module(id)));
        let exported = prelude
            .into_iter()
            .flatten()
            .filter(move |&(name, symbol)| prelude_shares(modules, name, symbol));
        self.names(Scope::Module(module)).chain(exported)
    }

    /// Adding an alias can change the preferred spelling even if the old one still works.
    pub fn imports(&mut self, module: ModuleId) -> &'p [Import] {
        (self.record)(Lookup::Names(Scope::Module(module)));
        &self.modules[module.index()].imports
    }
}

impl Scope {
    fn module(self) -> ModuleId {
        match self {
            Self::Module(module) => module,
            Self::Type(owner) | Self::Receiver(owner) => owner.module,
        }
    }

    pub fn visible(self, name: &str, from: ModuleId) -> bool {
        self.module() == from || program::is_exported(name)
    }

    fn declarations(self, modules: &[Module]) -> Option<&FxHashMap<Box<str>, u32>> {
        let names = &modules[self.module().index()].names;
        match self {
            Self::Module(_) => Some(&names.declarations),
            Self::Type(owner) | Self::Receiver(owner) => names.functions.get(&owner.index),
        }
    }

    /// A module adds imports to its declarations, a type adds enum cases to its functions.
    fn imports_and_cases(self, modules: &[Module]) -> impl Iterator<Item = (&str, Symbol)> {
        let (written, owner) = match self {
            Self::Module(module) => (&modules[module.index()].imports[..], None),
            Self::Type(owner) | Self::Receiver(owner) => (&[][..], Some(owner)),
        };
        let imports = written
            .iter()
            .enumerate()
            .filter_map(move |(index, import)| {
                let resolved = ImportId {
                    importer: self.module(),
                    index: index as u32,
                };
                Some((import.name()?, Symbol::Module(resolved)))
            });
        let cases = owner.into_iter().flat_map(move |owner| {
            let declared_in = &modules[owner.module.index()];
            // An earlier compile's reads, checked again after an edit, may name
            // a type this load no longer declares.
            let entry = declared_in.declarations.get(owner.index);
            let cases = entry.and_then(|entry| entry.cases()).unwrap_or_default();
            let file = &declared_in.ast.file;
            (cases.iter().enumerate()).map(move |(index, case)| {
                let place = index as u32;
                (case.text(file), Symbol::Case { owner, place })
            })
        });
        imports.chain(cases)
    }
}

/// Whether every module sees the prelude's `name`, which stands for
/// `symbol`: it is exported, or a `#[builtin]` function, which is part of
/// the language.
fn prelude_shares(modules: &[Module], name: &str, symbol: Symbol) -> bool {
    let builtin = |definition| program::entry(modules, definition).is_builtin();
    program::is_exported(name)
        || matches!(symbol, Symbol::Function(definition) if builtin(definition))
}
