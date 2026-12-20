//! What the check of each of a module's declarations found, by its slot,
//! and asking for it: each module-scope declaration is checked once, the
//! first time anything asks, as its own module's work. Its results are in
//! the compile's one type table, so any module reads them as they are.

use ids::ConstArguments;
use ids::DeclarationCopy;
use ids::DefId;
use ids::ModuleId;
use model::editor_facts::FactKind;
use model::entries;
use model::semantic_types;
use model::semantic_types::Constant;
use model::semantic_types::TypeId;
use model::thir::Symbol;
use source::Span;

use crate::Checker;
use crate::Checking;
use crate::ModuleChecks;
use crate::functions::Signature;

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
    fn declared_type(&self) -> Option<TypeId> {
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

    /// The type declared by a type, alias, function or method.
    pub fn declared_type(&mut self, definition: DefId, used_at: Span) -> TypeId {
        self.check_once(definition, used_at)
            .and_then(Declaration::declared_type)
            .unwrap_or(TypeId::INVALID)
    }

    /// The value of a module constant, absent after a reported error.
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
        self.tables.read_copy(own);
        let (module, index) = (definition.module.index(), definition.index as usize);
        if self.tables.module_checks[module].declarations[index].is_none() {
            if let Some(start) = self
                .tables
                .stack
                .iter()
                .position(|frame| frame.source.definition == definition)
            {
                self.report_cycle(start, used_at);
                return None;
            }
            // Declarations such as a long chain of constants can nest deeply.
            let checked = source::grow_stack(|| {
                self.in_result(Checking::Declaration(own), used_at, Self::check_slot)
            });
            self.tables.module_checks[module].declarations[index] = Some(checked);
        }
        let result = self.tables.module_checks[module].declarations[index].as_ref();
        let ty = match result? {
            Declaration::Constant(value) => value.as_ref().map(|constant| constant.ty),
            other => other.declared_type(),
        };
        self.read_types(ty);
        self.tables.module_checks[module].declarations[index].as_ref()
    }

    fn check_slot(&mut self) -> Declaration {
        let DeclarationCopy {
            definition,
            arguments,
        } = self.current_copy();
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
                Declaration::Function(self.check_function(definition, true))
            }
            _ => Declaration::Type(self.check_type_declaration(definition)),
        }
    }

    /// Records that the result being built read the declaration of each
    /// declared type that `ty` reaches: in its parts, its fields and its
    /// signatures, through pointers too. A change to any of them checks the
    /// result again.
    pub(crate) fn read_types(&mut self, ty: Option<TypeId>) {
        let Some(by) = self.tables.building() else {
            return;
        };
        if !self.tables.records_reads {
            return;
        }
        let mut pending: Vec<TypeId> = ty.into_iter().collect();
        while let Some(ty) = pending.pop() {
            let module = self.tables.result_module(by).index();
            let work = &mut self.tables.work[module];
            if !work.read_types.insert((by, ty)) {
                continue;
            }
            let written = self.tables.types.written(ty);
            let arguments = written.arguments();
            let definition = match written {
                &semantic_types::Type::Alias { definition, .. } => Some(definition),
                written => written.definition(),
            };
            if let Some(definition) = definition {
                self.read_declaration(DeclarationCopy {
                    definition,
                    arguments,
                });
            }
            pending.extend(self.tables.types.reached(ty));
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
    }
}

impl crate::Tables {
    /// What checking each module found, by module id, and the compile's
    /// type table their results are in, which a compile that reuses them
    /// starts from (`Checker::group_holds`).
    pub fn into_checks_and_types(self) -> (Vec<crate::ModuleChecks>, semantic_types::Types) {
        (self.module_checks, self.types)
    }
}
