//! Names at an editor cursor, using the same scope rules as checking.

use std::borrow::Cow;

use crate::observe::FactKind;
use ids::{DefId, ModuleId};
use model::entries;
use model::semantic_types;
use model::semantic_types::TypeId;
use model::thir::Symbol;
use resolve::Scope;

use crate::Checker;

impl<'p> Checker<'_, 'p> {
    /// The names `resolve_global` finds in `definition`, with what each
    /// stands for, nearest first: its type
    /// parameters, of no type in its own check, then the built-in types,
    /// then what its module sees (`visible_symbols`).
    pub fn global_names(&mut self, definition: DefId) -> Vec<(&'p str, Symbol)> {
        let modules = self.modules;
        let file = &modules[definition.module.index()].ast.file;
        let entry = model::program::entry(modules, definition);
        let parameters = (entry.copy_parameters.iter().flatten()).map(|&declared| {
            let ty = TypeId::INVALID;
            (file.slice(declared), Symbol::TypeArgument { ty, declared })
        });
        let mut names: Vec<(&'p str, Symbol)> = parameters.collect();
        for name in model::semantic_types::builtin::builtin_names() {
            let ty = self
                .tables
                .types
                .builtin(name)
                .expect("a built-in name names a type");
            names.push((name, Symbol::Builtin(ty)));
        }
        names.extend(self.resolver().visible_symbols(definition.module));
        names
    }

    /// The names that may follow a path head, and its resolved owner type,
    /// as `resolve_path` finds them. Only exported names cross modules.
    pub fn path_names(
        &mut self,
        (span, head): (source::Span, FactKind),
        module: ModuleId,
    ) -> (Vec<(&'p str, Symbol)>, Option<TypeId>) {
        let (symbol, given) = match head {
            FactKind::Name(symbol) => (Some(symbol), None),
            FactKind::PathType(ty) => (None, Some(ty)),
            _ => return (Vec::new(), None),
        };
        let Some((scope, ty)) = self.names_after(symbol, given, span) else {
            return (Vec::new(), None);
        };
        let names = self.resolver().visible_members(scope, module).collect();
        (names, ty)
    }

    /// The names that may follow `.` on a value of the type `ty`, of the
    /// table in use, written in `module`, with what each stands for: what
    /// `check_field` reads, `len` of an array, a slice or `&str`, which no
    /// declaration declares, a tuple's parts `0`, `1`, ..., which no source
    /// text holds, a struct's fields; then what a call with a dot
    /// finds (`method`), the functions taking `self` of the type the value
    /// is or points to, another module's only when exported, and an
    /// interface's methods. None for any other type, an open one included.
    pub fn member_names(
        &mut self,
        ty: TypeId,
        module: ModuleId,
    ) -> Vec<(Cow<'p, str>, Option<FactKind>)> {
        let types = &self.tables.types;
        let modules = self.modules;
        let viewed = types[ty].pointee().unwrap_or(ty);
        let mut names = Vec::new();
        if types[viewed].has_len() {
            names.push((Cow::Borrowed("len"), None));
        } else if let semantic_types::Type::Tuple { parts } = &types[viewed] {
            names.extend((0..parts.len()).map(|place| {
                let part = FactKind::Part {
                    tuple: viewed,
                    place: place as u32,
                };
                (Cow::Owned(place.to_string()), Some(part))
            }));
        } else if let Some(owner) = types[viewed].definition() {
            let member = |(place, name)| {
                let fact = FactKind::Member { owner, place };
                (Cow::Borrowed(name), Some(fact))
            };
            match model::program::entry(modules, owner).kind {
                entries::EntryKind::Struct { .. } => {
                    names.extend(
                        (0..)
                            .zip(model::program::field_names(modules, owner))
                            .map(member),
                    );
                }
                entries::EntryKind::Interface { .. } => {
                    let methods = model::program::method_names(modules, owner)
                        .into_iter()
                        .flatten();
                    names.extend((0..).zip(methods).map(member));
                }
                _ => {}
            }
        }
        let receiver = types.identity(ty).pointee().unwrap_or(ty);
        if let Some(declared_in) = self.functions_of(receiver) {
            let functions = self
                .resolver()
                .visible_members(Scope::Type(declared_in), module);
            names.extend(
                functions
                    .filter(|&(_, symbol)| {
                        let Symbol::Function(function) = symbol else {
                            return false;
                        };
                        model::program::entry(modules, function)
                            .function()
                            .takes_self
                    })
                    .map(|(name, symbol)| (Cow::Borrowed(name), Some(FactKind::Name(symbol)))),
            );
        }
        names
    }
}
