//! Completion offers names in lookup order so the nearest declaration wins.

use std::borrow::Cow;

use check::observe::FactKind;
use ids::DefId;
use model::entries::EntryKind;
use model::program;
use model::semantic_types::builtin;
use model::semantic_types::{Type, TypeId};
use model::thir::Symbol;
use resolve::Scope;
use source::Span;

use super::Candidate;
use crate::Found;

impl<'p> Found<'p> {
    pub(super) fn scope_names(&mut self, definition: DefId, offset: u32) -> Vec<Candidate<'p>> {
        let modules = self.program.modules.as_slice();
        let file = &self.module().ast.file;
        let body = &self.body;
        let locals = super::locals_at(body, offset)
            .into_iter()
            .rev()
            .map(|local| (file.slice(body.declared_at(local)), Symbol::Local(local)));
        let parameters =
            program::type_parameter_names(modules, definition).map(|(_, declared, name)| {
                let ty = TypeId::INVALID;
                (name, Symbol::TypeArgument { ty, declared })
            });
        let builtins = builtin::builtin_names().map(|name| {
            let ty = self
                .tables
                .types
                .builtin(name)
                .expect("a built-in name names a type");
            (name, Symbol::Builtin(ty))
        });
        let globals = resolve::untracked(modules).visible_symbols(definition.module);
        locals
            .chain(parameters)
            .chain(builtins)
            .chain(globals)
            .map(named)
            .collect()
    }

    /// Keep the written head for snippets even when it has no members.
    pub(super) fn path_names(
        &mut self,
        end: u32,
    ) -> Option<(Span, Vec<Candidate<'p>>, Option<TypeId>)> {
        let (head, symbol, given) = self.facts.iter().find_map(|fact| {
            if fact.span.end != end {
                return None;
            }
            match fact.kind {
                FactKind::Name(symbol) => Some((fact.span, Some(symbol), None)),
                FactKind::PathType(ty) => Some((fact.span, None, Some(ty))),
                _ => None,
            }
        })?;
        let Some((scope, owner)) = self.checker().names_after(symbol, given, head) else {
            return Some((head, Vec::new(), None));
        };
        let visible = resolve::untracked(&self.program.modules).visible_members(scope, self.module);
        Some((head, visible.map(named).collect(), owner))
    }

    /// Field access follows the represented type. Method lookup keeps the
    /// receiver's distinct type, even when it wraps a pointer.
    pub(super) fn member_names(&mut self, ty: TypeId) -> (Vec<Candidate<'p>>, TypeId) {
        let types = &self.tables.types;
        let modules = self.program.modules.as_slice();
        let viewed = types[ty].pointee().unwrap_or(ty);
        let mut names = Vec::new();
        if types[viewed].has_len() {
            names.push((Cow::Borrowed("len"), None));
        } else if let Type::Tuple { parts } = &types[viewed] {
            names.extend((0..parts.len()).map(|place| {
                let part = FactKind::Part {
                    tuple: viewed,
                    place: place as u32,
                };
                (Cow::Owned(place.to_string()), Some(part))
            }));
        } else if let Some(owner) = types[viewed].definition() {
            match program::entry(modules, owner).kind {
                EntryKind::Struct { .. } => {
                    names.extend(members(owner, program::field_names(modules, owner)));
                }
                EntryKind::Interface { .. } => {
                    let methods = program::method_names(modules, owner).into_iter().flatten();
                    names.extend(members(owner, methods));
                }
                _ => {}
            }
        }
        let receiver = types.identity(ty).pointee().unwrap_or(ty);
        if let Some(owner) = self.checker().functions_of(receiver) {
            let functions =
                resolve::untracked(modules).visible_members(Scope::Type(owner), self.module);
            names.extend(
                functions
                    .filter(|&(_, symbol)| {
                        let Symbol::Function(function) = symbol else {
                            return false;
                        };
                        program::entry(modules, function).function().takes_self
                    })
                    .map(named),
            );
        }
        (names, viewed)
    }
}

fn named((name, symbol): (&str, Symbol)) -> Candidate<'_> {
    (Cow::Borrowed(name), Some(FactKind::named(symbol)))
}

pub(super) fn members<'p>(
    owner: DefId,
    names: impl Iterator<Item = &'p str>,
) -> impl Iterator<Item = Candidate<'p>> {
    (0..).zip(names).map(move |(place, name)| {
        let fact = FactKind::Member { owner, place };
        (Cow::Borrowed(name), Some(fact))
    })
}
