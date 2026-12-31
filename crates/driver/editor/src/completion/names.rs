//! Completion offers names in lookup order so the nearest declaration wins.

use std::borrow::Cow;

use check::observe::FactKind;
use ids::DefId;
use model::program;
use model::semantic_types::builtin;
use model::semantic_types::{Fields, TypeId};
use model::thir::Symbol;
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

    /// Snippets need the same receiver as calls to infer the owner's arguments.
    pub(super) fn member_names(&mut self, ty: TypeId) -> (Vec<Candidate<'p>>, TypeId) {
        let types = &self.tables.types;
        let modules = self.program.modules.as_slice();
        let viewed = types.field_owner(ty);
        let receiver = types.method_target(ty).unwrap_or(ty);
        let mut names = Vec::new();
        match resolve::fields(modules, &types[viewed]) {
            Fields::Length => names.push((Cow::Borrowed(resolve::LENGTH), None)),
            Fields::Numbered(count) => names.extend((0..count).map(|place| {
                let part = FactKind::Part {
                    tuple: viewed,
                    place: place as u32,
                };
                (Cow::Owned(place.to_string()), Some(part))
            })),
            Fields::Named(owner) => names.extend(fields(modules, owner)),
            Fields::None => {}
        }
        if let Some(owner) = resolve::functions_of(modules, types, receiver) {
            let (inherited, functions) =
                resolve::untracked(modules).methods(owner, types[viewed].definition(), self.module);
            if let Some(methods) = inherited {
                let mut checker = self.checker();
                names.reserve(methods.size_hint().1.unwrap_or_default());
                names.extend(
                    methods
                        .filter(|&(_, slot, _)| {
                            checker.moves_borrowed_interface(ty, slot as usize) != Some(true)
                        })
                        .map(member),
                );
            }
            names.extend(functions.map(named));
        }
        (names, receiver)
    }
}

fn named((name, symbol): (&str, Symbol)) -> Candidate<'_> {
    (Cow::Borrowed(name), Some(FactKind::named(symbol)))
}

fn member((owner, place, name): resolve::MemberName<'_>) -> Candidate<'_> {
    (Cow::Borrowed(name), Some(FactKind::Member { owner, place }))
}

pub(super) fn fields(
    modules: &[program::Module],
    owner: DefId,
) -> impl Iterator<Item = Candidate<'_>> {
    (0..)
        .zip(program::field_names(modules, owner))
        .map(move |(place, name)| member((owner, place, name)))
}
