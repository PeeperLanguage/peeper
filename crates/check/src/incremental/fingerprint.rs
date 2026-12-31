//! Compare what a result saw, including changes hidden by stable type IDs.

use std::hash::{DefaultHasher, Hash, Hasher};
use std::mem;

use arena::Id;
use ids::{ConstArguments, DeclarationCopy, DefId};
use model::program::{self, Module};
use model::semantic_types::{Type, TypeId, Types};
use model::thir::Symbol;
use tree::ast;

use super::{Read, Reuse};
use crate::Checking;
use crate::core::results::Declaration;

pub(super) fn open_parts(
    modules: &[Module],
    types: &Types,
    base: Option<TypeId>,
    parts: impl ExactSizeIterator<Item = Option<TypeId>>,
) -> u64 {
    let mut hasher = DefaultHasher::new();
    // In `type N<T> Base<T>`, the target of Base can change, or the
    // same target name can change from a struct to an interface.
    if let Some(ty) = base {
        ty.hash(&mut hasher);
        if let Some(id) = types[ty].definition() {
            let entry = program::entry(modules, id);
            mem::discriminant(&entry.kind).hash(&mut hasher);
        }
    }
    parts.len().hash(&mut hasher);
    for part in parts {
        part.hash(&mut hasher);
    }
    hasher.finish()
}

/// The signature check needs to know whether a body exists. Include its
/// opening brace, but leave the contents to the body's own check.
fn signature_text(tree: &ast::Tree, declaration: Id<ast::Decl>) -> Option<&str> {
    let ast::Decl::Function(function) = &tree.decls[declaration] else {
        return None;
    };
    let mut span = tree.decls.span(declaration);
    if let Some(body) = function.body {
        span.end = tree.blocks.span(body).start + 1;
    }
    Some(tree.file.slice(span))
}

impl Reuse<'_, '_> {
    /// Moving a declaration shifts its labels together. Editing `fn Take`
    /// to `fn   Take` moves the name within it, so its label needs a fresh check.
    pub(super) fn text_fingerprint(
        &self,
        result: Checking,
        places: &[(DefId, u32)],
    ) -> Option<u64> {
        let mut hasher = DefaultHasher::new();
        for &(definition, _) in places {
            let module = &self.modules[definition.module.index()];
            let tree = &module.ast;
            let entry = module.declarations.get(definition.index)?;
            let own = definition == result.definition();
            if own {
                let attributes = tree.decls[entry.declaration].metadata().attributes;
                attributes.len().hash(&mut hasher);
                for attribute in tree.children.lists.items(attributes) {
                    let span = tree.children.attributes.span(attribute);
                    tree.file.slice(span).hash(&mut hasher);
                }
            }
            let signature = if own && matches!(result, Checking::Body(_)) {
                None
            } else {
                signature_text(tree, entry.declaration)
            };
            let text =
                signature.unwrap_or_else(|| tree.file.slice(tree.decls.span(entry.declaration)));
            text.hash(&mut hasher);
        }
        Some(hasher.finish())
    }

    /// A body is validated by its own result, including all its reads.
    pub(super) fn fingerprint(&self, read: &Read) -> Option<u64> {
        Some(match read {
            Read::Result(Checking::Declaration(copy)) => self.declaration_fingerprint(*copy)?,
            Read::Result(Checking::Body(_)) | Read::Projection(_) => return None,
            Read::Found(scope, definition) => {
                let declared = &self.modules[definition.module.index()].declarations;
                let found = (declared.get(definition.index)).and_then(|entry| {
                    let file = &self.modules[definition.module.index()].ast.file;
                    let name = entry.name.text(file);
                    resolve::untracked(self.modules).lookup(*scope, name)
                });
                self.symbol_fingerprint(found)
            }
            Read::Name(scope, name) => {
                let found = resolve::untracked(self.modules).lookup(*scope, name);
                self.symbol_fingerprint(found)
            }
            Read::Names(scope) => {
                // A reader of the list may pick names by kind, as a
                // suggestion of a type does.
                let names = resolve::untracked(self.modules).names(*scope);
                let mut list: Vec<(&str, u64)> = names
                    .map(|(name, symbol)| (name, self.symbol_fingerprint(Some(symbol))))
                    .collect();
                list.sort_unstable();
                let mut hasher = DefaultHasher::new();
                list.hash(&mut hasher);
                hasher.finish()
            }
        })
    }

    /// A hash of which declaration or module a name stands for and that
    /// entry's text, or of its standing for nothing. The declaration's face
    /// is read apart, when the reader uses it (`Checking::Declaration`).
    fn symbol_fingerprint(&self, symbol: Option<Symbol>) -> u64 {
        let modules = self.modules;
        let mut hasher = DefaultHasher::new();
        symbol
            .map(|symbol| mem::discriminant(&symbol))
            .hash(&mut hasher);
        match symbol {
            None => {}
            Some(Symbol::Module(import)) => {
                let target = import.resolve(modules).module;
                modules[target.index()].path.hash(&mut hasher);
            }
            Some(
                Symbol::Function(definition)
                | Symbol::Type(definition)
                | Symbol::Constant(definition),
            ) => {
                definition.hash(&mut hasher);
                let module = &modules[definition.module.index()];
                let entry = module.declarations.entry(definition.index);
                // Whether a prelude name is seen reads its entry
                // (`resolve::prelude_shares`).
                entry.hash_text(&module.ast.file, &mut hasher);
            }
            // Its payload is the enum's face, which its reader reads apart.
            Some(Symbol::Case { owner, place }) => (owner, place).hash(&mut hasher),
            Some(_) => {
                unreachable!("a name read stands for a module, a declaration or a case")
            }
        }
        hasher.finish()
    }

    /// Hash what a reader sees. A named type keeps its id across edits,
    /// so its members and layout matter too. Missing declaration slots prevent reuse.
    fn declaration_fingerprint(&self, copy: DeclarationCopy) -> Option<u64> {
        let definition = copy.definition;
        let module = &self.modules[definition.module.index()];
        let mut hasher = DefaultHasher::new();
        let entry = module.declarations.get(definition.index)?;
        let file = &module.ast.file;
        definition.index.hash(&mut hasher);
        entry.hash_text(file, &mut hasher);
        // A generic function's copies are worked out from its written
        // signature, which its own checked type does not all show: an `in`
        // naming a parameter of open type.
        if !entry.copy_parameters.is_empty()
            && let Some(written) = signature_text(&module.ast, entry.declaration)
        {
            written.hash(&mut hasher);
        }
        let checked = if copy.arguments == ConstArguments::NONE {
            let checks = &self.tables.module_checks[definition.module.index()];
            let declaration = checks.declarations[definition.index as usize].as_ref()?;
            let snapshot = &self.tracking.modules[definition.module.index()].snapshot;
            if let Some(fingerprint) = snapshot.open_part_fingerprints.get(&definition.index) {
                fingerprint.hash(&mut hasher);
            }
            if let Declaration::Constant(Some(constant)) = declaration {
                constant.hash(&mut hasher);
            }
            declaration.declared_type()
        } else if let Some(open) = self.tables.open_part_types.get(&copy) {
            // A failed projection must be requested again before a user
            // can reuse its error. Its diagnostics live only for this compile.
            open.hash(&mut hasher);
            None
        } else {
            let ty = self.tables.checked_copy_type(copy);
            // A failed use must report its error again at the current call.
            if ty.is_some_and(|ty| self.tables.copy_failed(ty)) {
                return None;
            }
            ty
        };
        if let Some(ty) = checked {
            ty.hash(&mut hasher);
            // A struct's fields and an enum's payloads, with where each is
            // laid out, which a type holding it is laid out from.
            if let Some(target) = self.tables.types.distinct_target(ty) {
                target.hash(&mut hasher);
            }
            if let Type::Interface { methods, .. } = &self.tables.types[ty] {
                methods.hash(&mut hasher);
            } else {
                for part in self.tables.types.part_types(ty) {
                    part.hash(&mut hasher);
                }
                self.tables.types.representation(ty).hash(&mut hasher);
            }
        }
        Some(hasher.finish())
    }
}
