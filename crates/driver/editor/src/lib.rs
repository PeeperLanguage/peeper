//! What an editor asks of a program, answered the same way for the language
//! server and for the web page: what hover shows at a place, where the name
//! there is declared, and which names may be written there. Each answer
//! checks the declaration at the place, recording what each of its names
//! stands for, and reads that check; what
//! else it needs, such as another module's constant, the checker works out
//! when asked. Each driver gives the programs that hold the file asked about
//! and turns the answer into its own format.

mod completion;
mod markdown;
mod symbols;
#[cfg(test)]
mod tests;

use std::borrow::Cow;
use std::fmt::Write;
use std::path::Path;
use std::sync::Arc;

use arena::Id;
use check::editor::Request;
use check::{Checker, Checking, Tables};
use compile::session::Session;
use ids::{ConstArguments, DeclarationCopy, DefId, ModuleId};
use machine::Machine;
use model::editor_facts;
use model::entries::EntryKind;
use model::program::{ImportId, Module, Program};
use model::semantic_types;
use model::thir;
use model::thir::BindingSite;
use source::{SourceFile, Span};
use token::TokenKind;
use tree::ast;

/// What hover shows at the 1-based `line` and UTF-16 `column`, in Markdown.
/// Check the file in each program in order. A keyword, operator or literal
/// takes precedence over a name (`name_at`).
pub fn hover(
    modules: &[(&Program, ModuleId)],
    line: usize,
    column: usize,
    target: &'static Machine,
) -> Option<String> {
    let mut checks: Vec<Found> = checks_at(modules, line, column, target).collect();
    // A keyword, an operator or a literal is a token, not a name: asked
    // first, so `/` in `a/2` is not read as the end of `a`.
    if let Some(hover) = checks.first()?.token_doc() {
        return Some(hover);
    }
    let (index, fact) = name_at(&checks)?;
    let found = &mut checks[index];
    if let editor_facts::FactKind::Name(thir::Symbol::Builtin(_)) = fact.kind {
        let written = found.module().ast.file.slice(fact.span);
        let doc = semantic_types::builtin::builtin_doc(written, target.pointer_bits)?;
        return Some(markdown::doc_hover(written, &doc));
    }
    found.name_hover(fact)
}

/// The file and span where the name at the 1-based `line` and UTF-16
/// `column` is declared, checking `modules` in order (`name_at`). A built-in
/// name is declared nowhere.
pub fn definition<'p>(
    modules: &[(&'p Program, ModuleId)],
    line: usize,
    column: usize,
    target: &'static Machine,
) -> Option<(&'p Arc<SourceFile>, Span)> {
    let checks: Vec<Found> = checks_at(modules, line, column, target).collect();
    let (index, fact) = name_at(&checks)?;
    checks[index].definition_of(fact)
}

/// What a name stands for, as references count its uses. Only parameters
/// are shared between a function's constraints and its body.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Named {
    Declaration(DefId),
    Member {
        owner: DefId,
        place: u32,
    },
    TypeParameter {
        owner: DefId,
        ty: semantic_types::TypeId,
    },
    Local {
        owner: Checking,
        local: thir::Local,
    },
}

/// What the fact `fact`, found by `by`, names, if a name.
fn named(by: Checking, fact: &editor_facts::Fact) -> Option<Named> {
    match fact.kind {
        editor_facts::FactKind::Name(
            thir::Symbol::Function(definition)
            | thir::Symbol::Type(definition)
            | thir::Symbol::Constant(definition),
        ) => Some(Named::Declaration(definition)),
        editor_facts::FactKind::Member { owner, place } => Some(Named::Member { owner, place }),
        // Only a generic's own check records facts. Its type parameter is
        // interned by declaration and position, independent of source offsets.
        editor_facts::FactKind::Name(thir::Symbol::TypeArgument { ty, .. }) => {
            Some(Named::TypeParameter {
                owner: by.definition(),
                ty,
            })
        }
        editor_facts::FactKind::Name(thir::Symbol::Local(local))
        | editor_facts::FactKind::Binding {
            local,
            site: BindingSite::Block,
        } => Some(Named::Local { owner: by, local }),
        editor_facts::FactKind::BoundParameter(local)
        | editor_facts::FactKind::Binding {
            local,
            site: BindingSite::Parameter,
        } => Some(Named::Local {
            owner: Checking::Declaration(by.copy()),
            local,
        }),
        _ => None,
    }
}

/// References to a name at a 1-based line and UTF-16 column, ordered by
/// file and position. Document highlights stay within the requested file.
pub fn references<'p>(
    modules: impl IntoIterator<Item = (&'p Program, &'p compile::Results, ModuleId)>,
    line: usize,
    column: usize,
    only_this_file: bool,
    include_declaration: bool,
) -> Vec<(&'p Arc<SourceFile>, Span)> {
    let mut places = Vec::new();
    for (program, results, module) in modules {
        let Some(target) = named_at(program, results, module, line, column) else {
            continue;
        };
        let only = only_this_file.then_some(module);
        let (found, _) = places_of(program, results, target, only, include_declaration, None);
        places.extend(
            found
                .into_iter()
                .map(|(owner, span)| (&program.modules[owner.module.index()].ast.file, span)),
        );
    }
    // Keep the first program's copy of a shared location.
    places.sort_by_key(|&(file, span)| place_key(file, span));
    places.dedup_by_key(|(file, span)| place_key(file, *span));
    places
}

/// The places `references` gives, to be written as `new_name`, or why the
/// rename is refused. The name must be valid, free where the rename reaches
/// and preserve the visibility of names used by another module. The editor
/// cannot rename an interface method together with its implementations.
/// It edits only the project's `package` or a lone file, never a library
/// from another package.
pub fn rename<'p>(
    program: &'p Program,
    results: &compile::Results,
    package: &str,
    (file, line, column): (&Path, usize, usize),
    new_name: &str,
    machine: &'static Machine,
) -> Result<Vec<(&'p Arc<SourceFile>, Span)>, String> {
    if !lexer::is_identifier(new_name) {
        return Err(format!("`{new_name}` is not a name"));
    }
    let Some(target) = program
        .module_id(file)
        .and_then(|module| named_at(program, results, module, line, column))
    else {
        return Err("no name here to rename".to_string());
    };
    let (mut locations, written_there) =
        places_of(program, results, target, None, true, Some(new_name));
    let modules = program.modules.as_slice();
    let module_of = |owner: DefId| &modules[owner.module.index()];
    locations.sort_by_key(|&(owner, span)| place_key(&module_of(owner).ast.file, span));
    locations.dedup_by_key(|(owner, span)| (owner.module, *span));
    let mut places = Vec::with_capacity(locations.len());
    for (owner, span) in locations {
        let module = module_of(owner);
        let file = &module.ast.file;
        // A lone file belongs to the project and has no package prefix.
        if module
            .path
            .split_once(':')
            .is_some_and(|(of, _)| of != package)
        {
            return Err(format!(
                "`{}` is written in `{}`, outside this project",
                file.slice(span),
                source::path_text(file.disk_path())
            ));
        }
        places.push((file, span));
    }
    // A type's function is a separate declaration, not a member fact.
    let member_of = match target {
        Named::Member { owner, .. } => Some(owner),
        Named::Declaration(definition) => {
            let declared = &modules[definition.module.index()];
            let owner = match &model::program::entry(modules, definition).kind {
                EntryKind::Function(function) => function.owner,
                _ => None,
            };
            let owner = owner.map(|owner| owner.text(&declared.ast.file));
            let index = owner.and_then(|owner| declared.names.declarations.get(owner));
            index.map(|&index| DefId {
                module: definition.module,
                index,
            })
        }
        Named::Local { .. } | Named::TypeParameter { .. } => None,
    };
    let declared_there = match (member_of, target) {
        (Some(owner), _) => {
            let module = &modules[owner.module.index()];
            module
                .names
                .member_span(
                    &module.declarations,
                    &module.ast.file,
                    owner.index,
                    new_name,
                )
                .is_some()
        }
        (None, Named::Declaration(owner) | Named::TypeParameter { owner, .. }) => {
            let module = &modules[owner.module.index()];
            semantic_types::builtin::names_a_builtin_type(new_name)
                || module.names.declarations.contains_key(new_name)
                || (module.imports.iter()).any(|import| import.name() == Some(new_name))
        }
        // A local may hide a function, but not a type (`Symbol::is_type`):
        // what the name stands for there, its nearest meaning. Any integer
        // width is a built-in, more than `global_names` lists.
        (None, Named::Local { owner, .. }) => {
            semantic_types::builtin::names_a_builtin_type(new_name) || {
                let types = semantic_types::Types::new(machine);
                let mut tables = Tables::new(modules, types);
                let mut session = Session::new(modules, false, None);
                let mut checker = Checker::new(modules, &mut tables, &mut session);
                let definition = owner.definition();
                checker.begin_module(definition.module);
                (checker.global_names(definition).into_iter())
                    .find(|&(name, _)| name == new_name)
                    .is_some_and(|(_, symbol)| symbol.is_type())
            }
        }
        (None, Named::Member { .. }) => false,
    };
    if written_there || declared_there {
        return Err(format!(
            "`{new_name}` is a name already where this one is written"
        ));
    }
    if let Named::Member { owner, .. } = target
        && let EntryKind::Interface { .. } = model::program::entry(modules, owner).kind
    {
        return Err(format!(
            "renaming this interface method to `{new_name}` could change which implementation runs"
        ));
    }
    // Of the members, only enum cases are reached through a path (`Color::Red`).
    let path_name = match target {
        Named::Declaration(definition) => Some(model::program::declared_name(modules, definition)),
        Named::Member { owner, place } => match &model::program::entry(modules, owner).kind {
            EntryKind::Enum { cases } => cases
                .get(place as usize)
                .map(|&case| (case, &modules[owner.module.index()].ast.file)),
            EntryKind::Struct { .. }
            | EntryKind::Interface { .. }
            | EntryKind::Function(_)
            | EntryKind::Distinct
            | EntryKind::Alias
            | EntryKind::Constant => None,
        },
        Named::Local { .. } | Named::TypeParameter { .. } => None,
    };
    if let Some((name, declared_in)) = path_name {
        let old = name.text(declared_in);
        if model::program::is_exported(old) != model::program::is_exported(new_name)
            && places
                .iter()
                .any(|(file, _)| file.disk_path() != declared_in.disk_path())
        {
            return Err(format!(
                "another module uses `{old}`, and `{new_name}` would change whether it is exported"
            ));
        }
    }
    Ok(places)
}

/// What a name stands for, as an editor colors it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NameClass {
    Module,
    /// A built-in type or a type alias.
    Type,
    Struct,
    Interface,
    Enum,
    TypeParameter,
    Function,
    /// A type's function, or an interface's method.
    Method,
    Field,
    EnumCase,
    Parameter,
    Variable,
    /// A `const`, at module scope or in a body.
    Constant,
}

/// Each name written in `module`, with what it stands for, from the facts
/// `results`, a reusable compile of `program`, kept: ordered by place, none
/// overlapping another. A word the lexer reads as a keyword or a built-in
/// name, such as `self`, is the grammar's to color, and has none.
pub fn name_classes(
    program: &Program,
    results: &compile::Results,
    module: ModuleId,
) -> Vec<(Span, NameClass)> {
    let modules = program.modules.as_slice();
    let declared_class = |definition: DefId| match &model::program::entry(modules, definition).kind
    {
        EntryKind::Function(function) if function.owner.is_some() => NameClass::Method,
        EntryKind::Function(_) => NameClass::Function,
        EntryKind::Constant => NameClass::Constant,
        EntryKind::Struct { .. } => NameClass::Struct,
        EntryKind::Interface { .. } => NameClass::Interface,
        EntryKind::Enum { .. } => NameClass::Enum,
        EntryKind::Alias | EntryKind::Distinct => NameClass::Type,
    };
    let written = &modules[module.index()].ast.file;
    let used = results.facts(Some(module)).filter_map(|(_, fact)| {
        if lexer::word_kind(written.slice(fact.span)).is_some() {
            return None;
        }
        let class = match fact.kind {
            editor_facts::FactKind::Name(thir::Symbol::Module(_)) => NameClass::Module,
            editor_facts::FactKind::Name(thir::Symbol::Case { .. }) => {
                unreachable!("a case's fact is a member (`FactKind::named`)")
            }
            editor_facts::FactKind::Name(
                thir::Symbol::Function(definition)
                | thir::Symbol::Constant(definition)
                | thir::Symbol::Type(definition),
            ) => declared_class(definition),
            editor_facts::FactKind::Name(thir::Symbol::Builtin(_)) => NameClass::Type,
            editor_facts::FactKind::Name(thir::Symbol::TypeArgument { .. }) => {
                NameClass::TypeParameter
            }
            editor_facts::FactKind::Name(thir::Symbol::Local(thir::Local::Constant(_)))
            | editor_facts::FactKind::BoundParameter(thir::Local::Constant(_))
            | editor_facts::FactKind::Binding {
                local: thir::Local::Constant(_),
                ..
            } => NameClass::Constant,
            editor_facts::FactKind::Name(thir::Symbol::Local(thir::Local::Variable(_)))
            | editor_facts::FactKind::Binding {
                site: BindingSite::Block,
                ..
            } => NameClass::Variable,
            // The signature already supplies ordinary parameter names.
            editor_facts::FactKind::Binding {
                site: BindingSite::Parameter,
                ..
            } => return None,
            editor_facts::FactKind::Member { owner, .. } => {
                match model::program::entry(modules, owner).kind {
                    EntryKind::Interface { .. } => NameClass::Method,
                    EntryKind::Enum { .. } => NameClass::EnumCase,
                    _ => NameClass::Field,
                }
            }
            editor_facts::FactKind::Parameter { .. }
            | editor_facts::FactKind::BoundParameter(thir::Local::Variable(_)) => {
                NameClass::Parameter
            }
            editor_facts::FactKind::Copy { .. }
            | editor_facts::FactKind::Literal(_)
            | editor_facts::FactKind::PathType(_)
            | editor_facts::FactKind::Part { .. }
            | editor_facts::FactKind::MemberOf(_)
            | editor_facts::FactKind::SpreadArgument { .. }
            | editor_facts::FactKind::SpreadEntry { .. }
            | editor_facts::FactKind::Matched(_) => {
                return None;
            }
        };
        Some((fact.span, class))
    });
    // A declaration's own name is not a fact: its check names what it declares.
    let declared = (modules[module.index()].declarations.in_order()).map(|(index, entry)| {
        let class = declared_class(DefId { module, index });
        (entry.name.span, class)
    });
    let mut classes: Vec<(Span, NameClass)> = used.chain(declared).collect();
    classes.sort_by_key(|&(span, _)| (span.start, span.end));
    let mut end = 0;
    classes.retain(|&(span, _)| {
        let apart = span.start >= end;
        end = end.max(span.end);
        apart
    });
    classes
}

/// What the name at the cursor stands for. A declaration's own name
/// comes from the declaration index. Its uses come from the recorded facts.
fn named_at(
    program: &Program,
    results: &compile::Results,
    module: ModuleId,
    line: usize,
    column: usize,
) -> Option<Named> {
    let loaded = &program.modules[module.index()];
    let offset = loaded.ast.file.utf16_offset(line, column) as u32;
    // A cursor right after a word is on it.
    let holds = |span: Span| span.start <= offset && offset <= span.end;
    let at_fact = results
        .facts(Some(module))
        .filter(|(_, fact)| holds(fact.span))
        .find_map(|(by, fact)| named(by, fact));
    at_fact.or_else(|| {
        let mut entries = loaded.declarations.in_order();
        let (index, _) = entries.find(|(_, entry)| holds(entry.name.span))?;
        Some(Named::Declaration(DefId { module, index }))
    })
}

/// In `let .{ x } = p` the same span declares a local and uses a field.
fn declares(modules: &[Module], by: Checking, fact: &editor_facts::Fact) -> bool {
    match fact.kind {
        editor_facts::FactKind::Binding { .. } => true,
        editor_facts::FactKind::Name(thir::Symbol::TypeArgument { declared, .. }) => {
            fact.span == declared
        }
        editor_facts::FactKind::Member { owner, place } => {
            by.definition() == owner
                && model::program::entry(modules, owner)
                    .members()
                    .get(place as usize)
                    .is_some_and(|name| name.span == fact.span)
        }
        _ => false,
    }
}

/// Find each use and, for a rename, whether a declaration containing a
/// use already mentions the new name. A signature and body share names.
fn places_of(
    program: &Program,
    results: &compile::Results,
    target: Named,
    only: Option<ModuleId>,
    include_declaration: bool,
    new_name: Option<&str>,
) -> (Vec<(DefId, Span)>, bool) {
    let modules = program.modules.as_slice();
    let module = |owner: DefId| &modules[owner.module.index()];
    let key = |owner: DefId| (owner.module.index(), owner.index);
    let mut taken = Vec::new();
    let mut places = Vec::new();
    for (by, fact) in results.facts(only) {
        let Some(name) = named(by, fact) else {
            continue;
        };
        let owner = by.definition();
        if name == target && (include_declaration || !declares(modules, by, fact)) {
            places.push((owner, fact.span));
        }
        if let Some(new_name) = new_name
            && module(owner).ast.file.slice(fact.span) == new_name
        {
            taken.push(key(owner));
        }
    }
    taken.sort_unstable();
    let collision = !taken.is_empty()
        && places
            .iter()
            .any(|&(owner, _)| taken.binary_search(&key(owner)).is_ok());
    // A declaration's own name is not a use. Include it when requested.
    if include_declaration
        && let Named::Declaration(definition) = target
        && only.is_none_or(|module| module == definition.module)
        && let Some(entry) = module(definition).declarations.get(definition.index)
    {
        places.push((definition, entry.name.span));
    }
    (places, collision)
}

fn place_key(file: &SourceFile, span: Span) -> (&Path, u32, u32) {
    (file.disk_path(), span.start, span.end)
}

/// Suggestions at one source position and the text they replace.
pub struct Completions<'p> {
    pub file: &'p SourceFile,
    pub word: Span,
    pub items: Vec<Completion<'p>>,
}

/// A name completion offers, with what it is.
pub struct Completion<'p> {
    /// Borrowed from the source, or made for a name none writes: a tuple's
    /// part, `0`.
    pub name: Cow<'p, str>,
    pub kind: NameKind,
    /// How it is declared, on one line, as Peeper text holding the name:
    /// `fn Add(a: i32) -> i32`, `mut total: i64`, `struct Spot`. `None`
    /// for a name no declaration declares, as `len` or `i32`.
    pub declared: Option<String>,
    pub snippet: Option<CallSnippet>,
}

/// An editable call in the snippet syntax shared by LSP clients and Monaco.
pub struct CallSnippet {
    pub text: String,
    /// Earlier start and matching filter text when replacing the separator too.
    pub prefix: Option<(u32, String)>,
}

/// What a name completion offers stands for, as an editor groups names.
/// Worked out only in `Found::described`, from what the compiler records
/// (`editor_facts::FactKind`, `entries::EntryKind`); a driver renames it to its
/// protocol's kind and decides nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NameKind {
    Function,
    Method, // a function taking `self`
    Field,
    EnumCase,
    Variable,
    Constant,
    Type, // a struct, an alias or a built-in type
    Interface,
    Enum,
    Module,
    TypeParameter,
}

/// The names that may be written at the 1-based `line` and UTF-16 `column`
/// in the first module holding the file (`Found::completion`).
pub fn completion<'p>(
    modules: &[(&'p Program, ModuleId)],
    line: usize,
    column: usize,
    target: &'static Machine,
    include_arguments: bool,
) -> Option<Completions<'p>> {
    checks_at(modules, line, column, target)
        .next()?
        .completion(include_arguments)
}

/// What the check of the declaration at a place in one program found.
struct Found<'p> {
    program: &'p Program,
    module: ModuleId,
    offset: u32,                // the place, in the module's text
    declaration: Option<DefId>, // the one holding the place, checked
    tables: Tables,
    session: Session<'p>,
    body: thir::Body, // the checked body at the cursor
    facts: Vec<editor_facts::Fact>,
}

/// A shared file can have a different module ID in each program.
fn checks_at<'a, 'p>(
    modules: &'a [(&'p Program, ModuleId)],
    line: usize,
    column: usize,
    target: &'static Machine,
) -> impl Iterator<Item = Found<'p>> + 'a {
    modules.iter().map(move |&(program, module)| {
        let source = &program.modules[module.index()].ast.file;
        let offset = source.utf16_offset(line, column) as u32;
        Found::check(program, module, offset, target)
    })
}

/// The name at the place each of `checks` was made for, and what it stands
/// for: a name its check recorded, a local's use giving the local where it
/// is declared; else the name of one of the module's declarations. A name
/// holds the bytes of its span, and else one ending at the place is taken,
/// as a cursor right after a word is on it; each rule is tried in every
/// check before the next.
fn name_at(checks: &[Found<'_>]) -> Option<(usize, editor_facts::Fact)> {
    let holds: [fn(Span, u32) -> bool; 2] = [
        |span, offset| span.start <= offset && offset < span.end,
        |span, offset| span.end == offset,
    ];
    holds.into_iter().find_map(|holds| {
        checks.iter().enumerate().find_map(|(index, found)| {
            let fact = found.name_holding(|span| holds(span, found.offset))?;
            Some((index, fact))
        })
    })
}

impl<'p> Found<'p> {
    /// Checks the declaration of `module` that holds `offset`, or a place
    /// right after it, with a fresh checker that records what each name
    /// stands for. Between declarations only an import's alias has a
    /// meaning. A program that cannot be checked (`Program::checkable`)
    /// gives none.
    fn check(
        program: &'p Program,
        module: ModuleId,
        offset: u32,
        target: &'static Machine,
    ) -> Found<'p> {
        let modules = program.modules.as_slice();
        let tree = &modules[module.index()].ast;
        let holds = |span: Span| span.start <= offset && offset <= span.end;
        let mut declarations = modules[module.index()].declarations.in_order();
        let declared = declarations.find_map(|(index, entry)| {
            holds(tree.decls.span(entry.declaration))
                .then_some((DefId { module, index }, entry.declaration))
        });
        let declaration = declared.map(|(definition, _)| definition);
        let types = semantic_types::Types::new(target);
        let mut found = Found {
            program,
            module,
            offset,
            declaration,
            tables: Tables::new(modules, types),
            session: Session::new(modules, false, None),
            body: thir::Body::default(),
            facts: Vec::new(),
        };
        found.checker().begin_module(module);
        if !program.checkable {
            return found;
        }

        let request = match declared {
            Some((definition, id)) => {
                let keep = match tree.decls[id] {
                    ast::Decl::Const { .. } => true,
                    ast::Decl::Function(function) => tree
                        .constraint_span(function.signature.constraints)
                        .is_some_and(holds),
                    ast::Decl::Type(_) | ast::Decl::Distinct(_) | ast::Decl::Alias(_) => false,
                };
                Request::Query {
                    keep_body_of: keep.then_some(definition),
                }
            }
            None => Request::Program(Default::default()),
        };
        found.tables.record_facts(request);
        found.checker().declare_types(module);
        let own = declared.and_then(|(definition, id)| {
            let copy = DeclarationCopy {
                definition,
                arguments: ConstArguments::NONE,
            };
            if let ast::Decl::Function(function) = tree.decls[id] {
                return found
                    .session
                    .check_tree(&mut found.tables, copy, function.name.span, &mut found.body)
                    .then_some(copy);
            }
            found.checker().check_declaration(definition);
            matches!(tree.decls[id], ast::Decl::Const { .. }).then_some(copy)
        });
        found.facts = found.query_facts(own);
        found
    }

    /// A constant initializer or `where` clause has its own local IDs.
    /// Use its body only when the cursor lies inside that scope.
    fn query_facts(&mut self, own: Option<DeclarationCopy>) -> Vec<editor_facts::Fact> {
        let (mut facts, declared) = self.tables.take_module_facts(self.module);
        if let Some(copy) = own {
            if let Some(declared) = declared {
                self.body = *declared;
            }
            let mut found = facts
                .remove(&Checking::Declaration(copy))
                .unwrap_or_default();
            found.extend(facts.remove(&Checking::Body(copy)).unwrap_or_default());
            return found;
        }

        // Without a usable body no local IDs can be resolved. Keep each
        // signature before its body, followed by the module's import aliases.
        let mut rest: Vec<_> = facts.into_iter().collect();
        rest.sort_unstable_by_key(|(by, _)| {
            (by.definition().index, matches!(by, Checking::Body(_)))
        });
        let checked = self.module();
        let aliases = (checked.imports.iter().enumerate()).filter_map(|(index, import)| {
            let alias = import.kind.declaration(&checked.ast)?.alias?;
            let resolved = ImportId {
                importer: self.module,
                index: index as u32,
            };
            Some(editor_facts::Fact {
                span: alias.span,
                kind: editor_facts::FactKind::Name(thir::Symbol::Module(resolved)),
            })
        });
        (rest.into_iter())
            .flat_map(|(_, facts)| facts)
            .filter(|fact| {
                !matches!(
                    fact.kind,
                    editor_facts::FactKind::Name(thir::Symbol::Local(_))
                        | editor_facts::FactKind::BoundParameter(_)
                        | editor_facts::FactKind::Binding { .. }
                )
            })
            .chain(aliases)
            .collect()
    }

    /// A checker over this check's tables.
    fn checker(&mut self) -> Checker<'_, 'p> {
        Checker::new(&self.program.modules, &mut self.tables, &mut self.session)
    }

    fn module(&self) -> &'p Module {
        &self.program.modules[self.module.index()]
    }

    /// The text of `ty`, a type of the module's table; `None` for one the
    /// check did not find, as after an error.
    fn known_type(&self, ty: semantic_types::TypeId) -> Option<String> {
        (ty != semantic_types::TypeId::INVALID)
            .then(|| model::program::type_text(&self.program.modules, &self.tables.types, ty))
    }

    /// The first name whose span `holds`, with what it stands for, a local's
    /// use giving the local where it is declared; else the name of one of
    /// the module's declarations.
    fn name_holding(&self, holds: impl Fn(Span) -> bool) -> Option<editor_facts::Fact> {
        if let Some(name) = self
            .facts
            .iter()
            .find(|fact| fact.kind.is_name() && holds(fact.span))
        {
            let span = match name.kind {
                editor_facts::FactKind::Name(thir::Symbol::Local(local))
                | editor_facts::FactKind::BoundParameter(local) => self.body.declared_at(local),
                _ => name.span,
            };
            return Some(editor_facts::Fact {
                span,
                kind: name.kind,
            });
        }
        let tree = &self.module().ast;
        let mut declarations = self.module().declarations.in_order();
        let (slot, entry) =
            declarations.find(|&(_, entry)| holds(tree.decls[entry.declaration].name().span))?;
        let declaration = entry.declaration;
        let definition = DefId {
            module: self.module,
            index: slot,
        };
        Some(editor_facts::Fact {
            span: tree.decls[declaration].name().span,
            kind: editor_facts::FactKind::Name(thir::Symbol::declared(
                &self.program.modules,
                definition,
            )),
        })
    }

    /// What hover shows for the keyword, operator or literal at the place,
    /// if one is there: its text, or a literal's type, as a Peeper block,
    /// then what it is.
    fn token_doc(&self) -> Option<String> {
        let tree = &self.module().ast;
        let offset = self.offset;
        // Only the lexer tells a keyword from the same word in a comment or
        // a string.
        let (tokens, _) = lexer::scan(&tree.file);
        let mut tokens = tokens.iter();
        let token = tokens.find(|token| token.span.start <= offset && offset < token.span.end)?;
        match token.kind {
            TokenKind::Ellipsis => return self.ellipsis_hover(*token),
            TokenKind::DotDot | TokenKind::DotDotEqual => return self.range_hover(*token),
            TokenKind::Underscore => return self.underscore_hover(*token),
            _ => {}
        }
        // Which operator a token is (`-` subtracts or negates) the tree
        // tells: a binary one is where the tree wrote it, a unary one starts
        // its expression. It wins over the token's own doc, which is for its
        // other uses (`&` is a bit-and or a reference).
        let start = token.span.start;
        let operator = |expression| match tree.exprs[expression] {
            ast::Expr::Binary { op, op_span, .. } if op_span == token.span => {
                Some((op.symbol(), op.doc()))
            }
            ast::Expr::Unary { op, .. } if tree.exprs.span(expression).start == start => {
                Some((op.symbol(), op.doc()))
            }
            _ => None,
        };
        let mut operators = tree.exprs.ids().filter_map(operator);
        if let Some((shown, doc)) = operators.find(|&(symbol, _)| symbol == token.kind.text()) {
            return doc.map(|doc| markdown::doc_hover(shown, doc));
        }
        // A tuple's part, `t.0`, is written as a number but is none. It is
        // shown in its place, one part around it as `_` and more as `...`.
        let part = self.facts.iter().find_map(|fact| match fact.kind {
            editor_facts::FactKind::Part { tuple, place } if fact.span == token.span => {
                Some((tuple, place as usize))
            }
            _ => None,
        });
        if let Some((tuple, place)) = part {
            let types = &self.tables.types;
            let semantic_types::Type::Tuple { parts } = &types[tuple] else {
                unreachable!("a part is a tuple's")
            };
            let hidden = |count| match count {
                0 => None,
                1 => Some("_"),
                _ => Some("..."),
            };
            let part = model::program::type_text(&self.program.modules, types, parts[place]);
            let shown: Vec<&str> = (hidden(place).into_iter())
                .chain([part.as_str()])
                .chain(hidden(parts.len() - place - 1))
                .collect();
            // `(A)` would read as `A` grouped.
            let comma = if parts.len() == 1 { "," } else { "" };
            let shown = format!("({}{comma})", shown.join(", "));
            return Some(markdown::peeper_block(&shown));
        }
        let doc = token.kind.doc()?;
        let fact = self.facts.iter().find(|fact| fact.span == token.span);
        // A literal shows the type its check gave it; `self`, which is a
        // variable, its binding.
        let text = token.kind.text();
        let shown = match fact.map(|fact| fact.kind) {
            Some(editor_facts::FactKind::Literal(ty)) => {
                model::program::type_text(&self.program.modules, &self.tables.types, ty)
            }
            Some(editor_facts::FactKind::BoundParameter(thir::Local::Variable(variable))) => {
                let variable = &self.body.variables[variable];
                let ty = self.known_type(variable.ty);
                format!("let {}", binding(variable.mutable, text, ty.as_deref()))
            }
            Some(editor_facts::FactKind::Parameter { ty, mutable }) => {
                format!(
                    "let {}",
                    binding(mutable, text, self.known_type(ty).as_deref())
                )
            }
            _ => text.to_string(),
        };
        Some(markdown::doc_hover(&shown, doc))
    }

    /// Where the resolved name is declared, without asking for its value or type.
    fn definition_of(&self, fact: editor_facts::Fact) -> Option<(&'p Arc<SourceFile>, Span)> {
        match fact.kind {
            editor_facts::FactKind::Name(thir::Symbol::Local(_))
            | editor_facts::FactKind::BoundParameter(_)
            | editor_facts::FactKind::Binding { .. }
            | editor_facts::FactKind::Parameter { .. } => {
                Some((&self.module().ast.file, fact.span))
            }
            editor_facts::FactKind::Name(thir::Symbol::Case { .. }) => {
                unreachable!("a case's fact is a member (`FactKind::named`)")
            }
            editor_facts::FactKind::Name(thir::Symbol::TypeArgument { declared, .. }) => {
                Some((&self.module().ast.file, declared))
            }
            editor_facts::FactKind::Name(
                thir::Symbol::Function(definition)
                | thir::Symbol::Constant(definition)
                | thir::Symbol::Type(definition),
            )
            | editor_facts::FactKind::Copy {
                function: DeclarationCopy { definition, .. },
                ..
            } => {
                let (name, file) = model::program::declared_name(&self.program.modules, definition);
                Some((file, name.span))
            }
            editor_facts::FactKind::Member { owner, place } => {
                let tree = &self.program.modules[owner.module.index()].ast;
                let name = model::program::entry(&self.program.modules, owner)
                    .members()
                    .get(place as usize)?;
                Some((&tree.file, name.span))
            }
            editor_facts::FactKind::Name(thir::Symbol::Module(import)) => {
                let imported = import.resolve(&self.program.modules).module;
                Some((
                    &self.program.modules[imported.index()].ast.file,
                    Span::at(0),
                ))
            }
            editor_facts::FactKind::Name(thir::Symbol::Builtin(_)) => None,
            editor_facts::FactKind::Literal(_)
            | editor_facts::FactKind::PathType(_)
            | editor_facts::FactKind::Part { .. }
            | editor_facts::FactKind::MemberOf(_)
            | editor_facts::FactKind::SpreadArgument { .. }
            | editor_facts::FactKind::SpreadEntry { .. }
            | editor_facts::FactKind::Matched(_) => {
                unreachable!("`name_at` gives only names")
            }
        }
    }

    /// Hover details for a resolved name, including a constant's value when known.
    fn name_hover(&mut self, fact: editor_facts::Fact) -> Option<String> {
        let editor_facts::Fact { span, kind } = fact;
        let modules = self.program.modules.as_slice();
        let module = self.module();
        match kind {
            editor_facts::FactKind::Name(thir::Symbol::Case { .. }) => {
                unreachable!("a case's fact is a member (`FactKind::named`)")
            }
            editor_facts::FactKind::Name(thir::Symbol::Local(thir::Local::Variable(variable)))
            | editor_facts::FactKind::BoundParameter(thir::Local::Variable(variable))
            | editor_facts::FactKind::Binding {
                local: thir::Local::Variable(variable),
                ..
            } => {
                let variable = &self.body.variables[variable];
                let ty = self.known_type(variable.ty);
                Some(self.binding_hover(variable.mutable, span, ty.as_deref()))
            }
            editor_facts::FactKind::Parameter { ty, mutable } => {
                let ty = self.known_type(ty);
                Some(self.binding_hover(mutable, span, ty.as_deref()))
            }
            editor_facts::FactKind::Name(thir::Symbol::Local(thir::Local::Constant(constant)))
            | editor_facts::FactKind::BoundParameter(thir::Local::Constant(constant))
            | editor_facts::FactKind::Binding {
                local: thir::Local::Constant(constant),
                ..
            } => {
                let text = match &self.body.constants[constant].value {
                    Some(semantic_types::CheckedConstant::Known(constant)) => Some(
                        markdown::ConstantText::new(modules, constant, &self.tables.types),
                    ),
                    // Each copy gives the value.
                    Some(semantic_types::CheckedConstant::PerCopy(_)) | None => None,
                };
                let tree = &module.ast;
                let mut declarations = tree.decls.ids();
                let declaration =
                    declarations.find(|&declaration| tree.decls[declaration].name().span == span);
                let hover = if let Some(declaration) = declaration {
                    markdown::declaration_hover(
                        tree,
                        declaration,
                        &module.path,
                        text.as_ref(),
                        None,
                        false,
                    )
                } else {
                    // A `const` parameter, as written: only a copy knows its value.
                    let params = &tree.children.params;
                    let parameter = (params.ids()).find(|&parameter| {
                        params[parameter].name.is_some_and(|name| name.span == span)
                    })?;
                    let written = tree.file.slice(params.span(parameter));
                    markdown::hover_text(&tree.file, &module.path, span, written, None, None)
                };
                Some(hover)
            }
            editor_facts::FactKind::Member { owner, place } => {
                let declared_in = &modules[owner.module.index()];
                let tree = &declared_in.ast;
                let path = &declared_in.path;
                Some(match member(modules, owner, place)? {
                    Member::Field(field) => self.field_hover(owner, place, field, span),
                    Member::Method(method) => {
                        let elsewhere = declared_in.path != module.path;
                        markdown::declaration_hover(tree, method, path, None, None, elsewhere)
                    }
                    Member::Case(case) => {
                        let declared = tree.children.variants[case].name.span;
                        let shown = tree.file.slice(tree.children.variants.span(case));
                        markdown::hover_text(&tree.file, path, declared, shown, None, None)
                    }
                })
            }
            editor_facts::FactKind::Name(
                thir::Symbol::Function(definition)
                | thir::Symbol::Constant(definition)
                | thir::Symbol::Type(definition),
            ) => Some(self.declared_hover(definition, None)),
            editor_facts::FactKind::Copy { function, ty } => {
                let copy = markdown::copy_signature(modules, function, ty, &self.tables.types);
                Some(self.declared_hover(function.definition, Some(&copy)))
            }
            editor_facts::FactKind::Name(thir::Symbol::TypeArgument { declared, .. }) => {
                // Only a copy knows its type.
                let file = &module.ast.file;
                let shown = binding(false, file.slice(declared), Some("type"));
                let hover = markdown::hover_text(file, &module.path, declared, &shown, None, None);
                Some(hover)
            }
            editor_facts::FactKind::Name(thir::Symbol::Module(import)) => {
                let written = self.written_import(import);
                Some(markdown::peeper_block(&written))
            }
            editor_facts::FactKind::Name(thir::Symbol::Builtin(_)) => {
                unreachable!("`hover` answers a built-in name from its docs")
            }
            editor_facts::FactKind::Literal(_)
            | editor_facts::FactKind::PathType(_)
            | editor_facts::FactKind::Part { .. }
            | editor_facts::FactKind::MemberOf(_)
            | editor_facts::FactKind::SpreadArgument { .. }
            | editor_facts::FactKind::SpreadEntry { .. }
            | editor_facts::FactKind::Matched(_) => {
                unreachable!("`name_at` gives only names")
            }
        }
    }

    /// Hover for `field`, at `place` among the fields of the struct `owner`,
    /// named at `span`: the struct with only that field (`struct_text`), as
    /// the use there gives it (`FactKind::MemberOf`).
    fn field_hover(&self, owner: DefId, place: u32, field: Id<ast::Field>, span: Span) -> String {
        let declared_in = &self.program.modules[owner.module.index()];
        let tree = &declared_in.ast;
        let declared = tree.children.fields[field].name.span;
        let used = self.facts.iter().find_map(|fact| match fact.kind {
            editor_facts::FactKind::MemberOf(ty) if fact.span == span => Some(ty),
            _ => None,
        });
        let shown = self.struct_text(owner, used, &[place]);
        markdown::hover_text(&tree.file, &declared_in.path, declared, &shown, None, None)
    }

    /// The struct `owner` with only its fields at the places `shown`, and
    /// one `HIDDEN` for the others. Its types are those of `used`, the
    /// struct a use gives, a generic one's copy, once its fields are laid
    /// out; else as declared.
    fn struct_text(
        &self,
        owner: DefId,
        used: Option<semantic_types::TypeId>,
        shown: &[u32],
    ) -> String {
        let modules = self.program.modules.as_slice();
        let declared_in = &modules[owner.module.index()];
        let tree = &declared_in.ast;
        let types = &self.tables.types;
        let text = |ty| model::program::type_text(modules, types, ty);
        let laid_out = used.and_then(|ty| {
            let ty = types.real(types[ty].pointee().unwrap_or(ty));
            types.members(ty)?;
            Some((ty, types.declared_part_types(&types[ty])))
        });
        let mut written = if let Some((ty, _)) = laid_out {
            format!("struct {}", text(ty))
        } else {
            let declaration = declared_in.declarations.entry(owner.index).declaration;
            tree.file.slice(head(tree, declaration)).trim().to_string()
        };
        written.push_str(" {\n");
        let names: Vec<&str> = model::program::field_names(modules, owner).collect();
        for &place in shown {
            let field = if let Some((_, parts)) = laid_out {
                let field_type = text(parts[place as usize].expect("a field has a type"));
                format!("{}: {field_type}", names[place as usize])
            } else {
                let Some(Member::Field(field)) = member(modules, owner, place) else {
                    unreachable!("a struct's member is a field")
                };
                tree.file
                    .slice(tree.children.fields.span(field))
                    .to_string()
            };
            _ = writeln!(written, "    {field},");
        }
        if shown.len() < names.len() {
            _ = writeln!(written, "    {}", markdown::HIDDEN);
        }
        written.push('}');
        written
    }

    /// The resolved import as written, on one line: `import "app:utils" as u`.
    fn written_import(&self, import: ImportId) -> String {
        let tree = &self.program.modules[import.importer.index()].ast;
        let written = import
            .resolve(&self.program.modules)
            .kind
            .declaration(tree)
            .expect("a module's name is brought in by a written import");
        one_line(&tree.file, written.span)
    }

    /// Hover for a variable or parameter declared at `declared` in the
    /// current module: each is a `let` binding.
    fn binding_hover(&self, mutable: bool, declared: Span, ty: Option<&str>) -> String {
        let module = self.module();
        let file = &module.ast.file;
        let binding = format!("let {}", binding(mutable, file.slice(declared), ty));
        markdown::hover_text(file, &module.path, declared, &binding, None, None)
    }

    /// Hover for a module declaration, with a constant's evaluated value
    /// or the specialized signature at a call site when available. A
    /// program that cannot be checked evaluates nothing: in an import
    /// cycle a constant would read a module its own is not after.
    fn declared_hover(&mut self, definition: DefId, copy: Option<&str>) -> String {
        let modules = self.program.modules.as_slice();
        let declared_in = &modules[definition.module.index()];
        let tree = &declared_in.ast;
        let declaration = declared_in.declarations.entry(definition.index).declaration;
        let declared = tree.decls[declaration].name().span;
        let constant = match tree.decls[declaration] {
            ast::Decl::Const { .. } if self.program.checkable => {
                self.checker().constant(definition, declared)
            }
            _ => None,
        };
        let constant = (constant.as_ref())
            .map(|constant| markdown::ConstantText::new(modules, constant, &self.tables.types));
        let elsewhere = declared_in.path != self.module().path;
        markdown::declaration_hover(
            tree,
            declaration,
            &declared_in.path,
            constant.as_ref(),
            copy,
            elsewhere,
        )
    }
}

/// A member of a type declaration, as `tree` writes it.
enum Member {
    Field(Id<ast::Field>),
    Method(Id<ast::Decl>), // of an interface
    Case(Id<ast::Variant>),
}

/// The member at `place` of the type declaration `owner` of `modules`
/// (`editor_facts::FactKind::Member`); `None` past its last.
fn member(modules: &[Module], owner: DefId, place: u32) -> Option<Member> {
    let tree = &modules[owner.module.index()].ast;
    let &ast::Decl::Type(written) = model::program::declaration(modules, owner) else {
        unreachable!("a member's owner is a type declaration")
    };
    let lists = &tree.children.lists;
    match tree.types[written.ty] {
        ast::Type::Struct { fields } => lists.items(fields).nth(place as usize).map(Member::Field),
        ast::Type::Interface { methods } => {
            lists.items(methods).nth(place as usize).map(Member::Method)
        }
        ast::Type::Enum { variants } => lists.items(variants).nth(place as usize).map(Member::Case),
        _ => unreachable!("only a struct, an interface or an enum has members"),
    }
}

/// The part of `declaration` of `tree` that names it and gives its type,
/// as hover and completion show it: a function up to its body, a constant
/// up to its value, a type up to its members; else all of it.
fn head(tree: &ast::Tree, declaration: Id<ast::Decl>) -> Span {
    let span = tree.decls.span(declaration);
    let end = match tree.decls[declaration] {
        ast::Decl::Function(function) => function
            .body
            .map_or(span.end, |body| tree.blocks.span(body).start),
        ast::Decl::Const {
            value: Some(value), ..
        } => tree.exprs.span(value).start,
        ast::Decl::Type(declared) => tree.types.span(declared.ty).start,
        _ => span.end,
    };
    Span {
        start: span.start,
        end,
    }
}

/// What `file` holds at `span`, on one line, from its tokens: one space
/// where white space or a comment parts two, but none after `(` or before
/// `)`; a `,` before `)` and a last `;` or `=` are left out.
fn one_line(file: &SourceFile, span: Span) -> String {
    let part = Arc::new(SourceFile::new(file.disk_path(), file.slice(span)));
    let (mut tokens, _) = lexer::scan(&part);
    tokens.retain(|token| !matches!(token.kind, TokenKind::Eof | TokenKind::DocComment));
    let ending = tokens.last().map(|last| last.kind);
    if matches!(ending, Some(TokenKind::Semicolon | TokenKind::Assign)) {
        tokens.pop();
    }
    let mut line = String::new();
    let mut previous: Option<token::Token> = None;
    for (index, &token) in tokens.iter().enumerate() {
        let next = tokens.get(index + 1).map(|next| next.kind);
        if token.kind == TokenKind::Comma && next == Some(TokenKind::RightParen) {
            continue;
        }
        if let Some(previous) = previous
            && previous.span.end < token.span.start
            && previous.kind != TokenKind::LeftParen
            && token.kind != TokenKind::RightParen
        {
            line.push(' ');
        }
        line.push_str(part.slice(token.span));
        previous = Some(token);
    }
    line
}

/// A variable as hover shows it: `name: ty`, or `mut name: ty`; its name
/// alone when its type is not known.
fn binding(mutable: bool, name: &str, ty: Option<&str>) -> String {
    let mut binding = String::new();
    if mutable {
        binding.push_str("mut ");
    }
    binding.push_str(name);
    if let Some(ty) = ty {
        binding.push_str(": ");
        binding.push_str(ty);
    }
    binding
}
