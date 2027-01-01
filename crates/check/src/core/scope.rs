//! Resolve names in the current checking frame and diagnose invalid paths.
//! Module and type scopes are shared with reuse and the source index (`resolve`).

use crate::observe::FactKind;
use arena::{Id, List};
use diagnostics::Diagnostic;
use diagnostics::suggest::nearest_name;
use ids::{ConstArguments, DefId, ModuleId};
use model::program::{Import, type_parameter_names};
use model::semantic_types;
use model::thir::Symbol;
use resolve::Scope;
use source::Span;
use tree::ast;

use super::builder::ThirBuilder;
use crate::Checker;

impl ThirBuilder<'_, '_, '_> {
    /// An unknown value can be a misspelling of a local or a global.
    pub(crate) fn resolve(&mut self, span: Span) -> Option<Symbol> {
        let found = self.lookup(span);
        if found.is_none() {
            let file = &self.checker.module().ast.file;
            let locals = self
                .names
                .iter()
                .map(|declared| file.slice(self.body.declared_at(declared.local)));
            self.checker
                .report_unknown_name(file.slice(span), span, locals);
        }
        found
    }

    /// A missing name in an incomplete call needs its parameter's namespace
    /// before we can suggest a replacement.
    pub(crate) fn lookup(&mut self, span: Span) -> Option<Symbol> {
        let name = self.checker.module().ast.file.slice(span);
        self.local_at(name, span)
            .or_else(|| self.checker.global_at(name, span))
    }

    /// Record a written local without falling back to a module declaration.
    pub(crate) fn local_at(&mut self, name: &str, span: Span) -> Option<Symbol> {
        let binding = self.local_binding(name)?;
        let symbol = Symbol::Local(binding.local);
        self.checker.record(span, binding.use_fact());
        Some(symbol)
    }
}

impl<'p> Checker<'_, 'p> {
    /// The type the module being checked declares as `name`, which can have
    /// functions (`fn Point::name`, `Entry::is_type`); `None` for any other
    /// name. A type here is always this module's: imports bring in modules,
    /// and the prelude is not copied in.
    pub(crate) fn owner_named(&mut self, name: &str) -> Option<DefId> {
        let module = self.current_module();
        let Some(Symbol::Type(definition)) = self.resolver().lookup(Scope::Module(module), name)
        else {
            return None;
        };
        model::program::entry(self.modules, definition)
            .is_type()
            .then_some(definition)
    }

    /// A filename can give an import a name like `fn` or `xy-z` that cannot
    /// start a path. A type parameter can hide an otherwise usable alias.
    pub(crate) fn import_alias(&mut self, target: ModuleId) -> Option<&'p str> {
        let module = self.current_module();
        let names = self
            .resolver()
            .imports(module)
            .iter()
            .filter(|import| import.module == target)
            .filter_map(Import::name);
        let mut name = names.clone().min()?;
        while !lexer::is_identifier(name)
            || !matches!(self.resolve_global(name), Some(Symbol::Module(_)))
        {
            name = names.clone().filter(|&next| next > name).min()?;
        }
        Some(name)
    }

    /// Only a written use belongs in the index. Probes for shadowing or
    /// suggestions call `resolve_global` directly.
    pub(crate) fn global_at(&mut self, name: &str, span: Span) -> Option<Symbol> {
        let symbol = self.resolve_global(name)?;
        self.record(span, FactKind::named(symbol));
        Some(symbol)
    }

    /// What `name` stands for at the top level: a type parameter of the
    /// declaration being checked, `<T>`, the type
    /// it is given in the current frame. A `const` value is a body local.
    /// Other names resolve around the declaration (`resolve_around`).
    pub(crate) fn resolve_global(&mut self, name: &str) -> Option<Symbol> {
        let copy = self.frame().source;
        if copy.arguments != ConstArguments::NONE
            && let Some((place, declared, _)) = type_parameter_names(self.modules, copy.definition)
                .find(|&(_, _, candidate)| candidate == name)
            && let semantic_types::ConstArgument::Type(ty) =
                self.tables.types.arguments(copy.arguments)[place]
        {
            return Some(Symbol::TypeArgument { ty, declared });
        }
        self.resolve_around(name)
    }

    /// What `name` stands for around the declaration being checked: a
    /// built-in type, which no declaration takes the name of; else a name in
    /// the module's scope; else an exported name of the prelude.
    fn resolve_around(&mut self, name: &str) -> Option<Symbol> {
        if let Some(builtin) = self.tables.types.builtin(name) {
            return Some(Symbol::Builtin(builtin));
        }
        let module = self.current_module();
        self.resolver().resolve(module, name)
    }

    /// Reports the name written at `span`, given to `what` ("a value"), when
    /// it stands for `symbol`, a type, which it would hide; gives whether it
    /// did.
    pub(crate) fn report_type_name_taken(
        &mut self,
        span: Span,
        symbol: Option<Symbol>,
        what: &str,
    ) -> bool {
        let Some(symbol) = symbol.filter(|symbol| symbol.is_type()) else {
            return false;
        };
        let declared = match symbol {
            Symbol::Type(definition) => Some(definition),
            _ => None,
        };
        let text = self.module().ast.file.slice(span);
        let mut diagnostic =
            Diagnostic::type_name_taken(self.current_declaration(), text, what, span);
        if let Some(definition) = declared {
            let (declared, _) = model::program::declared_name(self.modules, definition);
            diagnostic = diagnostic.label(definition, declared.span, "the type is declared here");
        }
        self.report(diagnostic);
        true
    }

    /// Reports each of `parameters`, where a declaration names its type
    /// parameters, that stands for a type around it (`resolve_around`),
    /// which it would hide inside; gives whether one did.
    pub(crate) fn report_type_named_parameters(&mut self, parameters: &[Span]) -> bool {
        let mut reported = false;
        for &parameter in parameters {
            let name = self.module().ast.file.slice(parameter);
            let symbol = self.resolve_around(name);
            reported |= self.report_type_name_taken(parameter, symbol, "a type parameter");
        }
        reported
    }

    /// What the path written as the type expression `path` stands for:
    /// `module::name`, `Type::name` for a function of `Type`, or
    /// `module::Type::name`; with the type before a type's function given
    /// type arguments, `Box::<i32>::name` or `module::Box::<i32>::name`, or
    /// an alias such as `IntBox`, whose arguments give the owner's
    /// parameters first (`copy_called`). The caller resolves the type
    /// arguments on the last name of the path (`resolve_type`). A path
    /// that names nothing or is not supported is reported. Another module's
    /// name is reachable only if it starts with an upper case letter.
    pub(crate) fn resolve_path(
        &mut self,
        path: Id<ast::Type>,
    ) -> Option<(Symbol, Option<semantic_types::TypeId>, List<ast::Type>)> {
        let tree = &self.module().ast;
        let span = tree.types.span(path);
        // Validate the whole path before looking up or recording any name.
        let mut segment = |id| {
            let written = tree.types.span(id);
            match tree.types[id] {
                ast::Type::Name => Some((written, List::EMPTY, written)),
                ast::Type::Generic { name, arguments } => Some((name.span, arguments, written)),
                _ => {
                    self.not_supported(span, "paths with type arguments");
                    None
                }
            }
        };
        let mut members = Vec::new();
        let (mut head_span, mut arguments, mut written) = match tree.types[path] {
            ast::Type::Path(segments) => {
                let mut ids = tree.children.lists.items(segments);
                let first = segment(ids.next().expect("a path has a name"))?;
                members.reserve_exact(ids.len());
                for id in ids {
                    members.push(segment(id)?);
                }
                first
            }
            _ => segment(path)?,
        };
        let mut head = tree.file.slice(head_span);
        let Some(mut symbol) = self.global_at(head, head_span) else {
            self.report_unknown_name(head, head_span, std::iter::empty());
            return None;
        };
        // Each name after the first is looked up in what the one before it
        // names: a module's own names, or a type's functions, which the
        // module that declares the type holds under the type's id.
        let mut owner_type = None;
        for (member_span, member_arguments, member_written) in members {
            // A type given arguments before its function: its copy's.
            let given_type = if arguments.is_empty() {
                None
            } else {
                let named = self.type_named_by(symbol, head_span, arguments, written);
                // The arguments can identify `E::<T>::` even if a case has no layout.
                if named != semantic_types::TypeId::INVALID {
                    self.record(written, FactKind::PathType(named));
                }
                let ty = self.value_type_at(named, written);
                if ty == semantic_types::TypeId::INVALID {
                    return None; // reported
                }
                Some(ty)
            };
            let Some((scope, head_type)) = self.names_after(Some(symbol), given_type, head_span)
            else {
                let message = match symbol {
                    Symbol::Type(_) | Symbol::Builtin(_) | Symbol::TypeArgument { .. } => {
                        format!("`{head}` has no functions")
                    }
                    _ => format!("`{head}` is not a module or a type"),
                };
                self.error(diagnostics::INVALID_OPERATION, message, head_span);
                return None;
            };
            symbol = self.member(scope, head, member_span)?;
            (head, head_span) = (tree.file.slice(member_span), member_span);
            (arguments, written) = (member_arguments, member_written);
            owner_type = head_type;
        }
        Some((symbol, owner_type, arguments))
    }

    /// What the path `path`, written as a value, stands for
    /// (`resolve_path`): a value is given no type arguments after its name.
    pub(crate) fn resolve_value_path(
        &mut self,
        path: Id<ast::Type>,
    ) -> Option<(Symbol, Option<semantic_types::TypeId>)> {
        let resolved = self.resolve_path(path)?;
        self.as_value_path(path, resolved)
    }

    /// What `resolve_path` found the path `path` to stand for, written as a
    /// value: one given type arguments after its name is reported, and so
    /// is a case of a generic enum named without its type arguments
    /// (`Maybe::None`), as the type is, whether or not the enum's check
    /// passed.
    pub(crate) fn as_value_path(
        &mut self,
        path: Id<ast::Type>,
        (symbol, owner_type, arguments): (Symbol, Option<semantic_types::TypeId>, List<ast::Type>),
    ) -> Option<(Symbol, Option<semantic_types::TypeId>)> {
        let span = self.module().ast.types.span(path);
        if !arguments.is_empty() {
            self.not_supported(span, "paths with type arguments");
            return None;
        }
        if let Symbol::Case { owner, .. } = symbol {
            let given =
                owner_type.map_or(ConstArguments::NONE, |ty| self.tables.types[ty].arguments());
            if given == ConstArguments::NONE {
                let name = model::program::declared_text(self.modules, owner);
                self.written_type_arguments(owner, name, List::EMPTY, span)?;
            }
        }
        Some((symbol, owner_type))
    }

    /// Where the names written after `symbol::`, named at `head_span`, are:
    /// an imported module's own names, or the functions of the type
    /// `symbol` names, `given` when written with its arguments
    /// (`Box::<i32>::`), which its declaration holds; with that type, which
    /// gives an alias's arguments too (`IntBox::`). `None` for any other
    /// name, or a type without functions.
    pub fn names_after(
        &mut self,
        symbol: Option<Symbol>,
        given: Option<semantic_types::TypeId>,
        head_span: Span,
    ) -> Option<(Scope, Option<semantic_types::TypeId>)> {
        if let Some(Symbol::Module(import)) = symbol {
            return Some((Scope::Module(import.resolve(self.modules).module), None));
        }
        let ty = match (symbol, given) {
            (_, Some(ty)) => ty,
            (Some(Symbol::Type(definition)), None) => {
                let ty = self.named_type(definition, head_span);
                // A type declaration holds its functions even when its check
                // failed: only an alias needs its type to find them.
                if model::program::entry(self.modules, definition).is_type() {
                    return Some((Scope::Type(definition), Some(ty)));
                }
                ty
            }
            _ => return None,
        };
        let owner = resolve::functions_of(self.modules, &self.tables.types, ty)?;
        Some((Scope::Type(owner), Some(ty)))
    }

    /// Literals and patterns have no receiver before a dot. Keep their
    /// expected owner available even when the field is missing.
    pub(crate) fn listed_field(
        &mut self,
        ty: semantic_types::TypeId,
        name: ast::Ident,
        target: Option<Id<ast::Pattern>>,
        is_written: &dyn Fn(&str) -> bool,
    ) -> Option<(usize, semantic_types::TypeId)> {
        self.record(name.span, FactKind::MemberOf(ty));
        self.resolve_field(ty, name, target, is_written)
    }

    /// A miss also depends on the declaration. When suggesting a replacement,
    /// exclude fields already written elsewhere in this literal or pattern.
    pub(crate) fn resolve_field(
        &mut self,
        ty: semantic_types::TypeId,
        name: ast::Ident,
        target: Option<Id<ast::Pattern>>,
        is_written: &dyn Fn(&str) -> bool,
    ) -> Option<(usize, semantic_types::TypeId)> {
        let definition = self.read_declaration(ty);
        let text = name.text(&self.module().ast.file);
        let fields = || model::program::field_names(self.modules, definition);
        let Some(index) = fields().position(|field| field == text) else {
            let message = format!("`{}` has no field `{text}`", self.type_text(ty));
            let available = fields()
                .filter(|field| !is_written(field))
                .map(|field| (field, 0));
            let meant = nearest_name(text, available).map(str::to_string);
            // In shorthand, replacing the field would also rename the local.
            let shorthand =
                target.is_some_and(|id| self.module().ast.patterns.span(id) == name.span);
            let diagnostic = self.unknown_diagnostic(
                diagnostics::UNKNOWN_FIELD,
                name.span,
                message,
                meant,
                (!shorthand).then_some(name.span),
            );
            self.report(diagnostic);
            return None;
        };
        self.member_at(definition, index, name.span);
        let field = self
            .member_type(ty, index, name.span)
            .expect("a field has a type");
        Some((index, field))
    }

    /// Resolve a member of a module or type.
    /// `head` names where, for messages: "module `utils`", "type `Point`".
    /// An unknown name is reported with the nearest one; another module's
    /// name is reachable only if it starts with an upper case letter.
    pub(crate) fn member(&mut self, scope: Scope, head: &str, span: Span) -> Option<Symbol> {
        let file = &self.module().ast.file;
        let name = file.slice(span);
        let from = self.current_module();
        let Some(found) = self.resolver().lookup(scope, name) else {
            let declared = self
                .resolver()
                .visible_members(scope, from)
                .map(|(name, _)| name);
            let meant = nearest(name, std::iter::empty(), declared);
            let kind = match scope {
                Scope::Module(_) => "module",
                Scope::Type(_) | Scope::Receiver(_) => "type",
            };
            let message = format!("unknown name `{name}` in {kind} `{head}`");
            self.report_unknown(diagnostics::UNDEFINED_NAME, span, message, meant);
            return None;
        };
        self.record(span, FactKind::named(found));
        if !scope.visible(name, from) {
            self.report(
                Diagnostic::new(
                    diagnostics::NOT_EXPORTED,
                    format!("`{name}` is not exported from `{head}`"),
                )
                .label(self.current_declaration(), span, "")
                .note(
                    "names that start with an upper case letter are exported; others are private",
                ),
            );
            return None;
        }
        Some(found)
    }

    /// Reports `name`, written at `span`, which nothing in scope declares,
    /// with the nearest of `locals` and the top-level names.
    pub(crate) fn report_unknown_name<'a>(
        &mut self,
        name: &str,
        span: Span,
        locals: impl Iterator<Item = &'a str>,
    ) {
        let module = self.current_module();
        let globals = self
            .resolver()
            .visible_symbols(module)
            .map(|(declared, _)| declared);
        let meant = nearest(name, locals, globals);
        let message = format!("unknown name `{name}`");
        self.report_unknown(diagnostics::UNDEFINED_NAME, span, message, meant);
    }
}

/// The name nearest to `name` (`nearest_name`): one of `first`, else one of
/// `declared`. A name of `first` wins a tie. Declared names come in hash
/// order, which cannot change the answer: two names that tie suggest nothing.
pub(crate) fn nearest<'d, 'f: 'd>(
    name: &str,
    first: impl Iterator<Item = &'f str>,
    declared: impl Iterator<Item = &'d str>,
) -> Option<String> {
    // `first` may live longer than `declared` (built-in names are
    // `'static`); each is shortened to `declared`'s lifetime so both chain.
    let candidates = first
        .map(|first| -> (&'d str, i32) { (first, 0) })
        .chain(declared.map(|declared| (declared, 1)));
    nearest_name(name, candidates).map(str::to_string)
}

#[cfg(test)]
mod tests {
    use ids::{DefId, ModuleId};
    use model::program::{Import, ImportId, ImportKind};
    use model::thir::Symbol;

    use crate::core::testing::module;
    use resolve::Scope;

    #[test]
    fn imports_come_first_and_the_prelude_is_not_copied_in() {
        let utils = ModuleId::from_index(0);
        let global = ModuleId::from_index(1);
        let main = ModuleId::from_index(2);
        let imports = vec![
            Import {
                kind: ImportKind::Declared {
                    index: 0,
                    name: "utils".into(),
                },
                module: utils,
            },
            Import {
                kind: ImportKind::Prelude,
                module: global,
            },
        ];
        let modules = [
            module("app:utils", "", Vec::new()),
            module("core:global", "fn global() {}", Vec::new()),
            // `utils` is declared too, which loading reports: the import
            // keeps the name.
            module(
                "app:main",
                "import \"app:utils\";\nfn utils() {}\nfn later() {}\n",
                imports,
            ),
        ];
        let name = |name| resolve::untracked(&modules).lookup(Scope::Module(main), name);
        assert_eq!(
            name("utils"),
            Some(Symbol::Module(ImportId {
                importer: main,
                index: 0,
            }))
        );
        let later = DefId {
            module: main,
            index: 1,
        };
        assert_eq!(name("later"), Some(Symbol::Function(later)));
        assert_eq!(name("global"), None, "the prelude is not copied in");
        let mut names: Vec<&str> = resolve::untracked(&modules)
            .names(Scope::Module(main))
            .map(|(name, _)| name)
            .collect();
        names.sort_unstable();
        assert_eq!(names, ["later", "utils", "utils"]);
    }
}
