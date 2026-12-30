//! Module-scope declarations, without their bodies, one check per category:
//! a type declaration's type and a constant's type and value. A function's
//! type is `functions`'s.

use crate::observe::FactKind;
use arena::{Id, List};
use diagnostics::Diagnostic;
use ids::{ConstArguments, DeclarationCopy, DefId};
use model::entries::BUILTIN_ATTRIBUTE;
use model::entries::EXTERN_ATTRIBUTE;
use model::entries::EntryKind;
use model::layout::depends_on_copy;
use model::layout::layout;
use model::semantic_types;
use model::semantic_types::{CheckedConstant, ConstArgument, Constant, Integer, Type, TypeId};
use model::thir::{Body, Symbol};
use source::Span;
use tree::ast;

use crate::builder;
use crate::concepts::arrays;
use crate::concepts::enums;
use crate::concepts::interfaces;
use crate::concepts::optionals;
use crate::concepts::raw_pointers;
use crate::concepts::structs;
use crate::concepts::tuples;
use crate::scope;
use crate::{Checker, Checking};

/// The most references and slices a struct or an array holds, however deep.
// shortcut: the loan check keeps each one apart, so a struct that holds the
// last one twice costs twice as much at each level, and 40 of them need 2^39
// holders; an array keeps one per element. Real structs and arrays of
// references hold a few; lift this if the check ever tracks them by
// lifetime, as Rust does.
const MOST_HOLDERS: usize = 4_096;

impl Checker<'_, '_> {
    /// The name the type declaration `definition`, being checked, gives its
    /// type: with what its copy is given, for a type with type parameters
    /// (`copy_type`).
    pub(crate) fn declared_name(&mut self, definition: DefId) -> TypeId {
        let copy = self.frame().source;
        debug_assert_eq!(copy.definition, definition);
        self.tables.types.named(definition, copy.arguments)
    }

    /// The type the name of the type declaration or alias `definition` stands
    /// for, named at `used_at`. A type declaration of the module being
    /// checked makes its type (`Type::Named`, a struct's once checked), so
    /// naming it checks nothing; another module's is checked first, as its
    /// own module's work; an alias names its declared type (`Type::Alias`).
    pub(crate) fn named_type(&mut self, definition: DefId, used_at: Span) -> TypeId {
        let is_type = model::program::entry(self.modules, definition).is_type();
        if is_type && definition.module == self.tables.checking() {
            return self.tables.types.named(definition, ConstArguments::NONE);
        }
        // Another module's type is its declaration's check, which its
        // module's compile finished before this one's (`compile`).
        let target = self.declared_type(definition, used_at);
        if is_type {
            target
        } else {
            self.tables.types.alias(definition, target)
        }
    }

    /// The type the module's type declaration or alias `definition` declares:
    /// a new type (`declare_written_type`) or the target of an alias. One with
    /// type parameters, `struct Box<T>`, declares a type in each copy
    /// (`copy_type`); its own check, its `T` a type parameter
    /// (`own_arguments`), reports what is wrong whatever `T` is and gives
    /// its name given nothing (`Type::Named`), which no value has; invalid
    /// when that check reported an error.
    pub(crate) fn check_type_declaration(&mut self, definition: DefId) -> TypeId {
        let written = match *self.declaration(definition) {
            ast::Decl::Type(written) | ast::Decl::Distinct(written) => written,
            ast::Decl::Alias(written) => {
                if !written.type_parameters.is_empty() {
                    return self.not_supported(written.name.span, "generic aliases");
                }
                let target = self.resolve_value_type(written.ty);
                return self.tables.types.real(target);
            }
            _ => unreachable!("`{definition:?}` is a type declaration"),
        };
        if !self.frame().is_generic_declaration() {
            return self.declare_written_type(definition, written);
        }
        let names = &self.module().ast.children;
        let parameters: Vec<Span> = (names.lists.items(written.type_parameters))
            .map(|parameter| names.names.span(parameter))
            .collect();
        if self.report_type_named_parameters(&parameters)
            || self.declare_written_type(definition, written) == TypeId::INVALID
        {
            return TypeId::INVALID;
        }
        self.tables.types.named(definition, ConstArguments::NONE)
    }

    /// A member must be unique within its declaration.
    /// `false` for a repeated name: no path, literal or `match` could tell
    /// the two apart, so the declaration is invalid. Its members are still
    /// checked, for their own errors.
    pub(crate) fn declare_member(&mut self, definition: DefId, place: usize) -> bool {
        let modules = self.modules;
        let members = model::program::entry(modules, definition).members();
        let name = members[place];
        self.member_at(definition, place, name.span);
        let file = &modules[definition.module.index()].ast.file;
        let text = name.text(file);
        // A name missing after a syntax error repeats nothing.
        let mut before = members[..place].iter();
        let Some(first) = before.find(|first| !text.is_empty() && first.text(file) == text) else {
            return true;
        };
        let diagnostic = Diagnostic::redeclared(
            self.current_declaration(),
            text,
            "type",
            name.span,
            first.span,
        );
        self.report(diagnostic);
        false
    }

    /// Only a concrete copy has a layout. An open declaration still tells
    /// its readers the types of its fields or case payloads.
    pub(crate) fn define_members<T: Into<Option<TypeId>>>(
        &mut self,
        named: TypeId,
        parts: Vec<T>,
        lay_out: impl FnOnce(&mut Self, Vec<T>) -> TypeId,
    ) -> TypeId {
        if self.tables.types.is_open(named) {
            #[cfg(feature = "incremental")]
            self.keep_open_parts(parts.into_iter().map(Into::into));
            return named;
        }
        lay_out(self, parts)
    }

    /// The type the module's type declaration `definition`, written
    /// `written`, declares, by the concept its written type belongs to.
    #[deny(
        clippy::wildcard_enum_match_arm,
        clippy::match_wildcard_for_single_variants
    )]
    fn declare_written_type(&mut self, definition: DefId, written: ast::TypeDecl) -> TypeId {
        if matches!(self.declaration(definition), ast::Decl::Distinct(_)) {
            let named = self.declared_name(definition);
            let target = self.resolve_distinct_target(named, written.ty);
            if target == TypeId::INVALID {
                return target;
            }
            #[cfg(feature = "incremental")]
            if self.frame().is_generic_declaration() {
                self.keep_open_parts(std::iter::once(Some(target)));
            }
            return named;
        }
        match self.module().ast.types[written.ty] {
            ast::Type::Enum { variants } => {
                enums::declare_enum_type(self, variants, definition, written)
            }
            ast::Type::Interface { .. } => interfaces::declare_interface_type(self, definition),
            ast::Type::Struct { fields } => {
                structs::declare_struct_type(self, fields, definition, written)
            }
            ast::Type::Name
            | ast::Type::Path(_)
            | ast::Type::Generic { .. }
            | ast::Type::Bracketed { .. }
            | ast::Type::Reference { .. }
            | ast::Type::Slice { .. }
            | ast::Type::Variadic { .. }
            | ast::Type::Function(_)
            | ast::Type::Owner
            | ast::Type::Type
            | ast::Type::Array { .. }
            | ast::Type::Tuple(_)
            | ast::Type::Optional(_)
            | ast::Type::Pointer { .. }
            | ast::Type::Invalid => {
                unreachable!("only `struct`, `iface` and `enum` begin a type declaration")
            }
        }
    }

    /// The target is the single part of a distinct declaration, including
    /// when checking it with another declaration's open arguments.
    pub(crate) fn resolve_distinct_target(
        &mut self,
        named: TypeId,
        written: Id<ast::Type>,
    ) -> TypeId {
        let target = self.resolve_value_type(written);
        if target != TypeId::INVALID {
            self.tables.types.define_distinct(named, target);
        }
        target
    }

    /// Reports each attribute of the declaration `definition` but an
    /// `extern` or a `builtin` on a function, the attributes there are;
    /// `check_function` checks their shape.
    pub(crate) fn check_attributes(&mut self, definition: DefId) {
        let tree = &self.module().ast;
        let declaration = self.declaration(definition);
        let function = matches!(declaration, ast::Decl::Function(_));
        for attribute in tree.children.lists.items(declaration.metadata().attributes) {
            let name = tree.children.attributes[attribute].name.text(&tree.file);
            let message = match name {
                EXTERN_ATTRIBUTE | BUILTIN_ATTRIBUTE if function => continue,
                EXTERN_ATTRIBUTE => {
                    "`extern` names a C function, so only a function has it".to_owned()
                }
                BUILTIN_ATTRIBUTE => {
                    "`builtin` marks a function the compiler answers, so only a function has it"
                        .to_owned()
                }
                _ => format!("unknown attribute `{name}`"),
            };
            let span = tree.children.attributes.span(attribute);
            self.error(diagnostics::INVALID_DECLARATION, message, span);
        }
    }

    /// The type and value of the module's constant `definition`; `None` when
    /// it had an error. Its value is checked as a body's `const` is, with no
    /// variables in scope.
    pub(crate) fn check_constant(&mut self, definition: DefId) -> Option<Constant> {
        let declaration = model::program::entry(self.modules, definition).declaration;
        let mut body = Body::default();
        let span = self.module().ast.decls.span(declaration);
        let mut builder =
            builder::ThirBuilder::new(self, &mut body, builder::LeaveTarget::ConstantValue, span);
        let checked = builder.check_const_initializer(declaration);
        self.record_declaration_body(body);
        let (constant, _) = checked?;
        match constant {
            CheckedConstant::Known(constant) => Some(constant),
            CheckedConstant::PerCopy(_) => {
                unreachable!("a module's constant is in no generic declaration's own check")
            }
        }
    }

    /// The type of a value whose type is written `ty`: a named type is the
    /// type its declaration declares, so a value's type is complete (an
    /// alias names a complete type already). An interface method's `self`
    /// taken whole is the interface being checked, so it stays a name.
    pub(crate) fn resolve_value_type(&mut self, ty: Id<ast::Type>) -> TypeId {
        let resolved = self.resolve_type(ty);
        let tree = &self.module().ast;
        if let ast::Type::Owner = tree.types[ty]
            && self.is_interface(self.tables.types.identity(resolved))
        {
            return resolved;
        }
        let span = tree.types.span(ty);
        self.value_type_at(resolved, span)
    }

    /// A by-value use depends on the current declaration or copy.
    /// Open types need only their parts.
    pub(crate) fn value_type_at(&mut self, resolved: TypeId, span: Span) -> TypeId {
        // An alias already checked its target at the declaration. Keep its name here.
        let ty = self.tables.types.written(resolved);
        let Some(definition) = ty.definition() else {
            return resolved;
        };
        let copy = DeclarationCopy {
            definition,
            arguments: ty.arguments(),
        };
        if copy.arguments == ConstArguments::NONE {
            if let Some(current) = self.tables.module_checks[definition.module.index()]
                .declaration_type(definition.index)
            {
                return self.read_copy_type(copy, current);
            }
            return self.declared_type(definition, span);
        }
        if matches!(ty, Type::Named { .. }) && self.tables.types.is_open(resolved) {
            return self.open_type(resolved, copy, span);
        }
        if self.declared_type(definition, span) == TypeId::INVALID {
            return TypeId::INVALID;
        }
        self.copy_type(copy, span, copy.arguments)
    }

    /// A pointer can name an interface before its methods have been checked.
    pub(crate) fn is_interface(&self, ty: &Type) -> bool {
        ty.definition().is_some_and(|definition| {
            model::program::entry(self.modules, definition)
                .methods()
                .is_some()
        })
    }

    /// `element`, for an array, slice, reference or raw pointer that holds
    /// or reaches it; `None` when it is invalid. An alias is looked through
    /// where the type is made (`Types::intern`).
    pub(crate) fn element_type(&self, element: TypeId) -> Option<TypeId> {
        (self.tables.types[element] != Type::Invalid).then_some(element)
    }

    /// A raw pointer can name a type before its layout is known, including
    /// in a recursive declaration. Reject direct loans here and check the
    /// full value at every access (`reached_through_pointer`).
    pub(crate) fn written_pointer_target(&mut self, target: TypeId, span: Span) -> Option<TypeId> {
        let named = self.tables.types.identity(target);
        let loan = (named.borrows().is_some() || self.is_interface(named))
            .then(|| self.loan_holder_text(named));
        self.pointer_target(target, span, loan)
    }

    /// An access through a raw pointer needs the full value, including
    /// loans in its fields, elements or payloads.
    pub(crate) fn reached_through_pointer(&mut self, target: TypeId, span: Span) -> Option<TypeId> {
        let types = &self.tables.types;
        let loan = types
            .holds_loans(target)
            .map(|_| self.loan_holder_text(&types[target]));
        self.pointer_target(target, span, loan)
    }

    fn pointer_target(&mut self, target: TypeId, span: Span, loan: Option<&str>) -> Option<TypeId> {
        if let Some(what) = loan {
            self.not_supported(span, &format!("raw pointers to {what}"));
            return None;
        }
        self.element_type(target)
    }

    /// Describe the same type on which the loan was found. A forward
    /// declaration can still have its old representation during an edit.
    pub(crate) fn loan_holder_text(&self, ty: &Type) -> &'static str {
        match ty {
            Type::Reference { .. } => "references",
            Type::Slice { .. } => "slices",
            Type::InterfaceReference { .. } => "interface references",
            _ if self.is_interface(ty) => "owned interfaces",
            Type::Array { .. } => "arrays holding references",
            _ => "structs holding references",
        }
    }

    /// `&target`, or `&mut target` when `mutable` (`element_type`); an
    /// interface reference to an interface.
    pub(crate) fn reference_type(&mut self, mutable: bool, target: TypeId) -> TypeId {
        if self.is_interface(&self.tables.types[target]) {
            return self.tables.types.intern(Type::InterfaceReference {
                mutable,
                interface: target,
            });
        }
        match self.element_type(target) {
            Some(target) => self
                .tables
                .types
                .intern(Type::Reference { mutable, target }),
            None => TypeId::INVALID,
        }
    }

    /// An unknown length still gives an array its shape. Only a concrete
    /// length can be checked against the target's layout limits.
    pub(crate) fn array_type(
        &mut self,
        element: TypeId,
        length: Option<u64>,
        span: Span,
    ) -> TypeId {
        let Some(element) = self.element_type(element) else {
            return TypeId::INVALID;
        };
        let length = match length {
            Some(n) => self.tables.types.array_length(n),
            None => CheckedConstant::PerCopy(self.tables.types.usize),
        };
        let ty = self.tables.types.intern(Type::Array { element, length });
        if depends_on_copy(&self.tables.types, ty) {
            return ty;
        }
        let (size, _) = layout(&self.tables.types, ty);
        self.within_limits(ty, size, self.tables.types.holders_in(ty), span)
    }

    /// `ty`, made at `span` and laid out as `size` bytes holding `holders`
    /// references and slices; or invalid after an error there for each
    /// limit it goes over: more bytes than the target allows for a value, or
    /// more than `MOST_HOLDERS` loans, which no copy of it could count.
    /// Every type laid out from parts is checked here once, so one that
    /// holds it is not reported again: it is invalid as its part is.
    pub(crate) fn within_limits(
        &mut self,
        ty: TypeId,
        size: u64,
        holders: usize,
        span: Span,
    ) -> TypeId {
        let largest = self.tables.types.target.largest_object();
        let mut within = ty;
        if size > largest {
            let (text, target) = (self.type_text(ty), self.tables.types.target.name);
            let message = format!(
                "`{text}` is too big for {target}, where a value takes at most {largest} bytes"
            );
            within = self.error(diagnostics::INVALID_TYPE, message, span);
        }
        if holders > MOST_HOLDERS {
            let text = self.type_text(ty);
            let message = format!("`{text}` holds more than {MOST_HOLDERS} references and slices");
            within = self.error(diagnostics::INVALID_TYPE, message, span);
        }
        within
    }

    /// `range[element]`, written or made at `span`: invalid when `element`
    /// is, reported when it is not an integer.
    pub(crate) fn range_type(&mut self, element: TypeId, span: Span) -> TypeId {
        if element == TypeId::INVALID {
            return element;
        }
        if let Some(range) = self.tables.types.range(element) {
            return range;
        }
        let found = self.type_text(element);
        let message = format!("a range's values must be integers, found `{found}`");
        self.error(diagnostics::INVALID_TYPE, message, span)
    }

    /// Whether an array may have `length` elements, as its `len` is a
    /// `usize` (`check_field`); reported at `span` when not.
    pub(crate) fn length_fits(&mut self, length: &[u64], span: Span) -> bool {
        let usize = Integer {
            signed: false,
            bits: self.tables.types.target.pointer_bits,
        };
        let fits = usize.fits(length, false);
        if !fits {
            let bits = self.tables.types.target.pointer_bits;
            let message = format!("an array length must fit `usize`, of {bits} bits");
            self.error(diagnostics::INVALID_TYPE, message, span);
        }
        fits
    }

    /// A type argument names its type even if a pointer is the only
    /// place the parameter occurs. Requiring its layout would invent a
    /// cycle in `type List Node<Tail>; type Tail List;`.
    fn named_argument(&mut self, ty: TypeId, span: Span) -> TypeId {
        let written = self.tables.types.written(ty);
        let Some(definition) = written.definition().filter(|&id| {
            matches!(
                model::program::entry(self.modules, id).kind,
                EntryKind::Distinct
            )
        }) else {
            return self.type_argument(ty, span);
        };
        let declared = if written.arguments() == ConstArguments::NONE {
            ty
        } else {
            let arguments = self.own_arguments(definition);
            self.tables.types.named(definition, arguments)
        };
        // Only the declaration can introduce an owned interface. Any
        // substituted type was itself checked as an argument.
        self.read_result(Checking::Declaration(DeclarationCopy {
            definition,
            arguments: ConstArguments::NONE,
        }));
        let module = definition.module.index();
        if self.tables.module_checks[module]
            .declaration_type(definition.index)
            .is_none()
        {
            let frame = *self.frame();
            self.tables
                .forward_arguments
                .entry(definition.module)
                .or_default()
                .push((frame, declared, span));
        } else {
            self.type_argument(declared, span);
        }
        ty
    }

    /// The type `symbol`, written `name` and given the type `arguments`
    /// (none for a bare name), stands for at `span`, however it was reached:
    /// every kind of type declaration is `Symbol::Type`, in this module or
    /// another. A generic struct's copy is only named, as any struct is:
    /// its arguments are named too, so `*Box<Node>` in `Node` is no cycle.
    /// A named struct's id becomes its type's once checked, so the copy is
    /// the same however it is reached. An error when it is not a type, or
    /// when the count of `arguments` is not its type parameters'.
    pub(crate) fn type_named_by(
        &mut self,
        symbol: Symbol,
        name: Span,
        arguments: List<ast::Type>,
        span: Span,
    ) -> TypeId {
        let name = self.module().ast.file.slice(name);
        let what = match symbol {
            Symbol::Type(definition) => {
                let Some(written) = self.written_type_arguments(definition, name, arguments, span)
                else {
                    return TypeId::INVALID; // reported
                };
                if written.is_empty() {
                    return self.named_type(definition, span);
                }
                let mut given = Vec::with_capacity(written.len());
                for argument in written {
                    let resolved = self.resolve_type(argument);
                    let span = self.module().ast.types.span(argument);
                    let resolved = self.named_argument(resolved, span);
                    given.push(ConstArgument::Type(resolved));
                }
                if given.contains(&ConstArgument::Type(TypeId::INVALID)) {
                    return TypeId::INVALID; // reported
                }
                let arguments = self.tables.types.const_arguments(&given);
                return self.tables.types.named(definition, arguments);
            }
            _ if !arguments.is_empty() => {
                let message = format!("`{name}` takes no type arguments");
                return self.error(diagnostics::WRONG_ARGUMENT_COUNT, message, span);
            }
            Symbol::Builtin(ty) | Symbol::TypeArgument { ty, .. } => return ty,
            Symbol::Function(_) | Symbol::Constant(_) | Symbol::Local(_) => "a value",
            Symbol::Case { .. } => "an enum case",
            Symbol::Module(_) => "a module",
        };
        let message = format!("`{name}` is {what}, not a type");
        self.error(diagnostics::NOT_A_TYPE, message, span)
    }

    /// The type the name written at `span` stands for, its name recorded: a
    /// built-in type or a top-level declaration (`resolve_type`).
    pub(crate) fn named_type_at(&mut self, span: Span) -> TypeId {
        let symbol = self.resolve_global(self.module().ast.file.slice(span));
        if let Some(symbol) = symbol {
            self.record(span, FactKind::Name(symbol));
        }
        self.resolved_type_name(span, symbol)
    }

    pub(crate) fn resolved_type_name(&mut self, span: Span, symbol: Option<Symbol>) -> TypeId {
        let tree = &self.module().ast;
        let name = tree.file.slice(span);
        match symbol {
            // Text alone has no fixed size: only a reference to it is a
            // value (`text_view`). A type parameter given `&str`
            // stands for the reference, which is the same type.
            Some(Symbol::Builtin(text))
                if matches!(self.tables.types[text], Type::Str | Type::CString) =>
            {
                let (what, view) = match self.tables.types[text] {
                    Type::Str => ("text", "&str"),
                    _ => ("C text", "&cstr"),
                };
                let message = format!("`{name}` is {what} of any length, so it has no fixed size");
                let label = format!("use `{view}` for {what}");
                let diagnostic = Diagnostic::new(diagnostics::INVALID_TYPE, message).label(
                    self.current_declaration(),
                    span,
                    label,
                );
                self.report(diagnostic);
                TypeId::INVALID
            }
            Some(symbol) => self.type_named_by(symbol, span, List::EMPTY, span),
            None if name == semantic_types::builtin::RANGE => {
                let message = format!("`{name}` needs the type of its values: `{name}[T]`");
                self.error(diagnostics::INVALID_TYPE, message, span)
            }
            None => {
                let module = self.current_module();
                let symbols = self.resolver().visible_symbols(module);
                let types = symbols.filter(|&(_, symbol)| matches!(symbol, Symbol::Type(_)));
                let builtin = semantic_types::builtin::builtin_names();
                let meant = scope::nearest(name, builtin, types.map(|(declared, _)| declared));
                let message = format!("unknown type `{name}`");
                self.report_unknown(diagnostics::UNDEFINED_NAME, span, message, meant);
                TypeId::INVALID
            }
        }
    }

    /// `&text` or `&mut text`, written at `span`, when `target` names `str`
    /// or `cstr`: a reference to text is its own type (`Type::Str`,
    /// `Type::CString`), as it holds a count or reads up to a zero byte, and
    /// is read only. `None` when `target` names other than text, as a `const`
    /// type parameter does, even one named `str`: given `&str`, `&T` is a
    /// reference to the view.
    fn text_view(&mut self, mutable: bool, target: Span, span: Span) -> Option<TypeId> {
        let tree = &self.module().ast;
        let name = tree.file.slice(target);
        let Some(Symbol::Builtin(text)) = self.resolve_global(name) else {
            return None;
        };
        if !matches!(self.tables.types[text], Type::Str | Type::CString) {
            return None;
        }
        self.record(target, FactKind::Name(Symbol::Builtin(text)));
        if !mutable {
            return Some(text);
        }
        let message = format!("`&mut {name}` is not a type: text views are read only");
        let diagnostic = Diagnostic::new(diagnostics::INVALID_TYPE, message).label(
            self.current_declaration(),
            span,
            format!("use `&{name}`"),
        );
        self.report(diagnostic);
        Some(TypeId::INVALID)
    }

    /// The type the path `path`, which `resolve_path` found to stand for
    /// `symbol` given `arguments`, names (`type_named_by`).
    pub(crate) fn path_type(
        &mut self,
        path: Id<ast::Type>,
        symbol: Symbol,
        arguments: List<ast::Type>,
    ) -> TypeId {
        let tree = &self.module().ast;
        let span = tree.types.span(path);
        let last = match tree.types[path] {
            ast::Type::Path(segments) => tree
                .children
                .lists
                .items(segments)
                .last()
                .expect("a path has a name"),
            _ => path,
        };
        let name = if let ast::Type::Generic { name, .. } = tree.types[last] {
            Span {
                start: span.start,
                end: name.span.end,
            }
        } else {
            span
        };
        self.type_named_by(symbol, name, arguments, span)
    }

    /// `&target` or `&mut target`, of `target` resolved and written at
    /// `target_span`: an interface is referred to as it is, any other type as
    /// a value's type.
    fn reference_to(&mut self, mutable: bool, target: TypeId, target_span: Span) -> TypeId {
        let target = if self.is_interface(self.tables.types.identity(target)) {
            target
        } else {
            self.value_type_at(target, target_span)
        };
        self.reference_type(mutable, target)
    }
}

impl builder::ThirBuilder<'_, '_, '_> {
    /// The same syntax can denote a type or a value. An unbound name alone
    /// (including within a tuple or reference) settles neither.
    pub(crate) fn expression_type(
        &mut self,
        expression: Id<ast::Expr>,
        required: bool,
    ) -> ArgumentRole {
        source::grow_stack(|| {
            let tree = &self.checker.module().ast;
            let span = tree.exprs.span(expression);
            let ty = match tree.exprs[expression] {
                ast::Expr::Path(path) if !required => {
                    let Some((symbol, _, arguments)) = self.checker.resolve_path(path) else {
                        return ArgumentRole::Unresolved;
                    };
                    if !symbol.is_type() {
                        return ArgumentRole::Value;
                    }
                    self.checker.path_type(path, symbol, arguments)
                }
                ast::Expr::Type(ty) | ast::Expr::Path(ty) => self.checker.resolve_type(ty),
                ast::Expr::Name { .. } => {
                    let symbol = self.lookup(span);
                    if !required {
                        match symbol {
                            None => return ArgumentRole::Unresolved,
                            Some(symbol) if !symbol.is_type() => return ArgumentRole::Value,
                            Some(_) => {}
                        }
                    }
                    self.checker.resolved_type_name(span, symbol)
                }
                ast::Expr::Parentheses(inner) => return self.expression_type(inner, required),
                ast::Expr::Tuple(parts) => {
                    let mut fields = Vec::with_capacity(parts.len());
                    let mut unknown = Vec::new();
                    for part in tree.children.lists.items(parts) {
                        match self.expression_type(part, required) {
                            ArgumentRole::Value => return ArgumentRole::Value,
                            ArgumentRole::Unresolved => unknown.push(part),
                            ArgumentRole::Type(ty) => {
                                fields.push(self.checker.value_type_at(ty, tree.exprs.span(part)));
                            }
                        }
                    }
                    if !unknown.is_empty() {
                        if fields.is_empty() {
                            return ArgumentRole::Unresolved;
                        }
                        for part in unknown {
                            self.expression_type(part, true);
                        }
                        return ArgumentRole::Type(TypeId::INVALID);
                    }
                    tuples::tuple_type(self.checker, fields.into(), span)
                }
                ast::Expr::Reference { mutable, value } => {
                    let target = tree.exprs.span(value);
                    let named = tree.unparenthesized(value);
                    if let ast::Expr::Name { .. } = tree.exprs[named]
                        && let Some(view) =
                            self.checker
                                .text_view(mutable, tree.exprs.span(named), span)
                    {
                        return ArgumentRole::Type(view);
                    }
                    match self.expression_type(value, required) {
                        ArgumentRole::Type(ty) => self.checker.reference_to(mutable, ty, target),
                        other => return other,
                    }
                }
                ast::Expr::Index { value, index }
                    if let ast::Expr::Name { .. } = tree.exprs[value]
                        && tree.file.slice(tree.exprs.span(value))
                            == semantic_types::builtin::RANGE =>
                {
                    // A value named `range` can itself be indexed.
                    let name = semantic_types::builtin::RANGE;
                    let required = required
                        || (self.local_binding(name).is_none()
                            && self.checker.resolve_global(name).is_none());
                    let element = match self.expression_type(index, required) {
                        ArgumentRole::Type(ty) => {
                            self.checker.positional_type(ty, tree.exprs.span(index))
                        }
                        other => return other,
                    };
                    let range = self.checker.range_type(element, span);
                    self.checker.record(
                        tree.exprs.span(value),
                        FactKind::Name(Symbol::Builtin(range)),
                    );
                    range
                }
                _ if !required => return ArgumentRole::Value,
                ast::Expr::Invalid => TypeId::INVALID, // the parser reported it
                _ => {
                    let text = tree.file.slice(span);
                    let message = format!("`{text}` is a value, not a type");
                    self.checker.error(diagnostics::NOT_A_TYPE, message, span)
                }
            };
            ArgumentRole::Type(ty)
        })
    }
}

pub(crate) enum ArgumentRole {
    Type(TypeId),
    Value,
    Unresolved,
}

impl Checker<'_, '_> {
    /// The type a type expression of the module's tree stands for, its names
    /// recorded (`record`). A named type stays a name (`Type::Named`) until
    /// its declaration is checked; a value's type is `resolve_value_type`. A
    /// local never names a type
    /// (`ThirBuilder::bind`), so only top-level names are looked up.
    #[deny(
        clippy::wildcard_enum_match_arm,
        clippy::match_wildcard_for_single_variants
    )]
    pub(crate) fn resolve_type(&mut self, ty: Id<ast::Type>) -> TypeId {
        // Types written in types, `& & ... i32`, are a deep recursion.
        source::grow_stack(|| {
            let tree = &self.module().ast;
            let span = tree.types.span(ty);
            let what = match tree.types[ty] {
                ast::Type::Array { length, element } => {
                    return arrays::resolve_array_type(self, length, element, span);
                }
                ast::Type::Enum { .. } => {
                    return enums::resolve_enum_type(self, span);
                }
                ast::Type::Interface { .. } => {
                    return interfaces::resolve_interface_type(self, span);
                }
                ast::Type::Optional(value) => {
                    return optionals::resolve_optional_type(self, value, span);
                }
                ast::Type::Pointer { target } => {
                    return raw_pointers::resolve_pointer_type(self, target, span);
                }
                ast::Type::Struct { .. } => {
                    return structs::resolve_struct_type(self, span);
                }
                ast::Type::Tuple(parts) => {
                    let parts = (tree.children.lists.items(parts))
                        .map(|part| self.resolve_value_type(part))
                        .collect();
                    return tuples::tuple_type(self, parts, span);
                }
                // `self`'s type: the owner of the function being checked, which
                // has one (`check_function`). An owner that is not a struct
                // was reported by `project`'s `module_names`.
                ast::Type::Owner => {
                    let DeclarationCopy {
                        definition,
                        arguments: given,
                    } = self.frame().source;
                    let declaration = self.declaration(definition);
                    let (owner, owner_parameters) = match declaration {
                        ast::Decl::Function(ast::Function {
                            owner: Some(owner),
                            signature,
                            ..
                        }) => (owner, signature.owner_parameters.len()),
                        // An interface's method: `self` is the interface.
                        ast::Decl::Type(_) => {
                            return self.tables.types.named(definition, ConstArguments::NONE);
                        }
                        ast::Decl::Function(_)
                        | ast::Decl::Const { .. }
                        | ast::Decl::Alias(_)
                        | ast::Decl::Distinct(_) => {
                            unreachable!("only a type's function and an interface name `self`")
                        }
                    };
                    let Some(owner) = self.owner_named(owner.text(&tree.file)) else {
                        return TypeId::INVALID;
                    };
                    if owner_parameters == 0 {
                        return self.named_type(owner, span);
                    }
                    // `Box<T>` in `fn Box<T>::name`: its arguments are
                    // what the copy is given for the owner's parameters,
                    // which come first (`copy_parameters`).
                    let given = self.tables.types.arguments(given)[..owner_parameters].to_vec();
                    let arguments = self.tables.types.const_arguments(&given);
                    return self.tables.types.named(owner, arguments);
                }
                ast::Type::Name => return self.named_type_at(span),
                ast::Type::Invalid => return TypeId::INVALID, // the parser reported it
                ast::Type::Type => {
                    let message = "`type` can only mark a type argument, as in `fn F<T>(T: type)`";
                    return self.error(diagnostics::INVALID_TYPE, message, span);
                }
                // `module::Box<i32>`: what the last name, given its type
                // arguments, names.
                ast::Type::Path(_) => {
                    let Some((symbol, _, arguments)) = self.resolve_path(ty) else {
                        return TypeId::INVALID; // reported
                    };
                    return self.path_type(ty, symbol, arguments);
                }
                ast::Type::Generic { name, arguments } => {
                    let Some(symbol) = self.resolve_global(name.text(&tree.file)) else {
                        return self.named_type_at(name.span); // reports it
                    };
                    self.record(name.span, FactKind::Name(symbol));
                    return self.type_named_by(symbol, name.span, arguments, span);
                }
                ast::Type::Bracketed { name, inner } => {
                    let written = tree.file.slice(name.span);
                    if written != semantic_types::builtin::RANGE {
                        let message = format!("`{written}` takes no type in brackets");
                        return self.error(diagnostics::INVALID_TYPE, message, span);
                    }
                    let element = self.resolve_value_type(inner);
                    let range = self.range_type(element, span);
                    self.record(name.span, FactKind::Name(Symbol::Builtin(range)));
                    return range;
                }
                ast::Type::Reference { mutable, target } => {
                    if let ast::Type::Name = tree.types[target]
                        && let Some(view) = self.text_view(mutable, tree.types.span(target), span)
                    {
                        return view;
                    }
                    let resolved = self.resolve_type(target);
                    return self.reference_to(mutable, resolved, tree.types.span(target));
                }
                ast::Type::Slice { mutable, element }
                | ast::Type::Variadic { mutable, element } => {
                    let element = self.resolve_value_type(element);
                    return match self.element_type(element) {
                        Some(element) => self.tables.types.intern(Type::Slice { mutable, element }),
                        None => TypeId::INVALID,
                    };
                }
                ast::Type::Function(_) => "function types",
            };
            self.not_supported(span, what)
        })
    }
}
