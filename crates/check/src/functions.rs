//! Functions: a function's type from its signature, what its declaration
//! may hold, calls and built-in functions. A method is a function with an owner.

pub(crate) mod builtin;
pub(crate) mod calls;
pub(crate) mod missing_arguments;

use arena::Id;
use diagnostics::Diagnostic;
use ids::DefId;
use model::editor_facts;
use model::entries::Runs;
use model::layout;
use model::semantic_types;
use model::semantic_types::TypeId;
use model::thir;
use source::Span;
use tree::ast;

use crate::Checker;
use crate::generics;

/// A failed constraint leaves types for the body but invalidates every call.
#[derive(Clone, Copy)]
pub(crate) enum Signature {
    Checked(TypeId),
    FailedConstraint(TypeId),
    Invalid,
}

impl Signature {
    pub(crate) fn call_type(self) -> TypeId {
        match self {
            Signature::Checked(ty) => ty,
            Signature::FailedConstraint(_) | Signature::Invalid => TypeId::INVALID,
        }
    }
}

/// What a function's declaration may hold, from who gives its code: its
/// body, C, the compiler or each type that implements its interface. Each
/// rule reads it (`Checker::signature_type`, and `Checker::check_function`
/// for the body).
pub(crate) struct FunctionKind {
    /// How a message names such a function.
    pub name: &'static str,
    /// Who gives its code, as a message says it.
    pub coded_by: &'static str,
    pub has_body: bool,
    /// Whether it may take type or `const` parameters, which make a copy
    /// for each call.
    pub has_copies: bool,
    pub takes_variadic: bool,
    pub takes_self_first: bool,
    /// Whether its parameters and result must be C types.
    pub c_types: bool,
}

impl FunctionKind {
    pub(crate) const BODY: FunctionKind = FunctionKind {
        name: "a function",
        coded_by: "its body",
        has_body: true,
        has_copies: true,
        takes_variadic: true,
        takes_self_first: false,
        c_types: false,
    };
    pub(crate) const C: FunctionKind = FunctionKind {
        name: "an `extern` function",
        coded_by: "C",
        has_body: false,
        has_copies: false,
        takes_variadic: false,
        takes_self_first: false,
        c_types: true,
    };
    pub(crate) const COMPILER: FunctionKind = FunctionKind {
        name: "a `#[builtin]` function",
        coded_by: "the compiler",
        has_body: false,
        has_copies: true,
        takes_variadic: true,
        takes_self_first: false,
        c_types: false,
    };
    pub(crate) const INTERFACE_METHOD: FunctionKind = FunctionKind {
        name: "an interface method",
        coded_by: "each type that implements it",
        has_body: false,
        has_copies: false,
        takes_variadic: true,
        takes_self_first: true,
        c_types: false,
    };
}

impl Checker<'_, '_> {
    /// The type of the module's function or method `definition`. Checking
    /// a closed signature without making a copy does not ask its `where`.
    pub(crate) fn check_function(&mut self, definition: DefId) -> Signature {
        let tree = &self.module().ast;
        let &ast::Function {
            owner,
            name,
            signature,
            body,
            ..
        } = self.function_declaration(definition);
        // The type the function belongs to; `fn Box<T>::name` names each of
        // its parameters.
        if let Some(written) = owner
            && let Some(owner) = self.owner_named(written.text(&tree.file))
        {
            let symbol = thir::Symbol::Type(owner);
            self.record(written.span, editor_facts::FactKind::Name(symbol));
            let count = model::program::entry(self.modules, owner)
                .copy_parameters
                .len();
            let given = signature.owner_parameters.len();
            if given != count {
                let name = written.text(&tree.file);
                self.report_type_argument_count(name, count, given, written.span);
                return Signature::Invalid;
            }
        }
        let runs = &model::program::entry(self.modules, definition)
            .function()
            .runs;
        if let Runs::C { symbol: Err(span) } = *runs {
            let message = "write `#[extern(\"name\")]` once, with the C function's name";
            self.error(diagnostics::INVALID_DECLARATION, message, span);
        }
        let builtin = *runs == Runs::Builtin;
        let kind = match runs {
            Runs::C { .. } => &FunctionKind::C,
            Runs::Builtin => &FunctionKind::COMPILER,
            Runs::Body | Runs::Nothing => &FunctionKind::BODY,
        };
        let checked = self.signature_type(name, signature, owner.is_some(), kind);
        let Signature::Checked(ty) = checked else {
            return checked;
        };
        if builtin && !self.is_builtin_declared(definition, ty) {
            return Signature::Invalid; // reported
        }
        if kind.has_body != body.is_some() {
            let message = if kind.has_body {
                "a function needs a body, or `#[extern(\"name\")]` when C defines it".to_owned()
            } else {
                format!(
                    "{} has no body: {} gives its code",
                    kind.name, kind.coded_by
                )
            };
            self.error(diagnostics::INVALID_DECLARATION, message, name.span);
            return Signature::Invalid;
        }
        // Reported above; invalid, so no call of it is lowered.
        if let Runs::C { symbol: Err(_) } = runs {
            return Signature::Invalid;
        }
        checked
    }

    /// Whether the `#[builtin]` function `definition`, of the type `ty`, is
    /// one the compiler has, declared as the compiler answers it: in the
    /// prelude, taking one type and giving the fact's type. Reports it when
    /// not.
    fn is_builtin_declared(&mut self, definition: DefId, ty: semantic_types::TypeId) -> bool {
        let tree = &self.module().ast;
        let &ast::Function {
            name, signature, ..
        } = self.function_declaration(definition);
        let text = name.text(&tree.file);
        let message = match builtin::type_fact(text) {
            // A module with no prelude is one, as a test's is.
            _ if self.prelude(self.current_module()).is_some() => {
                "only the `core` library's prelude declares a `#[builtin]` function".to_owned()
            }
            None => format!("the compiler has no built-in function `{text}`"),
            Some(fact) => {
                let (gives, written) = match fact {
                    builtin::TypeFact::Signed
                    | builtin::TypeFact::IsInteger
                    | builtin::TypeFact::IsFloat
                    | builtin::TypeFact::IsText
                    | builtin::TypeFact::IsBool
                    | builtin::TypeFact::IsPointer => (semantic_types::TypeId::BOOL, "bool"),
                    builtin::TypeFact::Size
                    | builtin::TypeFact::Align
                    | builtin::TypeFact::Bits => (self.tables.types.usize, "usize"),
                };
                let mut parameters = (tree.children.lists.items(signature.parameters))
                    .map(|parameter| tree.children.params[parameter]);
                let takes_a_type = matches!(
                    (parameters.next(), parameters.next()),
                    (Some(parameter), None) if tree.is_type_parameter(parameter)
                );
                let result = match &self.tables.types[ty] {
                    semantic_types::Type::Function { result, .. } => *result,
                    _ => unreachable!("a function's type is a function type"),
                };
                if takes_a_type && signature.type_parameter_count() == 1 && result == gives {
                    return true;
                }
                format!("the compiler's `{text}` is `fn {text}<T>(T: type) -> {written}`")
            }
        };
        self.error(diagnostics::INVALID_DECLARATION, message, name.span);
        false
    }

    /// The function type `signature` of the module's tree declares, for the
    /// function `name`, of a type's function or an interface's method when
    /// `has_owner` (only these take `self`), of the kind `kind`.
    /// Invalid when the signature is reported; a parameter or result whose
    /// type is reported is invalid inside it. The signature holds every
    /// value parameter's type in written order, including `const` values.
    /// A `T: type` marker has no value slot.
    pub(crate) fn signature_type(
        &mut self,
        name: ast::Ident,
        signature: ast::Signature,
        has_owner: bool,
        kind: &FunctionKind,
    ) -> Signature {
        let tree = &self.module().ast;
        let first = tree.children.lists.items(signature.parameters).next();
        if kind.takes_self_first
            && !first.is_some_and(|first| tree.is_self(tree.children.params[first]))
        {
            let (what, text) = (kind.name, name.text(&tree.file));
            let message = format!("{what} takes `self` first: `fn {text}(&self)`");
            self.error(diagnostics::INVALID_DECLARATION, message, name.span);
            return Signature::Invalid;
        }
        if !kind.has_copies
            && let Some(span) = generics::first_copy_parameter(tree, signature)
        {
            let message = format!(
                "{} takes no type or `const` parameter: {} gives one function for every call",
                kind.name, kind.coded_by
            );
            self.error(diagnostics::INVALID_DECLARATION, message, span);
            return Signature::Invalid;
        }
        // Only the owner and function angle lists declare types.
        let type_names: Vec<Span> = (model::program::copy_parameters(tree, signature))
            .take(signature.type_parameter_count())
            .flatten()
            .collect();
        for (place, &again) in type_names.iter().enumerate() {
            let name = tree.file.slice(again);
            let mut earlier = type_names[..place].iter();
            if let Some(&first) = earlier.find(|&&first| tree.file.slice(first) == name) {
                let owner = self.current_declaration();
                self.report(Diagnostic::redeclared(
                    owner, name, "function", again, first,
                ));
                return Signature::Invalid;
            }
        }
        if self.report_type_named_parameters(&type_names) {
            return Signature::Invalid;
        }
        let tree = &self.module().ast;
        let mut parameters = Vec::with_capacity(signature.parameters.len());
        let mut variadic = false;
        for (position, id) in tree.children.lists.items(signature.parameters).enumerate() {
            let parameter = tree.children.params[id];
            if let Some(default) = parameter.default {
                self.not_supported(tree.exprs.span(default), "default parameters");
                return Signature::Invalid;
            }
            let span = tree.types.span(parameter.ty);
            if tree.is_type_parameter(parameter) {
                let Some(name) = parameter.name else {
                    let message = "a type argument must name a type parameter of this function";
                    self.error(diagnostics::INVALID_DECLARATION, message, span);
                    return Signature::Invalid;
                };
                if parameter.constant || parameter.mutable {
                    let text = name.text(&tree.file);
                    let message = format!("write `{text}: type` without `const` or `mut`");
                    self.error(
                        diagnostics::INVALID_DECLARATION,
                        message,
                        tree.children.params.span(id),
                    );
                    return Signature::Invalid;
                }
                let entry =
                    model::program::entry(self.modules, self.current_declaration()).function();
                if entry.type_parameter_at(position).is_none() {
                    let text = name.text(&tree.file);
                    let own = &type_names[entry.owner_parameters..];
                    let message = if own.iter().any(|&span| tree.file.slice(span) == text) {
                        format!("`{text}: type` repeats a type argument")
                    } else {
                        format!("`{text}: type` must name a type parameter of this function")
                    };
                    self.error(diagnostics::INVALID_DECLARATION, message, name.span);
                    return Signature::Invalid;
                }
                self.named_type_at(name.span);
                continue;
            }
            let is_variadic = matches!(tree.types[parameter.ty], ast::Type::Variadic { .. });
            if parameter.constant {
                if parameter.mutable || is_variadic {
                    let message = "a `const` parameter is one value known when compiling, so it takes no `mut` or `...`";
                    self.error(diagnostics::INVALID_DECLARATION, message, span);
                    return Signature::Invalid;
                }
                parameters.push(self.resolve_value_type(parameter.ty));
                continue;
            }
            if is_variadic && !kind.takes_variadic {
                let message = format!("{} cannot have a `...` parameter", kind.name);
                self.error(diagnostics::INVALID_DECLARATION, message, span);
                return Signature::Invalid;
            }
            if is_variadic && position + 1 != signature.parameters.len() {
                let message = "a `...` parameter must be the last one";
                self.error(diagnostics::INVALID_DECLARATION, message, span);
                return Signature::Invalid;
            }
            if tree.is_self(parameter) {
                let message = match (position, has_owner) {
                    (0, true) => None,
                    (0, false) => {
                        Some("only a type's function takes `self`: `fn Point::name(&self)`")
                    }
                    _ => Some("`self` must be the first parameter"),
                };
                if let Some(message) = message {
                    self.error(diagnostics::INVALID_DECLARATION, message, span);
                    return Signature::Invalid;
                }
            }
            variadic |= is_variadic;
            let ty = self.resolve_signature_type(parameter.ty, kind.c_types);
            if let Some(name) = parameter.name {
                let fact = editor_facts::FactKind::Parameter {
                    ty,
                    mutable: parameter.mutable,
                };
                self.record(name.span, fact);
            }
            parameters.push(ty);
        }
        let result = signature
            .result
            .map_or(semantic_types::TypeId::VOID, |result| {
                self.resolve_signature_type(result, kind.c_types)
            });
        let Some(origins) = self.result_origins(&signature, &parameters, result, kind) else {
            return Signature::Invalid;
        };
        let constraints_hold = self.constraints_hold(signature, &parameters);
        let ty = self.tables.types.intern(semantic_types::Type::Function {
            parameters: parameters.into(),
            result,
            origins,
            variadic,
        });
        if constraints_hold {
            Signature::Checked(ty)
        } else if kind.has_body {
            Signature::FailedConstraint(ty)
        } else {
            Signature::Invalid
        }
    }

    /// The positions of the parameters a `result` of `signature` holding
    /// references may point into, in order: those `in` names, else every
    /// parameter that holds one (every `&mut` one for a `&mut` result). With
    /// none, what it points to is a constant's data, which each body is
    /// checked for; C's is not. `None` when an error was reported.
    fn result_origins(
        &mut self,
        signature: &ast::Signature,
        parameters: &[semantic_types::TypeId],
        result: semantic_types::TypeId,
        kind: &FunctionKind,
    ) -> Option<Box<[u32]>> {
        let tree = &self.module().ast;
        let file = &tree.file;
        let mut names = tree.children.lists.items(signature.origins);
        // An invalid result type was already reported.
        if result == semantic_types::TypeId::INVALID {
            return Some(Box::default());
        }
        // Whether an open type holds references, each copy decides, and
        // checks its `in` again; here an `in` is checked only as names.
        let copies_decide = self.tables.types.is_open(result) && !signature.origins.is_empty();
        if self.tables.types.holds_loans(result).is_none() && !copies_decide {
            if let Some(origin) = names.next() {
                let span = tree.children.names.span(origin);
                self.error(
                    diagnostics::INVALID_RETURN,
                    "`in` needs a reference or slice result",
                    span,
                );
                return None;
            }
            return Some(Box::default());
        }
        // Match every value to its type before numbering the runtime arguments.
        let runtime = || {
            tree.children
                .lists
                .items(signature.parameters)
                .map(|parameter| tree.children.params[parameter])
                .filter(|&parameter| !tree.is_type_parameter(parameter))
                .zip(parameters.iter().copied())
                .filter(|(parameter, _)| !parameter.constant)
                .enumerate()
        };
        let mutable = self.tables.types[result].borrows() == Some(true);
        let mut origins: Vec<u32> = Vec::new();
        for origin in names {
            let span = tree.children.names.span(origin);
            let name = file.slice(span);
            let source = runtime().find(|(_, (parameter, _))| {
                parameter
                    .name
                    .is_some_and(|written| written.text(file) == name)
            });
            let error = match source {
                None => Some((
                    diagnostics::UNDEFINED_NAME,
                    format!("`{name}` is not a parameter"),
                )),
                Some((_, (_, semantic_types::TypeId::INVALID))) => None,
                // `Some(whether it can lend mutably)` for a parameter that lends.
                Some((position, (_, ty))) => match self.tables.types.holds_loans(ty) {
                    None if self.tables.types.is_open(ty) => {
                        origins.push(position as u32);
                        None
                    }
                    None => Some((
                        diagnostics::INVALID_RETURN,
                        format!(
                            "`{name}` is not a reference or a slice, so a result cannot borrow from it"
                        ),
                    )),
                    Some(false) if mutable => Some((
                        diagnostics::INVALID_RETURN,
                        if self.tables.types[ty].borrows().is_some() {
                            format!("a `&mut` result cannot borrow from shared reference `{name}`")
                        } else {
                            format!(
                                "a `&mut` result cannot borrow from `{name}`, which holds only shared references"
                            )
                        },
                    )),
                    Some(_) if origins.contains(&(position as u32)) => Some((
                        diagnostics::INVALID_RETURN,
                        format!("`{name}` is named twice in `in`"),
                    )),
                    Some(_) => {
                        origins.push(position as u32);
                        None
                    }
                },
            };
            if let Some((code, message)) = error {
                self.error(code, message, span);
                return None;
            }
        }
        if signature.origins.is_empty() {
            origins = runtime()
                .filter_map(|(position, (_, ty))| {
                    self.tables
                        .types
                        .holds_loans(ty)
                        .is_some_and(|source| source || !mutable)
                        .then_some(position as u32)
                })
                .collect();
            if origins.is_empty() && (mutable || kind.c_types) {
                let what = if mutable {
                    "`&mut` reference or slice"
                } else {
                    "reference or slice"
                };
                let message = format!("a {what} result needs a {what} parameter to borrow from");
                let result = signature.result.expect("a reference result is written");
                self.error(
                    diagnostics::INVALID_RETURN,
                    message,
                    tree.types.span(result),
                );
                return None;
            }
        }
        origins.sort_unstable();
        Some(origins.into())
    }

    /// The type of a parameter or result written `ty`, which must be a C
    /// type when `c_types` (`FunctionKind::c_types`).
    fn resolve_signature_type(
        &mut self,
        ty: Id<ast::Type>,
        c_types: bool,
    ) -> semantic_types::TypeId {
        let resolved = self.resolve_value_type(ty);
        if !c_types {
            return resolved;
        }
        let span = self.module().ast.types.span(ty);
        match self.tables.types[resolved] {
            // C could keep what the target holds, which no loan would follow.
            semantic_types::Type::Reference { target, .. }
                if self.tables.types.holds_loans(target).is_some() =>
            {
                let what = self.loan_holder_text(&self.tables.types[target]);
                self.not_supported(span, &format!("references to {what} in `extern` functions"))
            }
            semantic_types::Type::Integer(integer)
                if integer.bits > self.tables.types.target.widest_c_integer() =>
            {
                let (target, widest) = (
                    self.tables.types.target.name,
                    self.tables.types.target.widest_c_integer(),
                );
                let message = format!(
                    "C has no `{integer}` on {target}, whose integers have at most {widest} bits"
                );
                self.error(diagnostics::INVALID_TYPE, message, span)
            }
            semantic_types::Type::Invalid | semantic_types::Type::Void => resolved,
            // What passes to C in one register, `c_abi` says how, on each
            // machine. shortcut: structs and arrays need C's per-machine
            // rules for aggregates; pass them when those are written.
            _ if matches!(
                self.tables.types.representation(resolved),
                Some(layout::Representation::Register(_))
            ) =>
            {
                resolved
            }
            _ => {
                let text = self.type_text(resolved);
                let what = format!("`{text}` parameters and results of `extern` functions");
                self.not_supported(span, &what)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use ids::DefId;
    use model::semantic_types;

    use crate::testing;

    /// The type of every function and type declaration of `text`, as type
    /// text, and the diagnostics.
    fn declared_types(text: &str) -> (Vec<String>, Vec<testing::Reported>) {
        let (found, types, reported) = testing::with_checker(text, |checker, main| {
            let declarations = &checker.modules[main.index()].declarations;
            let found: Vec<semantic_types::TypeId> = (declarations.in_order())
                .map(|(slot, entry)| {
                    let definition = DefId {
                        module: main,
                        index: slot,
                    };
                    // As a compile asks, so a use does not report it again.
                    checker.declared_type(definition, entry.name.span)
                })
                .collect();
            found
        });
        let text_of = |ty: semantic_types::TypeId| match &types[ty] {
            semantic_types::Type::Function {
                parameters, result, ..
            } => format!("fn{parameters:?} -> {result:?}"),
            other => format!("{other:?}"),
        };
        (found.into_iter().map(text_of).collect(), reported)
    }

    #[test]
    fn a_missing_argument_does_not_hide_a_rejected_branch() {
        for (choice, rejected) in [
            ("if b { none } else { 1 }", "none"),
            ("if b { 1 } else { none }", "none"),
            ("if b { 1.0 } else { none }", "none"),
            ("if b { [true] } else { none }", "none"),
            ("match b { true => none, false => 1 }", "none"),
            ("if b { 1.5 } else { 1 }", "1.5"),
            ("match b { true => 1, false => 1.5 }", "1.5"),
        ] {
            let (_, errors) = testing::bodies(&format!(
                "fn take(a: u8, b: u16) {{}} fn f(b: bool) {{ take({choice}); }}"
            ));
            assert_eq!(errors.len(), 2, "{choice}: {errors:?}");
            assert!(errors.iter().any(|(code, _, _)| *code == "T0006"));
            assert!(
                errors
                    .iter()
                    .any(|(code, _, at)| *code == "T0001" && at == rejected),
                "{choice}: {errors:?}"
            );
        }
    }

    #[test]
    fn a_call_keeps_its_scope_until_the_missing_argument_is_known() {
        let (_, errors) = testing::bodies(
            "fn read(n: i32) -> i32 { return n; }
             fn take(const a: i32, b: i32, flag: bool) {}
             fn f(opt: ?i32, p: *i32, q: *i32) -> i32 {
                 take(read(opt orelse return true), 1);
                 take(unsafe (p.* |> read()));
                 take(q.* |> read());
                 return 0;
             }",
        );
        assert_eq!(errors.len(), 5, "{errors:?}");
        let independent: Vec<_> = errors
            .iter()
            .filter(|(code, _, _)| *code != "T0006")
            .map(|(code, _, at)| (*code, at.as_str()))
            .collect();
        assert_eq!(independent, [("T0016", "return true"), ("T0045", "q")]);
    }

    #[test]
    fn a_missing_value_does_not_also_mismatch_the_parameter_type() {
        let (_, errors) = testing::bodies(
            "fn nothing() {}
             fn take(const a: i32, b: i32) {}
             fn f() { take(nothing()); }",
        );
        assert_eq!(errors.len(), 2, "{errors:?}");
        assert!(errors.iter().any(|(code, _, _)| *code == "T0006"));
        assert!(
            errors
                .iter()
                .any(|(code, _, at)| *code == "T0004" && at == "nothing()")
        );
    }

    #[test]
    fn function_types() {
        let (found, reported) = declared_types(
            "fn add(a: i32, b: i32) -> i32 { return a; }\nfn main() {}\nfn take(s: &cstr) {}\n",
        );
        assert!(reported.is_empty(), "{reported:?}");
        let i32 = format!("{:?}", semantic_types::TypeId::I32);
        let void = format!("{:?}", semantic_types::TypeId::VOID);
        assert_eq!(found[0], format!("fn[{i32}, {i32}] -> {i32}"));
        assert_eq!(found[1], format!("fn[] -> {void}"));
        assert_eq!(
            found[2],
            format!("fn[{:?}] -> {void}", semantic_types::TypeId::CSTR)
        );
    }

    /// An `extern` function is C's, so it has no body here, and any other
    /// function has one.
    #[test]
    fn only_an_extern_function_has_no_body() {
        let (found, reported) =
            declared_types("#[extern(\"f\")]\nfn f(a: i8) -> i8 { return a; }\nfn g();\n");
        let invalid = format!("{:?}", semantic_types::Type::Invalid);
        assert_eq!(found, [invalid.clone(), invalid]);
        let body = "a function needs a body, or `#[extern(\"name\")]` when C defines it";
        let extern_body = "an `extern` function has no body: C gives its code";
        assert_eq!(
            reported,
            testing::reported(&[("P0005", extern_body, "f"), ("P0005", body, "g")])
        );
    }
}
