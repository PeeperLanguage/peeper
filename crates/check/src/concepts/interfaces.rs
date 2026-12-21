//! Interfaces: checking `iface { fn name(&self) -> Result, ... }`
//! declarations. The checker gives a `Type::Interface`, so the phases after
//! it know nothing of this file. Interface references, owned interfaces and
//! the conversion of a struct to an interface read that checked type
//! wherever they are checked.

use crate::functions;
use ids::ConstArguments;
use ids::DefId;
use model::semantic_types;
use source::Span;
use tree::ast;

use crate::Checker;

// shortcut: an interface copy needs its own method signatures and a type
// that retains its arguments. Until then a reference may only name it.
const GENERIC_INTERFACES: &str = "generic interface types";

impl Checker<'_, '_> {
    /// Calls and conversions need the checked methods even if the interface
    /// was only named behind a reference.
    pub(crate) fn interface_methods(
        &mut self,
        interface: semantic_types::TypeId,
        span: Span,
    ) -> Option<(DefId, &[semantic_types::TypeId])> {
        let ty = &self.tables.types[interface];
        let definition = ty.definition().expect("an interface has a declaration");
        if ty.arguments() != ConstArguments::NONE {
            self.not_supported(span, GENERIC_INTERFACES);
            return None;
        }
        let checked = self.declared_type(definition, span);
        if checked == semantic_types::TypeId::INVALID {
            return None;
        }
        let semantic_types::Type::Interface { methods, .. } = &self.tables.types[checked] else {
            unreachable!("a checked interface is `Type::Interface`")
        };
        Some((definition, methods))
    }
}

/// The type an interface type written at `span` names: none yet, as only a
/// declared interface is checked.
pub(crate) fn resolve_interface_type(
    checker: &mut Checker<'_, '_>,
    span: Span,
) -> semantic_types::TypeId {
    checker.not_supported(span, "interface types")
}

/// The type the module's interface declaration `definition` declares:
/// each method's function type, whose `self` is a reference to the
/// interface (`Type::InterfaceReference`), or the interface taken whole.
/// Invalid when a method has an error or is declared twice, as a struct
/// is when a field has an error.
pub(crate) fn declare_interface_type(
    checker: &mut Checker<'_, '_>,
    definition: DefId,
) -> semantic_types::TypeId {
    let tree = &checker.module().ast;
    let &ast::Decl::Type(written) = checker.declaration(definition) else {
        unreachable!("an interface is a type declaration")
    };
    if !checker.frame().is_original() {
        return checker.not_supported(written.name.span, GENERIC_INTERFACES);
    }
    // A table kept from an earlier compile holds it defined (`undefine`).
    let named = checker.declared_name(definition);
    checker.tables.types.undefine(named);
    let ast::Type::Interface { methods: declared } = tree.types[written.ty] else {
        unreachable!("`{definition:?}` declares an interface")
    };
    let mut methods = Vec::with_capacity(declared.len());
    let mut repeated = false;
    for (index, member) in tree.children.lists.items(declared).enumerate() {
        // The parser puts only functions in one.
        let ast::Decl::Function(method) = &tree.decls[member] else {
            unreachable!("an interface holds functions")
        };
        repeated |= !checker.declare_member(definition, index);
        let kind = &functions::FunctionKind::INTERFACE_METHOD;
        methods.push(
            checker
                .signature_type(method.name, method.signature, true, kind)
                .call_type(),
        );
    }
    let types = &checker.tables.types;
    if repeated || methods.iter().any(|&method| types.signature_failed(method)) {
        return semantic_types::TypeId::INVALID;
    }
    checker.tables.types.define_interface(named, methods.into());
    named
}
