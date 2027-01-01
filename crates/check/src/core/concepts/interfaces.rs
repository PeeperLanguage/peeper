//! Interfaces: checking `iface { fn name(&self) -> Result, ... }`
//! declarations. The checker gives a `Type::Interface`, so the phases after
//! it know nothing of this file. Interface references, owned interfaces and
//! the conversion of a struct to an interface read that checked type
//! wherever they are checked.

use crate::core::functions;
use crate::core::results::Declaration;
use ids::{ConstArguments, DefId};
use model::semantic_types::{InterfaceMethod, Type, TypeId};
use source::Span;
use tree::ast;

use crate::{Checker, Receiver};

// shortcut: an interface copy needs its own method signatures and a type
// that retains its arguments. Until then a reference may only name it.
const GENERIC_INTERFACES: &str = "generic interface types";

impl Checker<'_, '_> {
    /// `i.Take()` cannot consume `self` through `i: &I`.
    pub(crate) fn moves_borrowed_interface(
        &self,
        receiver: TypeId,
        method: InterfaceMethod,
    ) -> bool {
        let types = &self.tables.types;
        matches!(types[receiver], Type::InterfaceReference { .. })
            && types[types.method_receiver(method)].borrows().is_none()
    }

    /// A valid method can still require more access than this place supplies.
    pub fn can_call_interface_method(&mut self, receiver: Receiver, slot: usize) -> bool {
        self.interface_receiver(receiver.field_owner, slot)
            .is_some_and(|parameter| {
                receiver.permits(&self.tables.types, receiver.field_owner, parameter)
            })
    }

    /// A failed sibling can leave a usable receiver even without a layout.
    pub(in crate::core) fn interface_receiver(
        &mut self,
        interface: TypeId,
        slot: usize,
    ) -> Option<TypeId> {
        // An imported interface can be named behind a reference without
        // checking its declaration until someone asks about a method.
        if let Type::Named { definition, .. } = self.tables.types[interface] {
            self.check_declaration(definition);
        }
        let parameter = match &self.tables.types[interface] {
            Type::Interface { methods, .. } => self.tables.types.method_receiver(methods[slot]),
            Type::Named { definition, .. } => {
                let checks = &self.tables.module_checks[definition.module.index()];
                let Declaration::InterfaceReceivers { receivers, .. } =
                    checks.declarations[definition.index as usize].as_ref()?
                else {
                    return None;
                };
                receivers[slot]
            }
            _ => return None,
        };
        (parameter != TypeId::INVALID).then_some(parameter)
    }

    /// Calls and conversions need the checked methods even if the interface
    /// was only named behind a reference.
    pub(crate) fn checked_interface(
        &mut self,
        interface: TypeId,
        span: Span,
    ) -> Option<(DefId, TypeId)> {
        let ty = &self.tables.types[interface];
        let definition = ty.definition().expect("an interface has a declaration");
        if ty.arguments() != ConstArguments::NONE {
            self.not_supported(span, GENERIC_INTERFACES);
            return None;
        }
        let checked = self.declared_type(definition, span);
        (checked != TypeId::INVALID).then_some((definition, checked))
    }

    pub(crate) fn interface_methods(&self, checked: TypeId) -> &[InterfaceMethod] {
        let Type::Interface { methods, .. } = &self.tables.types[checked] else {
            unreachable!("a checked interface is `Type::Interface`")
        };
        methods
    }
}

/// The type an interface type written at `span` names: none yet, as only a
/// declared interface is checked.
pub(crate) fn resolve_interface_type(checker: &mut Checker<'_, '_>, span: Span) -> TypeId {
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
) -> Declaration {
    let tree = &checker.module().ast;
    let &ast::Decl::Type(written) = checker.declaration(definition) else {
        unreachable!("an interface is a type declaration")
    };
    if !checker.frame().is_original() {
        return Declaration::Type(checker.not_supported(written.name.span, GENERIC_INTERFACES));
    }
    let interface = checker.tables.types.named(definition, ConstArguments::NONE);
    let mut ty = interface;
    let ast::Type::Interface { methods: declared } = tree.types[written.ty] else {
        unreachable!("`{definition:?}` declares an interface")
    };
    let mut methods = Vec::with_capacity(declared.len());
    let mut recovery = Vec::new();
    for slot in 0..declared.len() {
        let method = tree.interface_method(declared, slot);
        let unique = checker.declare_member(definition, slot);
        match check_method(checker, interface, method) {
            Some(method) if unique && recovery.is_empty() => methods.push(method),
            Some(method) if unique => recovery.push(checker.tables.types.method_receiver(method)),
            _ => {
                ty = TypeId::INVALID;
                recovery.push(TypeId::INVALID);
            }
        }
    }
    if ty != TypeId::INVALID && !checker.frame().is_generic_declaration() {
        checker
            .tables
            .types
            .define_interface(ty, methods.into_boxed_slice());
        return Declaration::Type(ty);
    }

    // Keep the original slots so a rejected method never shifts its siblings.
    let receivers = methods
        .into_iter()
        .map(|method| checker.tables.types.method_receiver(method))
        .chain(recovery)
        .collect();
    Declaration::InterfaceReceivers { ty, receivers }
}

/// In `iface I { fn Take(self) }`, resolving `self` by value would require
/// the very declaration we are building. Only the receiver already has a type.
fn check_method(
    checker: &mut Checker<'_, '_>,
    interface: TypeId,
    method: &ast::Function,
) -> Option<InterfaceMethod> {
    let tree = &checker.module().ast;
    let kind = &functions::FunctionKind::INTERFACE_METHOD;
    let Some(parameter) = tree.self_parameter(&method.signature) else {
        let name = method.name.text(&tree.file);
        let message = format!("{} takes `self` first: `fn {name}(&self)`", kind.name);
        checker.error(diagnostics::INVALID_DECLARATION, message, method.name.span);
        return None;
    };
    let receiver = match tree.types[parameter.ty] {
        ast::Type::Reference { mutable, .. } => checker.reference_type(mutable, interface),
        _ => interface,
    };
    let signature = checker.signature_type(method, kind, Some(receiver));
    checker
        .tables
        .types
        .method_signature(interface, signature.call_type())
}
