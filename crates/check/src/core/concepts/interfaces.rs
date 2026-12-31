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

use crate::Checker;

// shortcut: an interface copy needs its own method signatures and a type
// that retains its arguments. Until then a reference may only name it.
const GENERIC_INTERFACES: &str = "generic interface types";

impl Checker<'_, '_> {
    /// `i.Take()` cannot consume `self` through `i: &I`. A rejected sibling can
    /// leave a method's receiver known even though the interface has no layout.
    pub fn moves_borrowed_interface(&mut self, receiver: TypeId, slot: usize) -> Option<bool> {
        let Type::InterfaceReference { interface, .. } = self.tables.types[receiver] else {
            return Some(false);
        };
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
        (parameter != TypeId::INVALID).then(|| self.tables.types[parameter].borrows().is_none())
    }

    /// Calls and conversions need the checked methods even if the interface
    /// was only named behind a reference.
    pub(crate) fn interface_methods(
        &mut self,
        interface: TypeId,
        span: Span,
    ) -> Option<(DefId, &[InterfaceMethod])> {
        let ty = &self.tables.types[interface];
        let definition = ty.definition().expect("an interface has a declaration");
        if ty.arguments() != ConstArguments::NONE {
            self.not_supported(span, GENERIC_INTERFACES);
            return None;
        }
        let checked = self.declared_type(definition, span);
        if checked == TypeId::INVALID {
            return None;
        }
        let Type::Interface { methods, .. } = &self.tables.types[checked] else {
            unreachable!("a checked interface is `Type::Interface`")
        };
        Some((definition, methods))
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
        let kind = &functions::FunctionKind::INTERFACE_METHOD;
        let call_type = checker
            .signature_type(method.name, method.signature, true, kind)
            .call_type();
        let signature = checker.tables.types.method_signature(interface, call_type);
        if !unique || signature.is_err() {
            ty = TypeId::INVALID;
        }
        match signature {
            Ok(method) if recovery.is_empty() => methods.push(method),
            other => recovery.push(other),
        }
    }
    if ty != TypeId::INVALID && !checker.frame().is_generic_declaration() {
        checker
            .tables
            .types
            .define_interface(ty, methods.into_boxed_slice());
        return Declaration::Type(ty);
    }

    // Only a failed signature and its successors need the recovery list.
    let receivers = methods
        .into_iter()
        .map(Ok)
        .chain(recovery)
        .enumerate()
        .map(|(slot, signature)| {
            match signature {
                Ok(method) => return checker.tables.types.method_receiver(method),
                Err(receiver) if receiver != TypeId::INVALID => return receiver,
                Err(_) => {}
            }
            // `fn Take<T>(self)` fails before checking even its first parameter.
            let method = tree.interface_method(declared, slot);
            tree.self_parameter(&method.signature)
                .map_or(TypeId::INVALID, |first| {
                    checker.resolve_value_type(first.ty)
                })
        })
        .collect();
    Declaration::InterfaceReceivers { ty, receivers }
}
