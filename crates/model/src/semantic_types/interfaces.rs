//! Interfaces: the type an interface declaration makes, and the
//! implementations of it that interface references carry.

use ids::DeclarationCopy;

use super::{FunctionSignature, ImplementationId, InterfaceMethod, Type, TypeId, Types};
use crate::layout;

impl ImplementationId {
    /// Its place in `Types`'s list, which an interface reference's second
    /// word holds.
    pub fn index(self) -> usize {
        self.0 as usize
    }

    /// The one at place `index`, read back from an interface reference.
    pub fn from_index(index: usize) -> ImplementationId {
        ImplementationId(
            u32::try_from(index).expect("a program has fewer than 2^32 implementations"),
        )
    }
}

impl Types {
    /// The checker verifies the written `self`. The model can prove only
    /// that the first parameter has the interface's receiver type.
    /// On failure keep a known receiver for diagnostics on a partially typed method.
    pub fn method_signature(
        &self,
        interface: TypeId,
        ty: TypeId,
    ) -> Result<InterfaceMethod, TypeId> {
        let Type::Function { parameters, .. } = &self[ty] else {
            return Err(TypeId::INVALID);
        };
        let &receiver = parameters.first().ok_or(TypeId::INVALID)?;
        let owner = match self[receiver] {
            Type::InterfaceReference { interface, .. } => interface,
            _ => receiver,
        };
        if owner != interface
            || !matches!(
                self.written(owner),
                Type::Named {
                    underlying: None,
                    ..
                } | Type::Interface { .. }
            )
        {
            return Err(TypeId::INVALID);
        }
        self.function_signature(ty)
            .map(InterfaceMethod)
            .ok_or(receiver)
    }

    pub fn method_receiver(&self, method: InterfaceMethod) -> TypeId {
        let (parameters, _) = self.parameters_and_result(method.function());
        parameters[0]
    }

    /// Substitute the implementing receiver without losing result origins or variadics.
    pub fn with_receiver(
        &mut self,
        method: InterfaceMethod,
        receiver: TypeId,
    ) -> FunctionSignature {
        assert_ne!(receiver, TypeId::INVALID);
        let mut ty = self[method.function().ty()].clone();
        let Type::Function { parameters, .. } = &mut ty else {
            unreachable!("a method has a function signature")
        };
        parameters[0] = receiver;
        FunctionSignature(self.intern(ty))
    }

    /// Makes the declared name `named` the interface whose methods have the
    /// function types `methods`, under its id, so an `&Shape` written before
    /// the interface was checked, as its own methods' `&self` is, is the
    /// `&Shape` of after.
    pub fn define_interface(&mut self, named: TypeId, methods: Box<[InterfaceMethod]>) {
        let Type::Named { definition, .. } = self.types[named.0 as usize].ty else {
            unreachable!("only a declared name becomes an interface");
        };
        let interface = Type::Interface {
            definition,
            methods,
        };
        let representation = layout::represent(self, &interface);
        self.types[named.0 as usize].ty = interface;
        self.define_declared(named, Box::default(), representation);
    }

    /// The implementation whose functions are `methods`, in its interface's
    /// order, added the first time: a generic type's copy's are copies too
    /// (`fn Box<T>::name`). One kept from compile to compile is not added
    /// again.
    pub fn add_implementation(&mut self, methods: Box<[DeclarationCopy]>) -> ImplementationId {
        ImplementationId::from_index(self.implementations.intern(methods))
    }

    /// The functions of the implementation `id`, in its interface's order.
    pub fn implementation(&self, id: ImplementationId) -> &[DeclarationCopy] {
        &self.implementations.by_id[id.index()]
    }
}
