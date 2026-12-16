//! Enums: the type an enum declaration makes, and its cases' payloads.

use mir::constant;

use super::Type;
use super::TypeId;
use super::Types;
use crate::layout;

impl Types {
    /// Makes the declared name `named` the enum laid out as `variants`
    /// (`layout::variants` of its payloads), under its id, as
    /// `define_struct` does for a struct.
    pub fn define_enum(&mut self, named: TypeId, variants: layout::Representation) {
        let entry = &mut self.types[named.0 as usize];
        let Type::Named {
            definition,
            arguments,
        } = entry.ty
        else {
            unreachable!("only a declared name becomes an enum");
        };
        entry.ty = Type::Enum {
            definition,
            arguments,
        };
        self.lay_out_declared(named, variants);
    }

    /// The payload type of each case of the enum `id`, in case order, `None`
    /// for a case without one; `None` for any other type.
    pub fn payloads(&self, id: TypeId) -> Option<&[Option<TypeId>]> {
        match self.representation(id) {
            Some(layout::Representation::Variants { payloads, .. }) => Some(payloads),
            _ => None,
        }
    }

    /// The parts of `constant`, a value of the type `id` with cases: its tag,
    /// the number of its case, and its payload with the payload's type, when
    /// that case has one.
    pub fn case_constant<'v>(
        &self,
        id: TypeId,
        constant: &'v constant::Value,
    ) -> (
        &'v constant::Value,
        u32,
        Option<(&'v constant::Value, TypeId)>,
    ) {
        let constant::Value::Aggregate(parts) = constant else {
            unreachable!("a constant of a type with cases is its tag and payload")
        };
        let [tag, payload @ ..] = &parts[..] else {
            unreachable!("a constant of a type with cases starts with its tag")
        };
        let constant::Value::Integer(limbs) = tag else {
            unreachable!("a tag is an integer")
        };
        let case = (bigint::to_u64(64, false, limbs).and_then(|case| u32::try_from(case).ok()))
            .expect("a case fits 32 bits");
        let payload = payload.first().map(|payload| {
            let payloads = self.payloads(id).expect("a type with cases has payloads");
            let payload_type = payloads[case as usize].expect("its case has a payload");
            (payload, payload_type)
        });
        (tag, case, payload)
    }
}
