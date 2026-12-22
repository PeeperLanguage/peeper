//! Structs: the type a struct declaration makes, and its fields.

use super::Members;
use super::Type;
use super::TypeId;
use super::Types;
use crate::layout;

impl Types {
    /// Makes the declared name `named` the struct whose fields have the
    /// types `fields`, laid out as `record` (`layout::record` of them), under
    /// its id, so a `*T` written before `T` was complete is the `*T` of after.
    pub fn define_struct(
        &mut self,
        named: TypeId,
        fields: &[TypeId],
        record: layout::Representation,
    ) {
        let entry = &mut self.types[named.0 as usize];
        let Type::Named {
            definition,
            arguments,
            ..
        } = entry.ty
        else {
            unreachable!("only a declared name becomes a struct");
        };
        entry.ty = Type::Struct {
            definition,
            arguments,
        };
        let parts = fields.iter().copied().map(Some).collect();
        self.define_declared(named, parts, Some(record));
    }

    /// What a name after `.` can mean on the type `id`: its fields, for a
    /// struct. A type with members can also have functions with it as owner.
    pub fn members(&self, id: TypeId) -> Option<Members<'_>> {
        let Type::Struct { definition, .. } = self[id] else {
            return None;
        };
        let Some(layout::Representation::Record { offsets, .. }) = self.representation(id) else {
            unreachable!("a struct is a record")
        };
        Some(Members {
            definition,
            offsets,
        })
    }
}
