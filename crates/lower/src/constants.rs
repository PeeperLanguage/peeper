//! Constants kept in memory: each a body's read-only data, with what it
//! refers to beside it, so a use reads it there and a reference to it is
//! good for the whole run.

use mir::constant;
use model::layout;
use model::semantic_types;

use crate::Lowering;

/// Read-only data being written (`mir::Global::Data`).
struct Data {
    bytes: Vec<u8>,
    addresses: Vec<(u64, u32)>,
}

/// Uses of a constant share its parts or its referent, but each gets its
/// own copy of a scalar. Hash only the scalar by value, never a whole table.
#[derive(PartialEq, Eq, Hash)]
pub(super) enum Contents<'t> {
    Shared(*const [constant::Value]),
    Scalar(&'t constant::Value),
}

impl<'t> Lowering<'t> {
    /// The place of the constant `value`, of the type `ty`.
    pub(super) fn constant_place(
        &mut self,
        value: &'t constant::Value,
        ty: semantic_types::TypeId,
    ) -> mir::Place {
        let data = self.constant_data(std::slice::from_ref(value), ty);
        mir::Place {
            root: mir::Root::At(mir::Operand::Global(data)),
            steps: Box::default(),
        }
    }

    /// The index of the global holding `values`, each of the type `ty`, one
    /// after another, made once however often the body uses the constant.
    fn constant_data(&mut self, values: &'t [constant::Value], ty: semantic_types::TypeId) -> u32 {
        let contents = match values {
            [constant::Value::Aggregate(parts)] => Contents::Shared(parts.as_ref()),
            [constant::Value::Reference(pointed)] => {
                Contents::Shared(std::slice::from_ref(pointed.as_ref()))
            }
            [value] => Contents::Scalar(value),
            _ => Contents::Shared(values),
        };
        let key = (ty, contents);
        if let Some(&known) = self.constants.get(&key) {
            return known;
        }
        let (size, align) = layout::layout(self.types, ty);
        let mut data = Data {
            bytes: vec![0; size as usize * values.len()],
            addresses: Vec::new(),
        };
        for (index, value) in values.iter().enumerate() {
            self.write_constant(&mut data, size * index as u64, value, ty);
        }
        data.addresses.sort_unstable();
        let global = self.add_global(mir::Global::Data {
            bytes: data.bytes.into(),
            align,
            addresses: data.addresses.into(),
        });
        self.constants.insert(key, global);
        global
    }

    /// Writes `value`, of the type `ty`, at the offset `at` of `data`, which
    /// is zeros there.
    fn write_constant(
        &mut self,
        data: &mut Data,
        at: u64,
        value: &'t constant::Value,
        ty: semantic_types::TypeId,
    ) {
        let start = at as usize;
        let mut put = |bytes: &[u8]| data.bytes[start..][..bytes.len()].copy_from_slice(bytes);
        match value {
            constant::Value::Null => {}
            constant::Value::Bool(value) => put(&[u8::from(*value)]),
            constant::Value::Integer(limbs) => {
                let semantic_types::Type::Integer(integer) = self.types[ty] else {
                    unreachable!("an integer constant has an integer type")
                };
                let class = mir::Class::integer(integer.bits);
                let size = class.bytes(self.types.target.pointer_bytes()) as usize;
                bigint::extend(integer.bits, integer.signed, limbs, class.bits())
                    .write_le_bytes(&mut data.bytes[start..][..size]);
            }
            constant::Value::Float(bits) => match self.types[ty] {
                semantic_types::Type::Float(semantic_types::Float::F32) => {
                    put(&(f64::from_bits(*bits) as f32).to_le_bytes());
                }
                _ => put(&bits.to_le_bytes()),
            },
            constant::Value::Bytes(_) | constant::Value::Reference(_) => {
                let (pointed, length) = self.constant_pointed(value, ty);
                data.addresses.push((at, pointed));
                if let Some(length) = length {
                    let word = self.types.target.pointer_bytes() as usize;
                    let length = (length as u64).to_le_bytes();
                    data.bytes[start + word..][..word].copy_from_slice(&length[..word]);
                }
            }
            constant::Value::Aggregate(_)
                if let Some(layout::Representation::Variants { .. }) =
                    self.types.representation(ty) =>
            {
                let (tag_type, payload_offset) = layout::enum_placed(self.types, ty);
                let (tag, _, payload) = self.types.case_constant(ty, value);
                self.write_constant(data, at, tag, tag_type);
                if let Some((payload, payload_type)) = payload {
                    let payload_type = self.types.real(payload_type);
                    self.write_constant(data, at + payload_offset, payload, payload_type);
                }
            }
            constant::Value::Aggregate(parts) => {
                for (index, part) in parts.iter().enumerate() {
                    let (offset, ty) = layout::part_placed(self.types, ty, index as u64);
                    self.write_constant(data, at + offset, part, self.types.real(ty));
                }
            }
        }
    }

    /// The global that the constant `value`, a reference, a slice or a
    /// string of the type `ty`, points to, and how many elements or bytes
    /// it views when its value says.
    pub(super) fn constant_pointed(
        &mut self,
        value: &'t constant::Value,
        ty: semantic_types::TypeId,
    ) -> (u32, Option<usize>) {
        match (value, &self.types[ty]) {
            (constant::Value::Bytes(text), semantic_types::Type::Str) => {
                let length = text.len();
                let text = mir::Global::Bytes(text.clone());
                (self.add_global(text), Some(length))
            }
            (constant::Value::Bytes(text), _) => {
                // C reads a `&cstr` up to its first zero byte, so it ends in one.
                let mut text = text.to_vec();
                text.push(0);
                (self.add_global(mir::Global::Bytes(text.into())), None)
            }
            (constant::Value::Reference(pointed), semantic_types::Type::Slice { element, .. }) => {
                let constant::Value::Aggregate(elements) = &**pointed else {
                    unreachable!("a slice refers to its elements")
                };
                let data = self.constant_data(elements, self.types.real(*element));
                (data, Some(elements.len()))
            }
            (constant::Value::Reference(pointed), ty) => {
                let target = ty.pointee().expect("a reference has a target");
                let pointed = std::slice::from_ref(&**pointed);
                (self.constant_data(pointed, self.types.real(target)), None)
            }
            _ => unreachable!("only a reference, a slice or a string points to its value"),
        }
    }
}
