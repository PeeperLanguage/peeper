//! `range[T]`: its type and the fields of its values.

use super::Integer;
use super::Type;
use super::TypeId;
use super::Types;

/// Where each field of a range value is in `range_fields`.
pub mod field {
    pub const START: usize = 0;
    pub const LEFT: usize = 1;
    pub const STEP: usize = 2;
    pub const DELTA: usize = 3;
    pub const INCLUSIVE: usize = 4;
}

impl Types {
    /// The step of `range[element]` is the unsigned integer as wide as `element`.
    pub fn range(&mut self, element: TypeId) -> Option<TypeId> {
        if !self[element].can_be_integer() {
            return None;
        }
        let element = self.real(element);
        if let Type::Integer(integer) = self[element] {
            // Its step's type, which `range_step` finds.
            self.intern(Type::Integer(Integer {
                signed: false,
                ..integer
            }));
        }
        Some(self.intern(Type::Range { element }))
    }

    /// The type of a step of a `range[element]` of an integer `element`:
    /// the unsigned integer as wide as it. Only `range` makes a range type,
    /// and it makes this type first, so it is there to find.
    pub fn range_step(&self, element: TypeId) -> TypeId {
        let Type::Integer(integer) = self[element] else {
            unreachable!("a range is of integers")
        };
        self.ids[&Type::Integer(Integer {
            signed: false,
            ..integer
        })]
    }

    /// The fields of a value of `range[element]`, in order, each with its
    /// name, as debug info shows it, and type: its walk, found once when the
    /// range is made (`lower::Lowering::walk_range`). Its values are
    /// `start`, then each `delta` more than the one before, wrapping, while
    /// `left`, how far its end is, lasts by `step`, the end counted when
    /// `inclusive`. `field` gives where each one is. None for a range of a
    /// type that is no integer, which a copy decides or is an error: no
    /// value of it is laid out.
    pub fn range_fields(&self, element: TypeId) -> Option<[(&'static str, TypeId); 5]> {
        if !matches!(self[element], Type::Integer(_)) {
            return None;
        }
        let step = self.range_step(element);
        Some([
            ("start", element),
            ("left", step),
            ("step", step),
            ("delta", element),
            ("inclusive", TypeId::BOOL),
        ])
    }
}
