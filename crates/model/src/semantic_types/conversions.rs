//! How a value of one type becomes a value of another, decided in one
//! place by the pair of types: whether it converts, with `as` or without,
//! and for a number, a `bool` or a raw pointer, the cast that does it.

use super::Conversion;
use super::Float;
use super::Integer;
use super::Type;
use super::TypeId;
use super::Types;

impl Conversion {
    pub fn is_implicit(self) -> bool {
        self != Self::Refused && !self.requires_cast()
    }

    pub fn requires_cast(self) -> bool {
        match self {
            Self::NeedsCast(_) | Self::Retype => true,
            Self::Same
            | Self::Implicit(_)
            | Self::Reborrow
            | Self::ToInterface
            | Self::Undecided
            | Self::Refused => false,
        }
    }
}

impl Types {
    /// A conversion that can use the value behind a reference without
    /// moving it out. Interface methods and exclusive access need more
    /// evidence than the two types provide.
    pub fn read_conversion(&self, from: TypeId, to: TypeId) -> Option<Conversion> {
        if self.is_open(from) {
            return None;
        }
        let (value, conversion) = self.conversion(from, to);
        let allowed = match conversion {
            Conversion::Reborrow => self[value].borrows() == Some(false),
            Conversion::Same
            | Conversion::Retype
            | Conversion::Implicit(_)
            | Conversion::NeedsCast(_) => self.is_copy(from),
            Conversion::ToInterface | Conversion::Undecided | Conversion::Refused => false,
        };
        allowed.then_some(conversion)
    }

    /// Types that can supply an interface method table.
    pub fn can_implement(&self, ty: TypeId) -> bool {
        let identity = self.identity(ty);
        matches!(identity, Type::Struct { .. }) || identity.underlying().is_some()
    }

    /// The type to convert `from` to and how, before wrapping it in any
    /// optionals up to `to`. Try the whole type first: `?T` to `??T` adds
    /// just one layer. If a copy must decide, it decides the whole conversion.
    pub fn conversion(&self, from: TypeId, to: TypeId) -> (TypeId, Conversion) {
        let mut value = to;
        loop {
            match self.conversion_step(from, value) {
                Conversion::Refused => {
                    let Type::Optional { value: inner } = self.identity(value) else {
                        return (to, Conversion::Refused);
                    };
                    value = *inner;
                }
                Conversion::Undecided => return (to, Conversion::Undecided),
                conversion if value != to && conversion.requires_cast() => {
                    return (to, Conversion::Refused);
                }
                conversion => return (value, conversion),
            }
        }
    }

    /// A spread or an already lowered value cannot insert optional layers.
    pub fn direct_conversion(&self, from: TypeId, to: TypeId) -> Conversion {
        let (value, conversion) = self.conversion(from, to);
        if value == to {
            conversion
        } else {
            Conversion::Refused
        }
    }

    /// How a value of the type `from` becomes a value of the type `to`. A
    /// pair not named here never converts. A pair that holds a type each
    /// copy decides is `Undecided` when copies differ: one makes the two
    /// the same (`*T` to `*i32`, which another casts), or as written it
    /// never converts but in some copy does (`&mut T` to `&i32`, `Box<T>`
    /// to an interface). `[2]T` to `bool` converts in none.
    fn conversion_step(&self, from: TypeId, to: TypeId) -> Conversion {
        if self.same(from, to) {
            return Conversion::Same;
        }
        // The same type in some copy converts as `Same` there, whatever
        // the pair needs as written.
        if self.could_be_same(from, to) {
            return Conversion::Undecided;
        }
        // A change of distinct type is always explicit, including a
        // widening. An optional or interface can hold the value itself.
        let source = self.identity(from);
        let target = self.identity(to);
        if source.underlying().is_some() || target.underlying().is_some() {
            let a = source.underlying().unwrap_or(from);
            let b = target.underlying().unwrap_or(to);
            if !matches!(target, Type::Optional { .. } | Type::Interface { .. }) {
                return match self.direct_conversion(a, b) {
                    Conversion::Same => Conversion::Retype,
                    Conversion::Implicit(cast) | Conversion::NeedsCast(cast) => {
                        Conversion::NeedsCast(cast)
                    }
                    Conversion::Undecided => Conversion::Undecided,
                    Conversion::Retype
                    | Conversion::Reborrow
                    | Conversion::ToInterface
                    | Conversion::Refused => Conversion::Refused,
                };
            }
            if self.same(a, b) {
                return Conversion::Retype;
            }
        }
        // `conversion` when the parts `a` and `b` are the same; `Undecided`
        // when they are only in some copy.
        let when_same = |a: TypeId, b: TypeId, conversion: Conversion| {
            if self.same(a, b) {
                conversion
            } else if self.could_be_same(a, b) {
                Conversion::Undecided
            } else {
                Conversion::Refused
            }
        };
        // A struct given an open type has no copy to hold its members, and a
        // type each copy decides may be a struct: in some copy, each has them.
        let to_interface = |ty: TypeId| {
            if self.can_implement(ty) {
                Conversion::ToInterface
            } else if self[ty].is_decided_per_copy()
                || (self.is_open(ty) && matches!(self[ty], Type::Named { .. }))
            {
                Conversion::Undecided
            } else {
                Conversion::Refused
            }
        };
        match (&self[from], &self[to]) {
            (&Type::Integer(from), &Type::Integer(to)) => {
                let cast = from.cast_to(to);
                if to.bits > from.bits && (from.signed == to.signed || to.signed) {
                    Conversion::Implicit(cast)
                } else {
                    Conversion::NeedsCast(cast)
                }
            }
            (Type::Bool, &Type::Integer(to)) => Conversion::NeedsCast(Integer::BOOL.cast_to(to)),
            (&Type::Integer(from), Type::Float(_)) => Conversion::NeedsCast(if from.signed {
                mir::Cast::SignedToFloat
            } else {
                mir::Cast::UnsignedToFloat
            }),
            (Type::Float(_), &Type::Integer(to)) => Conversion::NeedsCast(if to.signed {
                mir::Cast::FloatToSigned { bits: to.bits }
            } else {
                mir::Cast::FloatToUnsigned { bits: to.bits }
            }),
            (Type::Float(Float::F32), Type::Float(Float::F64)) => {
                Conversion::Implicit(mir::Cast::FloatWiden)
            }
            (Type::Float(Float::F64), Type::Float(Float::F32)) => {
                Conversion::NeedsCast(mir::Cast::FloatNarrow)
            }
            (
                &Type::Reference {
                    mutable: true,
                    target: from,
                },
                &Type::Reference {
                    mutable: false,
                    target: to,
                },
            ) => when_same(from, to, Conversion::Reborrow),
            (
                &Type::Reference {
                    mutable: from_mutable,
                    target,
                },
                &Type::Slice { mutable, element },
            ) if from_mutable || !mutable => match self[target] {
                Type::Array { element: from, .. } => when_same(from, element, Conversion::Reborrow),
                // In some copy, `T` is an array.
                _ if self[target].is_decided_per_copy() => Conversion::Undecided,
                _ => Conversion::Refused,
            },
            (
                &Type::Slice {
                    mutable: true,
                    element: from,
                },
                &Type::Slice {
                    mutable: false,
                    element: to,
                },
            ) => when_same(from, to, Conversion::Reborrow),
            (
                &Type::InterfaceReference {
                    mutable: true,
                    interface: from,
                },
                &Type::InterfaceReference {
                    mutable: false,
                    interface: to,
                },
            ) if from == to => Conversion::Reborrow,
            (
                &Type::Reference {
                    mutable: from_mutable,
                    target,
                },
                &Type::InterfaceReference { mutable, .. },
            ) if from_mutable || !mutable => to_interface(target),
            (_, Type::Interface { .. }) => to_interface(from),
            (Type::RawPointer { target: Some(_) }, Type::RawPointer { target: None }) => {
                Conversion::Same
            }
            (Type::RawPointer { .. }, Type::RawPointer { .. }) => {
                Conversion::NeedsCast(mir::Cast::PointerCast)
            }
            _ => Conversion::Refused,
        }
    }
}
