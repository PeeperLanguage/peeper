//! A name belongs to its use. Types that share a body keep one identity.

use std::fmt::Display;
use std::fmt::Write as _;
use std::ops::Range;

use super::CheckedConstant;
use super::ConstArgument;
use super::Naming;
use super::Type;
use super::TypeId;
use super::Types;
use ids::ConstArguments;
use ids::DeclarationCopy;
use ids::DefId;

impl Types {
    pub fn alias(&mut self, definition: DefId, target: TypeId) -> TypeId {
        if target == TypeId::INVALID {
            return target;
        }
        self.intern(Type::Alias {
            definition,
            real: target,
        })
    }

    /// The type as written. Indexing instead gives the type it stands for.
    pub fn written(&self, id: TypeId) -> &Type {
        &self.types[id.0 as usize].ty
    }

    pub fn real(&self, id: TypeId) -> TypeId {
        match *self.written(id) {
            Type::Alias { real, .. } => real,
            _ => id,
        }
    }

    /// For `(a: Metres, b: Metres)` keep `Metres`. For `(a: Metres, b: i32)`
    /// only their shared identity `i32` is known before argument placement.
    pub fn common_spelling(&self, a: TypeId, b: TypeId) -> Option<TypeId> {
        if a == b {
            return Some(a);
        }
        let real = self.real(a);
        (real == self.real(b)).then_some(real)
    }

    /// An alias has its own declaration. Its target is a separate part in `reached`.
    pub fn written_declaration(&self, id: TypeId) -> Option<DeclarationCopy> {
        let ty = self.written(id);
        let definition = match *ty {
            Type::Alias { definition, .. } => definition,
            _ => ty.definition()?,
        };
        Some(DeclarationCopy {
            definition,
            arguments: ty.arguments(),
        })
    }

    /// Keep a fixed parameter's declared name. A type supplied by the
    /// caller, including the type of a `const n: T`, binds by identity.
    pub fn bind_constant(&self, argument: &mut CheckedConstant, declared: TypeId) {
        if let CheckedConstant::Known(value) = argument
            && value.ty != declared
        {
            value.ty = self.real(value.ty);
        }
    }

    /// The shared arguments and, only if different, the caller's spelling.
    /// Save the original list just before replacing its first alias.
    #[inline]
    pub fn call_arguments(
        &mut self,
        given: &mut [ConstArgument],
        explicit: Range<usize>,
    ) -> (ConstArguments, Option<ConstArguments>) {
        let mut written = None;
        for index in explicit {
            let ConstArgument::Type(ty) = given[index] else {
                unreachable!("a type parameter is given a type")
            };
            let real = self.real(ty);
            if real != ty {
                written.get_or_insert_with(|| self.const_arguments(given));
                given[index] = ConstArgument::Type(real);
            }
        }
        (self.const_arguments(given), written)
    }

    /// A fixed i32 and a T can both be i32. Only T takes the caller's name.
    pub fn signature_as_written(
        &self,
        signature: TypeId,
        written: DeclarationCopy,
        pattern: TypeId,
    ) -> Type {
        let mut called = self[signature].clone();
        let Type::Function {
            parameters, result, ..
        } = &mut called
        else {
            return called;
        };
        let slots = self.parts(&self[pattern]);
        for (ty, slot) in [result].into_iter().chain(parameters).zip(slots) {
            if *ty != TypeId::INVALID
                && let Some(given) = self.bound_type(written, slot)
            {
                *ty = given;
            }
        }
        called
    }

    /// Keep the name of a whole type, as in `Meters (aka i64)`.
    pub fn text<N: Display>(&self, id: TypeId, name_of: impl Fn(Naming) -> N + Copy) -> String {
        let mut text = String::new();
        if let Type::Alias { definition, real } = *self.written(id) {
            _ = write!(text, "{} (aka ", name_of(Naming::Declaration(definition)));
            self.write_real_text(&mut text, real, name_of);
            text.push(')');
        } else {
            self.write_real_text(&mut text, id, name_of);
        }
        text
    }
}
