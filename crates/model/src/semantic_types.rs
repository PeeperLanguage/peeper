//! Interned types: equal types have equal ids, so comparing types is comparing
//! two numbers.

use std::cell::OnceCell;
use std::fmt;
use std::fmt::Display;
use std::fmt::Write as _;
use std::hash::{BuildHasher, Hash};
use std::mem;
use std::ops::Index;

use hashbrown::HashTable;
use rustc_hash::{FxBuildHasher, FxHashMap};

use crate::layout;
use ids::{ConstArguments, DeclarationCopy, DefId};
use machine::Machine;
use mir::constant;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TypeId(u32);

impl TypeId {
    /// Whether no value has this type: `void`, what a function without a
    /// result gives, or `never`, what a `return` gives.
    pub fn gives_no_value(self) -> bool {
        matches!(self, TypeId::VOID | TypeId::NEVER)
    }
}

/// All parameter and result types are present. Constraints can still be pending.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FunctionSignature(TypeId);

impl FunctionSignature {
    pub fn ty(self) -> TypeId {
        self.0
    }
}

/// An `iface` slot needs a receiver to substitute when checking an implementation.
/// A concrete `fn Point::Read(&self)` has an ordinary function signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct InterfaceMethod(FunctionSignature);

impl InterfaceMethod {
    pub fn function(self) -> FunctionSignature {
        self.0
    }
}

/// A type from the angle list or a `const` value in a copy's key.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ConstArgument {
    Type(TypeId),
    Value(CheckedConstant),
}

/// A type's functions that are an interface's methods, by its place in
/// `Types`'s list of them: the table of an interface reference.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ImplementationId(u32);

/// An integer type: `i5` is signed with 5 bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Integer {
    pub signed: bool,
    pub bits: u32,
}

/// A float type: IEEE 754 single or double precision.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Float {
    F32,
    F64,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Type {
    /// The type of something whose error was already reported; uses of it
    /// report nothing more.
    Invalid,
    /// The `place`-th parameter a copy of the declaration `definition` is
    /// made for that stands for a type declared in the angle list
    /// (`entries::Entry::copy_parameters`), in the declaration's own
    /// check, where no copy has given it one. A type that holds it is open
    /// (`Types::is_open`).
    Parameter {
        definition: DefId,
        place: u32,
    },
    /// The type of a result that depends on a type parameter in a way the
    /// declaration's own check cannot tell, as `t[0]` of a `t: T`: each
    /// copy decides it. Open, and, unlike `Invalid`, no error was reported.
    Undecided,
    /// What a function without a result gives.
    Void,
    /// What `return`, `break`, `continue` and `panic` give, and a block
    /// every way through which leaves: it produces no value, so it converts
    /// to no type. No program writes it.
    Never,
    Bool,
    Integer(Integer),
    Float(Float),
    /// `&cstr`, a reference to C text: the address of bytes that end in a
    /// zero byte, as C functions take it. C text alone has no fixed size, so
    /// no value of it exists and this type stands for the reference.
    CString,
    /// `&str`, a reference to text held elsewhere (a literal's in the
    /// program's data): its bytes' address and count, laid out as a `&[]u8`
    /// slice. Text alone has no fixed size, so no value of it exists and
    /// this type stands for the reference.
    Str,
    /// `parameters`: every value type in written order, including `const`
    /// values. A `T: type` has no value slot.
    /// `origins`: positions among the runtime parameters a returned reference
    /// may point into. A result borrowing only constants has none.
    /// `variadic`: the last parameter, a slice, takes all the arguments past
    /// the others.
    Function {
        parameters: Box<[TypeId]>,
        result: TypeId,
        origins: Box<[u32]>,
        variadic: bool,
    },
    /// A type alias: the declaration that names it, and the type it names,
    /// never another alias (an alias of an alias names that alias's type).
    /// Equality uses the target. Diagnostics can still name the alias.
    Alias {
        definition: DefId,
        real: TypeId,
    },
    /// A declaration keeps one id from its first mention. Structs, enums
    /// and interfaces replace this entry once checked. A distinct type
    /// keeps its name and takes the operations of its underlying type.
    Named {
        definition: DefId,
        arguments: ConstArguments,
        underlying: Option<TypeId>,
    },
    /// The type a struct declaration makes, or a copy of a generic one for
    /// its `arguments` (`Type::Named`). Its fields' types, in order, are its
    /// `Types::part_types`. The declaration and the arguments are its
    /// identity, so two structs with the same fields differ; the field names
    /// stay in the declaration. A field held by value has its own struct's
    /// type, so the type is complete. A raw pointer in a field can reach the
    /// struct again, so a walk over types stops at pointers or remembers the
    /// structs it met.
    Struct {
        definition: DefId,
        arguments: ConstArguments,
    },
    /// The type an enum declaration makes, or a copy of a generic one for
    /// its `arguments` (`Type::Named`): a value is one of its cases, with
    /// that case's payload, if it has one. The payloads' types are its
    /// `Types::part_types`; the case names stay in the
    /// declaration. Its identity is a struct's.
    Enum {
        definition: DefId,
        arguments: ConstArguments,
    },
    /// `?value`: `none`, or a `value`. Laid out as an enum of two cases,
    /// `none` without a payload and then one whose payload is the `value`
    /// (`Types::part_types`), so it is tested, read and moved as one.
    Optional {
        value: TypeId,
    },
    /// `[length]element`: `length` values of the `element` type, one after
    /// another.
    Array {
        element: TypeId,
        /// A `usize` constant.
        length: CheckedConstant,
    },
    /// `(A, B, ...)` or `(A,)`: one or more values of the `parts` types, in
    /// order, laid out as a struct's fields are. Its parts are its identity.
    Tuple {
        parts: Box<[TypeId]>,
    },
    /// `range[element]`: the integers from a start toward an end, a step
    /// apart, up or down; its fields are `Types::range_fields`, its step's
    /// type `Types::range_step`.
    Range {
        element: TypeId,
    },
    /// `&T`, or `&mut T` when `mutable`, views a `target` value held elsewhere.
    Reference {
        mutable: bool,
        target: TypeId,
    },
    /// `&[]T`, or `&mut []T` when `mutable`, views consecutive `element`
    /// values and carries their count. The same loan rules apply as for a
    /// reference (`Type::borrows`).
    Slice {
        mutable: bool,
        element: TypeId,
    },
    /// The type an interface declaration makes: the function type of each of
    /// its methods, in declaration order, whose first parameter is `self` as
    /// an `InterfaceReference` to this type, or this type for a `self` taken
    /// whole. The declaration is its identity; the method names stay in it.
    /// A value of it, an owned interface, is laid out as an
    /// `InterfaceReference`: the address of the value it took and that
    /// value's table. The value is moved into a hidden variable of the
    /// block, which the interface holds a `&mut` loan on, so it lives as long
    /// as that value.
    Interface {
        definition: DefId,
        methods: Box<[InterfaceMethod]>,
    },
    /// `&Shape`, or `&mut Shape` when `mutable`: a view of a value of any
    /// type with the methods of the `interface`: its address and the
    /// table of those methods, in the interface's order. The loan rules hold
    /// for it as for a reference (`Type::borrows`).
    InterfaceReference {
        mutable: bool,
        interface: TypeId,
    },
    /// `*T`, or `rawptr` without a `target`: an address that nothing
    /// checks, `none` when null; what it points to can always be written.
    RawPointer {
        target: Option<TypeId>,
    },
}

/// How a collection supplies its elements. A slice lends existing storage,
/// while a range produces values without storing an array.
pub enum Collection<'a> {
    Fixed(&'a CheckedConstant),
    Slice { mutable: bool },
    Range,
}

/// What `value.field` can select. No names need to be collected to check one access.
pub enum Fields {
    Length,
    Numbered(usize),
    Named(DefId),
    None,
}

impl Type {
    /// The value type a distinct declaration is built from.
    pub fn underlying(&self) -> Option<TypeId> {
        match *self {
            Type::Named { underlying, .. } => underlying,
            _ => None,
        }
    }

    /// The type a `.*` of this type reads: a reference's target, an
    /// interface reference's interface, or a typed raw pointer's target.
    pub fn pointee(&self) -> Option<TypeId> {
        match *self {
            Type::Reference { target, .. }
            | Type::InterfaceReference {
                interface: target, ..
            } => Some(target),
            Type::RawPointer { target } => target,
            _ => None,
        }
    }

    pub fn writes_through(&self) -> bool {
        self.borrows() == Some(true) || matches!(self, Type::RawPointer { .. })
    }

    /// Whether a value of this type is laid out as a slice, an address then
    /// a length: a slice, or a `&str`, which views bytes.
    pub fn is_slice_shaped(&self) -> bool {
        matches!(self, Type::Slice { .. } | Type::Str)
    }

    /// Whether each copy decides what this type is: a type parameter in its
    /// own check, or a type that depends on one. An open type that only
    /// holds one, such as `[2]T` or `Box<T>`, is still an array or a struct.
    pub fn is_decided_per_copy(&self) -> bool {
        matches!(self, Type::Parameter { .. } | Type::Undecided)
    }

    /// A copy can make `T` an integer, but never `[2]T`.
    pub fn can_be_integer(&self) -> bool {
        matches!(self, Type::Integer(_)) || self.is_decided_per_copy()
    }

    pub fn can_be_number(&self) -> bool {
        self.is_number() || self.is_decided_per_copy()
    }

    /// A loan held directly. An owned interface holds an exclusive loan
    /// on its payload. Composite values count their parts in `Types::holds_loans`.
    fn own_loan(&self) -> Option<bool> {
        match self {
            Type::Interface { .. } => Some(true),
            other => other.borrows(),
        }
    }

    /// `Some(mutable)` for a type whose values borrow what they view, a
    /// reference, a slice or an interface reference: the loan rules hold for
    /// each.
    #[deny(
        clippy::wildcard_enum_match_arm,
        clippy::match_wildcard_for_single_variants
    )]
    pub fn borrows(&self) -> Option<bool> {
        // shortcut: `&str` and `&cstr` hold no loan, as each is a literal's
        // (which borrows nothing) or C's (which Peeper cannot see). Make them
        // loan holders when one can view memory that ends.
        match *self {
            Type::Reference { mutable, .. }
            | Type::Slice { mutable, .. }
            | Type::InterfaceReference { mutable, .. } => Some(mutable),
            // A struct, an array, a tuple or an owned interface may hold loans without
            // being one (`Types::holds_loans`). An open type's copies decide.
            Type::Invalid
            | Type::Parameter { .. }
            | Type::Undecided
            | Type::Void
            | Type::Never
            | Type::Bool
            | Type::Integer(_)
            | Type::Float(_)
            | Type::CString
            | Type::Str
            | Type::Function { .. }
            | Type::Alias { .. }
            | Type::Named { .. }
            | Type::Struct { .. }
            | Type::Enum { .. }
            | Type::Optional { .. }
            | Type::Array { .. }
            | Type::Tuple { .. }
            | Type::Range { .. }
            | Type::Interface { .. }
            | Type::RawPointer { .. } => None,
        }
    }

    #[deny(
        clippy::wildcard_enum_match_arm,
        clippy::match_wildcard_for_single_variants
    )]
    pub fn collection(&self) -> Option<(TypeId, Collection<'_>)> {
        match self {
            Type::Array { element, length } => Some((*element, Collection::Fixed(length))),
            Type::Slice { element, mutable } => {
                Some((*element, Collection::Slice { mutable: *mutable }))
            }
            Type::Range { element } => Some((*element, Collection::Range)),
            Type::Invalid
            | Type::Parameter { .. }
            | Type::Undecided
            | Type::Void
            | Type::Never
            | Type::Bool
            | Type::Integer(_)
            | Type::Float(_)
            | Type::CString
            | Type::Str
            | Type::Function { .. }
            | Type::Alias { .. }
            | Type::Named { .. }
            | Type::Struct { .. }
            | Type::Enum { .. }
            | Type::Optional { .. }
            | Type::Tuple { .. }
            | Type::Reference { .. }
            | Type::Interface { .. }
            | Type::InterfaceReference { .. }
            | Type::RawPointer { .. } => None,
        }
    }

    /// Only stored elements support indexing and slicing.
    pub fn elements(&self) -> Option<(TypeId, Option<u64>)> {
        let (element, source) = self.collection()?;
        match source {
            Collection::Fixed(length) => Some((element, length.known_length())),
            Collection::Slice { .. } => Some((element, None)),
            Collection::Range => None,
        }
    }

    /// A pointer can name a generic struct before its fields have been checked.
    #[deny(
        clippy::wildcard_enum_match_arm,
        clippy::match_wildcard_for_single_variants
    )]
    pub fn fields(&self, is_struct: impl FnOnce(DefId) -> bool) -> Fields {
        match self {
            Type::Array { .. } | Type::Slice { .. } | Type::Str => Fields::Length,
            Type::Tuple { parts } => Fields::Numbered(parts.len()),
            Type::Struct { definition, .. } => Fields::Named(*definition),
            Type::Named { definition, .. } if is_struct(*definition) => Fields::Named(*definition),
            Type::Named { .. }
            | Type::Invalid
            | Type::Parameter { .. }
            | Type::Undecided
            | Type::Void
            | Type::Never
            | Type::Bool
            | Type::Integer(_)
            | Type::Float(_)
            | Type::CString
            | Type::Function { .. }
            | Type::Alias { .. }
            | Type::Enum { .. }
            | Type::Optional { .. }
            | Type::Range { .. }
            | Type::Reference { .. }
            | Type::Interface { .. }
            | Type::InterfaceReference { .. }
            | Type::RawPointer { .. } => Fields::None,
        }
    }

    /// Whether the type is a number: an integer or a float.
    pub fn is_number(&self) -> bool {
        matches!(self, Type::Integer(_) | Type::Float(_))
    }

    /// Whether `==` compares a value of the type as it is held: a number,
    /// a `bool`, or a raw pointer, by its address. Any other type `==`
    /// takes is compared by what it holds or points to.
    pub fn compares_held(&self) -> bool {
        self.is_number() || matches!(self, Type::Bool | Type::RawPointer { .. })
    }

    /// The declaration that gives this type its identity, even before
    /// the declaration has been checked.
    pub fn definition(&self) -> Option<DefId> {
        match *self {
            Type::Named { definition, .. }
            | Type::Struct { definition, .. }
            | Type::Enum { definition, .. }
            | Type::Interface { definition, .. } => Some(definition),
            _ => None,
        }
    }

    /// What a copy of a declared type is given, `i32` in `Box<i32>`, which
    /// its functions' copies are given for its parameters (`fn Box<T>::name`);
    /// `ConstArguments::NONE` for any other type.
    pub fn arguments(&self) -> ConstArguments {
        match *self {
            Type::Named { arguments, .. }
            | Type::Struct { arguments, .. }
            | Type::Enum { arguments, .. } => arguments,
            _ => ConstArguments::NONE,
        }
    }
}

/// A type's fields (`Types::members`): the declaration that names them, and
/// each field's offset from the value's start, in field order; their types
/// are its `part_types`.
#[derive(Clone, Copy, Debug)]
pub struct Members<'t> {
    pub definition: DefId,
    pub offsets: &'t [u64],
}

/// How a value of one type becomes a value of another (`Types::conversion`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Conversion {
    /// Nothing to do: one type, perhaps under an alias, or a `*T` used
    /// as a `rawptr`, the same address.
    Same,
    /// An explicit change of name with no change of representation.
    Retype,
    /// Every value of the one type is a value of the other, so it converts
    /// without `as`, by the cast: to a wider integer of the same signedness,
    /// from unsigned to a wider signed integer, and from `f32` to `f64`.
    Implicit(mir::Cast),
    /// A `&mut T` used as a `&T`, a reference to an array used as a slice
    /// of it, a `&mut []T` used as a `&[]T`, or a `&mut Shape` used as a
    /// `&Shape`: lent again, so the reference or slice itself is not moved.
    Reborrow,
    /// A `&T` or `&mut T` of a struct `T` used as an interface reference,
    /// `&Shape` (`&mut Shape` from a `&mut T` only): its address with the
    /// table of `T`'s methods, when `T` has every method of the interface,
    /// which the checker finds; or a struct moved into an owned interface,
    /// `Shape`, which views it the same way.
    ToInterface,
    /// Converts only when written with `as`, by the cast: between integers
    /// that lose values, between floats and integers, from `f64` to `f32`,
    /// from `bool` to an integer, and between raw pointers of other types
    /// (the same address).
    NeedsCast(mir::Cast),
    /// One type is open (`Types::is_open`): whether and how it converts,
    /// each copy decides.
    Undecided,
    /// No conversion.
    Refused,
}

/// What `Types::text` asks its `name_of` for: the name of a declaration,
/// or of the `place`-th type parameter of one (`Type::Parameter`).
#[derive(Clone, Copy, Debug)]
pub enum Naming {
    Declaration(DefId),
    Parameter { definition: DefId, place: u32 },
}

/// Whether a type is open follows from its arguments. Its layout can
/// depend on declarations that change between compiles.
#[derive(Clone)]
struct Entry {
    ty: Type,
    open: bool,
    representation: OnceCell<layout::Representation>,
}

/// The previous answer for a declared type, pending the checker's reuse decision.
#[cfg(feature = "incremental")]
#[derive(Clone)]
struct SavedDefinition {
    ty: Type,
    parts: Box<[Option<TypeId>]>,
    representation: Option<layout::Representation>,
}

/// IDs stay valid while the compiler reuses this table. Only the vector
/// owns the lists. The hash table stores IDs and compares lists in place.
#[derive(Clone)]
struct InternedLists<T> {
    by_id: Vec<Box<[T]>>,
    by_value: HashTable<u32>,
}

impl<T> Default for InternedLists<T> {
    fn default() -> Self {
        Self {
            by_id: Vec::new(),
            by_value: HashTable::new(),
        }
    }
}

impl<T: Eq + Hash> InternedLists<T> {
    fn intern(&mut self, list: impl AsRef<[T]> + Into<Box<[T]>>) -> usize {
        let hash = FxBuildHasher.hash_one(list.as_ref());
        let matches = |&id: &u32| self.by_id[id as usize].as_ref() == list.as_ref();
        if let Some(&id) = self.by_value.find(hash, matches) {
            return id as usize;
        }
        let id = u32::try_from(self.by_id.len()).expect("fewer than 2^32 lists");
        self.by_id.push(list.into());
        self.by_value.insert_unique(hash, id, |&id| {
            FxBuildHasher.hash_one(&self.by_id[id as usize])
        });
        id as usize
    }
}

/// The types of a compile, for its target: one table, which a compile of
/// the same target keeps while it reuses results made with it.
#[derive(Clone)]
pub struct Types {
    pub target: &'static Machine,
    pub usize: TypeId, // as wide as a pointer of the target
    types: Vec<Entry>,
    ids: FxHashMap<Type, TypeId>,
    #[cfg(feature = "incremental")]
    previous: FxHashMap<DeclarationCopy, SavedDefinition>,
    /// The immediate target of a distinct type, a struct's fields or
    /// an enum's payloads (`None` for a case without one) in this compile.
    declared_parts: FxHashMap<DeclarationCopy, Box<[Option<TypeId>]>>,
    /// Each implementation's functions, in its interface's order, by
    /// `ImplementationId`; the checker adds one at the first conversion of
    /// a reference to its struct to a reference to its interface.
    implementations: InternedLists<DeclarationCopy>,
    /// Each list of `const` arguments, by `ConstArguments`, the empty one
    /// first.
    argument_lists: InternedLists<ConstArgument>,
}

impl Types {
    /// The fixed types alone, each at its `TypeId` constant, and `usize`,
    /// for `target`.
    pub fn new(target: &'static Machine) -> Types {
        let mut types = Types {
            target,
            usize: TypeId::INVALID,
            types: Vec::new(),
            ids: FxHashMap::default(),
            #[cfg(feature = "incremental")]
            previous: FxHashMap::default(),
            declared_parts: FxHashMap::default(),
            implementations: InternedLists::default(),
            argument_lists: InternedLists::default(),
        };
        types.const_arguments(&[]);
        for ty in builtin::FIXED {
            types.intern(ty.clone());
        }
        types.usize = types.intern(Type::Integer(Integer {
            signed: false,
            bits: target.pointer_bits,
        }));
        types
    }

    /// The id of the list of `const` arguments `list`, made the first time
    /// it is seen.
    pub fn const_arguments(&mut self, list: &[ConstArgument]) -> ConstArguments {
        ConstArguments::from_index(self.argument_lists.intern(list))
    }

    /// What the list `arguments` holds.
    pub fn arguments(&self, arguments: ConstArguments) -> &[ConstArgument] {
        &self.argument_lists.by_id[arguments.index()]
    }

    /// The argument for a bare type parameter of this declaration.
    pub fn bound_type(&self, copy: DeclarationCopy, slot: TypeId) -> Option<TypeId> {
        let Type::Parameter { definition, place } = *self.identity(slot) else {
            return None;
        };
        if definition != copy.definition {
            return None;
        }
        let ConstArgument::Type(given) = self.arguments(copy.arguments)[place as usize] else {
            unreachable!("a type parameter is given a type")
        };
        Some(given)
    }

    /// `name<T, 3>`: the function `name` of the copy made for `arguments`,
    /// each type as `name_of` names its declaration or type parameter
    /// (`Naming`), each value as Peeper
    /// text; `name` alone without `const` arguments.
    pub fn copy_text<N: fmt::Display>(
        &self,
        name: String,
        arguments: ConstArguments,
        name_of: impl Fn(Naming) -> N + Copy,
    ) -> String {
        let given = self.arguments(arguments);
        if given.is_empty() {
            return name;
        }
        let texts: Vec<String> = (given.iter())
            .map(|argument| self.argument_text(argument, name_of))
            .collect();
        format!("{name}<{}>", texts.join(", "))
    }

    /// `argument` as `copy_text` writes it: a type as `name_of` names its
    /// declaration, a value as Peeper text.
    pub fn argument_text<N: fmt::Display>(
        &self,
        argument: &ConstArgument,
        name_of: impl Fn(Naming) -> N + Copy,
    ) -> String {
        match argument {
            ConstArgument::Type(ty) => self.text(*ty, name_of),
            ConstArgument::Value(value) => self.value_text(value).to_string(),
        }
    }

    /// `value` as Peeper text: `_` when each copy gives it, as `[_]` is
    /// written.
    fn value_text<'v>(&'v self, value: &'v CheckedConstant) -> impl Display + 'v {
        fmt::from_fn(move |out| match value {
            CheckedConstant::Known(Constant { ty, value }) => {
                write!(out, "{}", value_text(value, self, *ty))
            }
            CheckedConstant::PerCopy(_) => out.write_str("_"),
        })
    }

    /// Partial signatures still help diagnostics, but cannot be called.
    pub fn function_signature(&self, ty: TypeId) -> Option<FunctionSignature> {
        let Type::Function {
            parameters, result, ..
        } = &self[ty]
        else {
            return None;
        };
        (*result != TypeId::INVALID && !parameters.contains(&TypeId::INVALID))
            .then_some(FunctionSignature(ty))
    }

    pub fn parameters_and_result(&self, signature: FunctionSignature) -> (&[TypeId], TypeId) {
        let Type::Function {
            parameters, result, ..
        } = &self[signature.ty()]
        else {
            unreachable!("only functions have signatures")
        };
        (parameters, *result)
    }

    /// The parameters a reference returned by a function of type `signature`
    /// may point into.
    pub fn origins(&self, signature: FunctionSignature) -> &[u32] {
        match &self[signature.ty()] {
            Type::Function { origins, .. } => origins,
            // No origins would let a returned reference dangle unseen.
            _ => unreachable!("a call to a function with a signature error is not lowered"),
        }
    }

    /// Look up a declaration by its name and arguments. Its definition
    /// can change between compiles without changing this key.
    pub fn named(&mut self, definition: DefId, arguments: ConstArguments) -> TypeId {
        self.intern(Type::Named {
            definition,
            arguments,
            underlying: None,
        })
    }

    /// The name used for equality, inference and method ownership.
    pub fn identity(&self, id: TypeId) -> &Type {
        self.written(self.real(id))
    }

    /// `p.x` follows one pointer, even for a distinct type over a pointer.
    pub fn field_owner(&self, ty: TypeId) -> TypeId {
        self[ty].pointee().unwrap_or(ty)
    }

    /// `p.F()` keeps a distinct type's own methods. Only a pointer or
    /// reference itself passes its target as `self`.
    pub fn method_target(&self, ty: TypeId) -> Option<TypeId> {
        self.identity(ty).pointee()
    }

    /// Aliases bind to an identity. Distinct types bind to a flattened
    /// base, so at most one of each precedes the actual value.
    #[inline]
    fn value_entry(&self, id: TypeId) -> &Entry {
        let mut entry = &self.types[id.0 as usize];
        while let Type::Alias { real, .. }
        | Type::Named {
            underlying: Some(real),
            ..
        } = entry.ty
        {
            entry = &self.types[real.0 as usize];
        }
        entry
    }

    /// The type accepted by `Name::(value)`. A second distinct name
    /// wraps the first name, even if both ultimately hold an integer.
    pub fn distinct_target(&self, id: TypeId) -> Option<TypeId> {
        let ty = self.identity(id);
        ty.underlying()?;
        let [Some(target)] = self.declared_part_types(ty) else {
            unreachable!("a distinct declaration has one target")
        };
        Some(*target)
    }

    /// Keep the immediate dependency for incremental checks. Flatten the
    /// representation so looking up a value never walks a chain of names.
    pub fn define_distinct(&mut self, named: TypeId, target: TypeId) {
        let real = self.real(target);
        let base = self.written(real).underlying().unwrap_or(real);
        let entry = &mut self.types[named.0 as usize];
        let Type::Named { underlying, .. } = &mut entry.ty else {
            unreachable!("only a type name can be defined")
        };
        *underlying = Some(base);
        self.define_declared(named, Box::new([Some(target)]), None);
    }

    /// The id of `ty`, made the first time `ty` is seen. A type's parts are
    /// never aliases: only a whole type names one, for messages, so a type
    /// is one id however its parts were written, and an alias of an alias is
    /// one of that alias's type (`real` takes one step). A signature's
    /// parts are whole types, each as its parameter or result is written,
    /// so its own are kept (`same` looks through them).
    pub fn intern(&mut self, ty: Type) -> TypeId {
        if let Some(&id) = self.ids.get(&ty) {
            return id;
        }
        // Only a type whose parts are not aliases is kept, so one found
        // above needs no look.
        if !matches!(ty, Type::Function { .. })
            && self.parts(&ty).any(|part| self.real(part) != part)
        {
            let parts = self.parts(&ty).map(|part| self.real(part)).collect();
            return self.with_parts(ty, parts);
        }
        let id = TypeId(u32::try_from(self.types.len()).expect("fewer than 2^32 types"));
        // A type parameter or undecided, or a part or value of it is open.
        let open = matches!(ty, Type::Parameter { .. } | Type::Undecided)
            || self.parts(&ty).any(|part| self.is_open(part))
            || self.values(&ty).any(|value| self.value_open(value));
        self.types.push(Entry {
            ty: ty.clone(),
            open,
            representation: OnceCell::new(),
        });
        self.ids.insert(ty, id);
        id
    }
}

#[cfg(feature = "incremental")]
impl Types {
    /// Keep the interned names. A definition becomes visible again only
    /// when the checker accepts its result. Other layouts depend on those
    /// definitions and will be computed on demand.
    pub fn begin_reuse(&mut self) {
        self.previous.clear();
        self.previous.reserve(self.declared_parts.len());
        for entry in &mut self.types {
            let representation = entry.representation.take();
            let Some(definition) = entry.ty.definition() else {
                continue;
            };
            let arguments = entry.ty.arguments();
            let copy = DeclarationCopy {
                definition,
                arguments,
            };
            let Some(parts) = self.declared_parts.remove(&copy) else {
                continue;
            };
            let name = Type::Named {
                definition,
                arguments,
                underlying: None,
            };
            let saved = SavedDefinition {
                ty: mem::replace(&mut entry.ty, name),
                parts,
                representation,
            };
            self.previous.insert(copy, saved);
        }
    }

    /// Restore the parts and placement together with the checked declaration.
    pub fn reuse_definition(&mut self, copy: DeclarationCopy) {
        if let Some(saved) = self.previous.remove(&copy) {
            let named = self.named(copy.definition, copy.arguments);
            self.types[named.0 as usize].ty = saved.ty;
            self.define_declared(named, saved.parts, saved.representation);
        }
    }
}

impl Types {
    /// The types a value of `id` holds or names, one level down: its parts,
    /// an alias's type among them, a struct's fields and an enum's payloads.
    /// A walk over them that remembers what it met meets each type it can
    /// reach once.
    pub fn reached(&self, id: TypeId) -> impl Iterator<Item = TypeId> + '_ {
        let written = self.written(id);
        self.parts(written)
            .chain(self.declared_part_types(written).iter().flatten().copied())
    }

    /// The type of each part of a value of `id`, in order (`part`).
    pub fn part_types(&self, id: TypeId) -> impl Iterator<Item = Option<TypeId>> + '_ {
        (0..).map_while(move |index| self.part(&self[id], index))
    }

    /// The type of each field of a value of `id`, laid out as a record: a
    /// struct's, a tuple's or a range's, in order.
    pub fn field_types(&self, id: TypeId) -> impl Iterator<Item = TypeId> + '_ {
        (self.part_types(id)).map(|field| field.expect("a field has a type"))
    }

    /// Part `index` of a value of the type `ty`: `None` past its last part;
    /// else the type of a struct's, a tuple's or a range's field, or the
    /// payload of an enum's or an optional's case, `None` for a case without
    /// one.
    pub(crate) fn part(&self, ty: &Type, index: usize) -> Option<Option<TypeId>> {
        match ty {
            Type::Tuple { parts } => parts.get(index).copied().map(Some),
            &Type::Range { element } => {
                (self.range_fields(element)?.get(index)).map(|&(_, ty)| Some(ty))
            }
            // Cases at `layout::OPTIONAL_NONE`, then `layout::OPTIONAL_HOLDS`.
            &Type::Optional { value } => [None, Some(self.real(value))].get(index).copied(),
            _ => self.declared_part_types(ty).get(index).copied(),
        }
    }

    /// Parts kept with a declaration. A distinct type names one target,
    /// a struct names its fields and an enum names its payloads.
    pub fn declared_part_types(&self, ty: &Type) -> &[Option<TypeId>] {
        match *ty {
            Type::Named {
                definition,
                arguments,
                underlying: Some(_),
            }
            | Type::Struct {
                definition,
                arguments,
            }
            | Type::Enum {
                definition,
                arguments,
            } => {
                &self.declared_parts[&DeclarationCopy {
                    definition,
                    arguments,
                }]
            }
            _ => &[],
        }
    }

    /// Aliases and distinct types share the underlying layout. A missing
    /// layout can become available later as its parts are checked.
    #[inline]
    pub fn representation(&self, id: TypeId) -> Option<&layout::Representation> {
        let entry = self.value_entry(id);
        if let Some(layout) = entry.representation.get() {
            return Some(layout);
        }
        let layout = layout::represent(self, &entry.ty)?;
        Some(entry.representation.get_or_init(|| layout))
    }

    /// The checker supplies a declaration's own layout after checking its limits.
    fn define_declared(
        &mut self,
        named: TypeId,
        parts: Box<[Option<TypeId>]>,
        representation: Option<layout::Representation>,
    ) {
        let entry = &mut self.types[named.0 as usize];
        let copy = DeclarationCopy {
            definition: entry
                .ty
                .definition()
                .expect("a declared type has a declaration"),
            arguments: entry.ty.arguments(),
        };
        self.declared_parts.insert(copy, parts);
        if let Some(layout) = representation {
            entry.representation = OnceCell::from(layout);
        }
    }

    /// Whether `a` and `b` are one type, aliases looked through: for two
    /// signatures, in each parameter and the result too (`intern`).
    pub fn same(&self, a: TypeId, b: TypeId) -> bool {
        let (a, b) = (self.real(a), self.real(b));
        if a == b {
            return true;
        }
        let (
            Type::Function {
                parameters: a_parameters,
                result: a_result,
                origins: a_origins,
                variadic: a_variadic,
            },
            Type::Function {
                parameters: b_parameters,
                result: b_result,
                origins: b_origins,
                variadic: b_variadic,
            },
        ) = (self.written(a), self.written(b))
        else {
            return false;
        };
        a_parameters.len() == b_parameters.len()
            && (a_parameters.iter().zip(b_parameters.iter())).all(|(&a, &b)| self.same(a, b))
            && self.same(*a_result, *b_result)
            && a_origins == b_origins
            && a_variadic == b_variadic
    }

    /// `Some(whether one is mutable)` for a type whose values hold loans: a
    /// reference, a slice, an owned interface (on the value it took), or a
    /// struct, array or enum with one in a field, element or payload,
    /// however deep. An empty array holds none, as `holders_in` counts.
    pub fn holds_loans(&self, id: TypeId) -> Option<bool> {
        match self.representation(id) {
            Some(
                &layout::Representation::Record {
                    holders,
                    mutable_holder,
                    ..
                }
                | &layout::Representation::Variants {
                    holders,
                    mutable_holder,
                    ..
                },
            ) => (holders > 0).then_some(mutable_holder),
            Some(&layout::Representation::Repeat { count: Some(0), .. }) => None,
            Some(&layout::Representation::Repeat { base, .. }) => self.holds_loans(base),
            Some(
                layout::Representation::Register(_)
                | layout::Representation::TwoWords { .. }
                | layout::Representation::Nothing,
            )
            | None => self[id].own_loan(),
        }
    }

    /// A mutable view can carry a loan back to the caller only if its
    /// target can hold one. Inspect only parts with mutable loans.
    pub fn can_store_loan(&self, id: TypeId) -> bool {
        match self[id] {
            Type::Reference { mutable, target }
            | Type::Slice {
                mutable,
                element: target,
            } => {
                mutable
                    && (self.representation(target).is_none() || self.holds_loans(target).is_some())
            }
            _ if self.holds_loans(id) != Some(true) => false,
            Type::Interface { .. } | Type::InterfaceReference { .. } => true,
            Type::Array { element, .. } => self.can_store_loan(element),
            _ => self
                .part_types(id)
                .flatten()
                .any(|part| self.can_store_loan(part)),
        }
    }

    /// How many references, slices, interface references and owned
    /// interfaces a value of the type `id` is: one for each, its fields' for
    /// a struct, its elements' for an array, each case's payload's for an
    /// enum, as no other type holds one. Not past `usize`.
    pub fn holders_in(&self, id: TypeId) -> usize {
        match self.representation(id) {
            Some(
                &layout::Representation::Record { holders, .. }
                | &layout::Representation::Variants { holders, .. },
            ) => holders,
            Some(&layout::Representation::Repeat { base, count }) => {
                let count = count.expect("only a type whose lengths are all known is laid out");
                usize::try_from(count)
                    .unwrap_or(usize::MAX)
                    .saturating_mul(self.holders_in(base))
            }
            Some(
                layout::Representation::Register(_)
                | layout::Representation::TwoWords { .. }
                | layout::Representation::Nothing,
            )
            | None => usize::from(self[id].own_loan().is_some()),
        }
    }

    /// Whether borrowing a place of type `place` as `borrow` lends again the
    /// elements of the slice there: a slice borrowed as a slice, not as
    /// `&[]T`, which lends the slice itself.
    pub fn lends_slice_elements(&self, place: TypeId, borrow: TypeId) -> bool {
        matches!(
            (&self[place], &self[borrow]),
            (Type::Slice { .. }, Type::Slice { .. })
        )
    }

    /// The cases of the built-in type `id`, in case order, as a pattern
    /// writes each; `None` for a type without cases of its own (a declared
    /// type's cases are named in its declaration).
    pub fn builtin_cases(&self, id: TypeId) -> Option<&'static [&'static str]> {
        match self[id] {
            // At `layout::OPTIONAL_NONE`, then `layout::OPTIONAL_HOLDS`.
            Type::Optional { .. } => Some(&["none", "?_"]),
            _ => None,
        }
    }

    /// How many values a value of the type `id` can be, when they can be
    /// listed one by one: `bool`'s two, an integer's every bit pattern.
    /// `None` for any other type, whose values only `_` or a name covers.
    pub fn value_count(&self, id: TypeId) -> Option<u128> {
        match self[id] {
            Type::Bool => Some(2),
            Type::Integer(integer) if integer.bits < 128 => Some(1 << integer.bits),
            _ => None,
        }
    }

    /// Whether a value of the type `id` copies when used by value: numbers,
    /// `bool`, `&cstr`, shared references and slices, raw pointers, ranges, and arrays and tuples
    /// of values that copy. Any other value moves, and the variable it moved from is
    /// unusable until set again.
    #[deny(
        clippy::wildcard_enum_match_arm,
        clippy::match_wildcard_for_single_variants
    )]
    pub fn is_copy(&self, id: TypeId) -> bool {
        match self[id] {
            Type::Bool
            | Type::Integer(_)
            | Type::Float(_)
            | Type::CString
            | Type::Str
            | Type::RawPointer { .. }
            | Type::Range { .. } => true,
            Type::Reference { mutable, .. }
            | Type::Slice { mutable, .. }
            | Type::InterfaceReference { mutable, .. } => !mutable,
            Type::Array { .. } => {
                let Some(&layout::Representation::Repeat { base, .. }) = self.representation(id)
                else {
                    unreachable!("an array is a repeat")
                };
                self.is_copy(base)
            }
            Type::Optional { value } => self.is_copy(value),
            Type::Tuple { .. } => self.parts(&self[id]).all(|part| self.is_copy(part)),
            // A struct or enum still moves before its layout is known.
            // Indexing above already follows a distinct type to its base.
            Type::Named { .. }
            | Type::Struct { .. }
            | Type::Enum { .. }
            | Type::Interface { .. } => false,
            Type::Parameter { .. } | Type::Undecided => true,
            Type::Invalid | Type::Void | Type::Never | Type::Function { .. } => true,
            Type::Alias { .. } => unreachable!("indexing `Types` looks through aliases"),
        }
    }

    /// Whether the type `id` is open (`Entry`): what depends on its type
    /// parameters, each copy decides.
    pub fn is_open(&self, id: TypeId) -> bool {
        self.types[id.0 as usize].open
    }

    /// Whether one of `arguments` is an open type (`is_open`).
    pub fn arguments_open(&self, arguments: ConstArguments) -> bool {
        (self.arguments(arguments).iter()).any(|argument| match argument {
            ConstArgument::Type(part) => self.is_open(*part),
            ConstArgument::Value(value) => self.value_open(value),
        })
    }

    /// Whether `value` is open: each copy gives it, as no copy holds a
    /// value it does not know, or its type is open.
    fn value_open(&self, value: &CheckedConstant) -> bool {
        match value {
            CheckedConstant::Known(constant) => self.is_open(constant.ty),
            CheckedConstant::PerCopy(_) => true,
        }
    }

    /// The type of the kind `shape` with `parts` in place of its own, in
    /// the order `parts` gives them.
    #[deny(
        clippy::wildcard_enum_match_arm,
        clippy::match_wildcard_for_single_variants
    )]
    fn with_parts(&mut self, shape: Type, parts: Vec<TypeId>) -> TypeId {
        let mut parts = parts.into_iter();
        let mut next = || {
            parts
                .next()
                .expect("a part for each of the shape's (`parts`)")
        };
        match shape {
            Type::Function { .. } => unreachable!("function signatures keep their written types"),
            Type::Named {
                definition: named,
                arguments: given,
                ..
            } => {
                let given: Vec<ConstArgument> = (self.arguments(given).iter())
                    .map(|argument| match argument {
                        ConstArgument::Type(_) => ConstArgument::Type(next()),
                        value @ ConstArgument::Value(_) => value.clone(),
                    })
                    .collect();
                let arguments = self.const_arguments(&given);
                self.named(named, arguments)
            }
            Type::Alias { definition, .. } => self.alias(definition, next()),
            Type::Array { length, .. } => {
                let element = next();
                self.intern(Type::Array { element, length })
            }
            Type::Range { .. } => {
                let element = next();
                self.range(element).unwrap_or(TypeId::UNDECIDED)
            }
            Type::Reference { mutable, .. } => {
                let target = next();
                self.intern(Type::Reference { mutable, target })
            }
            Type::Slice { mutable, .. } => {
                let element = next();
                self.intern(Type::Slice { mutable, element })
            }
            Type::RawPointer { target: Some(_) } => {
                let target = Some(next());
                self.intern(Type::RawPointer { target })
            }
            Type::InterfaceReference { mutable, .. } => {
                let interface = next();
                self.intern(Type::InterfaceReference { mutable, interface })
            }
            Type::Optional { .. } => {
                let value = next();
                self.intern(Type::Optional { value })
            }
            Type::Tuple { parts } => {
                let parts = parts.iter().map(|_| next()).collect();
                self.intern(Type::Tuple { parts })
            }
            Type::Invalid
            | Type::Parameter { .. }
            | Type::Undecided
            | Type::Void
            | Type::Never
            | Type::Bool
            | Type::Integer(_)
            | Type::Float(_)
            | Type::CString
            | Type::Str
            | Type::RawPointer { target: None } => {
                unreachable!("a type without parts is never made again from them")
            }
            Type::Struct { .. } | Type::Enum { .. } | Type::Interface { .. } => {
                unreachable!("a declared type is defined in place, not made from its parts")
            }
        }
    }

    /// Puts in `found`, at each place, the type `actual` gives for the type
    /// parameter of `definition` there (`Type::Parameter`) where `pattern`,
    /// the type of a parameter of `definition`'s own check, names it: the
    /// part of `actual` in its place. A place already found keeps its type;
    /// a part of another kind finds nothing, and the call reports the
    /// mismatch; one only of another mutability or length still finds it,
    /// so the call reports what is wrong with the type it found. A
    /// reference to an array, `&[3]i32`, given for a slice, `&[]T`, gives
    /// its element. An undecided part (`Type::Undecided`), as `t[0]` of a
    /// `t: T` in a generic body, leaves each parameter its pattern names
    /// undecided: each copy finds it.
    pub fn find_parameters(
        &self,
        pattern: TypeId,
        actual: TypeId,
        definition: DefId,
        found: &mut [Option<TypeId>],
    ) {
        if !self.is_open(pattern) {
            return;
        }
        let actual = self.real(actual);
        let mut part = |pattern: TypeId, actual: TypeId| {
            source::grow_stack(|| self.find_parameters(pattern, actual, definition, found));
        };
        match (self.identity(pattern), self.written(actual)) {
            (
                &Type::Parameter {
                    definition: of,
                    place,
                },
                _,
            ) => {
                if of == definition
                    && let Some(slot) = found.get_mut(place as usize)
                {
                    slot.get_or_insert(actual);
                }
            }
            (Type::Undecided, _) => {}
            (_, Type::Undecided) => {
                let named = self.parameters_named(pattern, definition, found.len());
                for (slot, named) in found.iter_mut().zip(named) {
                    if named {
                        slot.get_or_insert(TypeId::UNDECIDED);
                    }
                }
            }
            (&Type::Slice { element, .. }, &Type::Reference { target, .. }) => {
                if let Type::Array { element: given, .. } = self[target] {
                    part(element, given);
                }
            }
            (pattern, actual) if Self::same_kind(pattern, actual) => {
                // A function's result comes first: parameters of another
                // count still pair it with the result.
                for (pattern, actual) in self.parts(pattern).zip(self.parts(actual)) {
                    part(pattern, actual);
                }
            }
            _ => {}
        }
    }

    /// Which of the first `count` type parameters of `definition`, by place,
    /// the type `ty` names: what it finds matched against itself.
    pub fn parameters_named(&self, ty: TypeId, definition: DefId, count: usize) -> Vec<bool> {
        let mut named = vec![None; count];
        self.find_parameters(ty, ty, definition, &mut named);
        named.iter().map(Option::is_some).collect()
    }

    /// Whether some copy could make the types `a` and `b` the same: they
    /// are, or they differ only where one has a type each copy decides
    /// (`is_decided_per_copy`). Each such part is matched alone, so `T`
    /// against `i32` in one place and `bool` in another still could.
    pub fn could_be_same(&self, a: TypeId, b: TypeId) -> bool {
        let (a, b) = (self.real(a), self.real(b));
        if a == b || self.written(a).is_decided_per_copy() || self.written(b).is_decided_per_copy()
        {
            return true;
        }
        if !self.is_open(a) && !self.is_open(b) {
            return false;
        }
        let (a, b) = (self.written(a), self.written(b));
        // All but the parts and values, and their count, must be the same; a
        // kind left out here is compared by its parts and values alone, which
        // can only miss an error a copy then reports, never make one up.
        let same_rest = Self::same_kind(a, b)
            && match (a, b) {
                (
                    Type::Function { variadic, .. },
                    Type::Function {
                        variadic: given, ..
                    },
                ) => variadic == given,
                (
                    Type::Reference { mutable, .. }
                    | Type::Slice { mutable, .. }
                    | Type::InterfaceReference { mutable, .. },
                    Type::Reference { mutable: given, .. }
                    | Type::Slice { mutable: given, .. }
                    | Type::InterfaceReference { mutable: given, .. },
                ) => mutable == given,
                _ => true,
            };
        // A value each copy gives is of one type, so some copy gives the other.
        let values_could_be_same = (self.values(a).zip(self.values(b))).all(|pair| match pair {
            (CheckedConstant::PerCopy(_), _) | (_, CheckedConstant::PerCopy(_)) => true,
            (a, b) => a == b,
        });
        same_rest
            && values_could_be_same
            && self.parts(a).count() == self.parts(b).count()
            && (self.parts(a).zip(self.parts(b)))
                .all(|(a, b)| source::grow_stack(|| self.could_be_same(a, b)))
    }

    /// Whether `a` and `b` are of one kind, so their parts (`parts`) pair up
    /// in order: a struct and its name are one kind when of one declaration.
    fn same_kind(a: &Type, b: &Type) -> bool {
        match (a, b) {
            (
                Type::Named { definition, .. }
                | Type::Struct { definition, .. }
                | Type::Enum { definition, .. },
                Type::Named {
                    definition: given, ..
                }
                | Type::Struct {
                    definition: given, ..
                }
                | Type::Enum {
                    definition: given, ..
                },
            ) => definition == given,
            _ => mem::discriminant(a) == mem::discriminant(b),
        }
    }

    /// The types the type `ty` is made of, in order, a function's result
    /// first: where a type parameter in it can stand. A struct's fields are
    /// not among them: its type arguments decide them.
    #[deny(
        clippy::wildcard_enum_match_arm,
        clippy::match_wildcard_for_single_variants
    )]
    fn parts<'a>(&'a self, ty: &'a Type) -> impl Iterator<Item = TypeId> + 'a {
        let mut signatures: &[InterfaceMethod] = &[];
        let (first, rest, arguments): (Option<TypeId>, &[TypeId], &[ConstArgument]) = match ty {
            Type::Invalid
            | Type::Parameter { .. }
            | Type::Undecided
            | Type::Void
            | Type::Never
            | Type::Bool
            | Type::Integer(_)
            | Type::Float(_)
            | Type::CString
            | Type::Str
            | Type::RawPointer { target: None } => (None, &[], &[]),
            Type::Function {
                parameters, result, ..
            } => (Some(*result), parameters, &[]),
            Type::Named { arguments, .. }
            | Type::Struct { arguments, .. }
            | Type::Enum { arguments, .. } => (None, &[], self.arguments(*arguments)),
            Type::Interface { methods, .. } => {
                signatures = methods;
                (None, &[], &[])
            }
            Type::Tuple { parts } => (None, parts, &[]),
            Type::Alias { real: part, .. }
            | Type::Array { element: part, .. }
            | Type::Range { element: part }
            | Type::Reference { target: part, .. }
            | Type::Slice { element: part, .. }
            | Type::InterfaceReference {
                interface: part, ..
            }
            | Type::RawPointer { target: Some(part) }
            | Type::Optional { value: part } => (Some(*part), &[], &[]),
        };
        let types = arguments.iter().filter_map(|argument| match argument {
            ConstArgument::Type(part) => Some(*part),
            ConstArgument::Value(_) => None,
        });
        first
            .into_iter()
            .chain(rest.iter().copied())
            .chain(types)
            .chain(signatures.iter().map(|method| method.function().ty()))
    }

    /// The values the type `ty` is made of, in order: an array's length, a
    /// struct's `const` arguments. Each is the same kind of hole wherever it
    /// stands (`CheckedConstant::PerCopy`), so what is open and what could
    /// be the same reads them alike for every kind.
    fn values<'a>(&'a self, ty: &'a Type) -> impl Iterator<Item = &'a CheckedConstant> + 'a {
        let (length, arguments): (Option<&CheckedConstant>, &[ConstArgument]) = match ty {
            Type::Array { length, .. } => (Some(length), &[]),
            Type::Named { arguments, .. }
            | Type::Struct { arguments, .. }
            | Type::Enum { arguments, .. } => (None, self.arguments(*arguments)),
            _ => (None, &[]),
        };
        let values = arguments.iter().filter_map(|argument| match argument {
            ConstArgument::Type(_) => None,
            ConstArgument::Value(value) => Some(value),
        });
        length.into_iter().chain(values)
    }

    /// Writes the type `id` itself to `out`, aliases looked through: `u8`,
    /// `fn(i32) -> bool`, a named type by its name. Into one text, so a type
    /// nested as deep as the source does costs its length, not its square.
    #[deny(
        clippy::wildcard_enum_match_arm,
        clippy::match_wildcard_for_single_variants
    )]
    // TODO: simplify later
    fn write_real_text<N: fmt::Display>(
        &self,
        out: &mut String,
        id: TypeId,
        name_of: impl Fn(Naming) -> N + Copy,
    ) {
        let id = self.real(id);
        match self.written(id) {
            Type::Invalid => out.push_str("{invalid}"),
            Type::Void => out.push_str("void"),
            Type::Never => out.push_str("never"),
            Type::Bool | Type::Float(_) | Type::CString | Type::Str => {
                let (text, _) = builtin::NAMED
                    .iter()
                    .find(|&&(_, named)| named == id)
                    .expect("in `NAMED`");
                // A text type is the view, written behind `&`.
                if let Type::CString | Type::Str = self[id] {
                    out.push('&');
                }
                out.push_str(text);
            }
            Type::Integer(integer) => _ = write!(out, "{integer}"),
            Type::Function {
                parameters,
                result,
                variadic,
                ..
            } => {
                out.push_str("fn(");
                for (index, &parameter) in parameters.iter().enumerate() {
                    if index > 0 {
                        out.push_str(", ");
                    }
                    let parameter = if *variadic
                        && index + 1 == parameters.len()
                        && let Type::Slice { mutable, element } = self[parameter]
                    {
                        out.push_str(if mutable { "...mut " } else { "..." });
                        element
                    } else {
                        parameter
                    };
                    self.write_real_text(out, parameter, name_of);
                }
                out.push(')');
                if *result != TypeId::VOID {
                    out.push_str(" -> ");
                    self.write_real_text(out, *result, name_of);
                }
            }
            // A generic struct's copy as written: `Box<i32>`.
            Type::Named {
                definition,
                arguments,
                ..
            }
            | Type::Struct {
                definition,
                arguments,
            }
            | Type::Enum {
                definition,
                arguments,
            } => {
                let name = name_of(Naming::Declaration(*definition)).to_string();
                out.push_str(&self.copy_text(name, *arguments, name_of));
            }
            Type::Interface { definition, .. } => {
                _ = write!(out, "{}", name_of(Naming::Declaration(*definition)));
            }
            Type::Parameter { definition, place } => {
                let parameter = Naming::Parameter {
                    definition: *definition,
                    place: *place,
                };
                _ = write!(out, "{}", name_of(parameter));
            }
            Type::Undecided => out.push('_'),
            Type::Array { .. } => {
                let mut base = id;
                while let Type::Array { element, length } = &self[base] {
                    _ = write!(out, "[{}]", self.value_text(length));
                    base = *element;
                }
                self.write_real_text(out, base, name_of);
            }
            Type::Tuple { parts } => {
                out.push('(');
                for (index, &part) in parts.iter().enumerate() {
                    if index > 0 {
                        out.push_str(", ");
                    }
                    source::grow_stack(|| self.write_real_text(out, part, name_of));
                }
                // `(A)` would read as `A` grouped.
                if parts.len() == 1 {
                    out.push(',');
                }
                out.push(')');
            }
            Type::Range { element, .. } => {
                _ = write!(out, "{}[", builtin::RANGE);
                self.write_real_text(out, *element, name_of);
                out.push(']');
            }
            // References, slices and pointers nest as deep as the source does.
            Type::Optional { value } => {
                out.push('?');
                self.write_real_text(out, *value, name_of);
            }
            Type::Reference { mutable, target }
            | Type::InterfaceReference {
                mutable,
                interface: target,
            } => {
                out.push_str(if *mutable { "&mut " } else { "&" });
                source::grow_stack(|| self.write_real_text(out, *target, name_of));
            }
            Type::Slice { mutable, element } => {
                out.push_str(if *mutable { "&mut []" } else { "&[]" });
                source::grow_stack(|| self.write_real_text(out, *element, name_of));
            }
            Type::RawPointer { target: None } => out.push_str("rawptr"),
            Type::RawPointer {
                target: Some(target),
            } => {
                out.push('*');
                source::grow_stack(|| self.write_real_text(out, *target, name_of));
            }
            Type::Alias { .. } => unreachable!("`real` looks through aliases"),
        }
    }
}

impl Index<TypeId> for Types {
    type Output = Type;

    /// The value's shape. Use `identity` to ask which type owns it.
    fn index(&self, id: TypeId) -> &Type {
        &self.value_entry(id).ty
    }
}

mod aliases;
mod arrays;
pub mod builtin;
mod conversions;
mod enums;
mod integers;
mod interfaces;
mod primitive;
pub mod ranges;
mod structs;
#[cfg(test)]
mod tests;

/// A constant's type and value.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Constant {
    pub ty: TypeId,
    pub value: constant::Value,
}

/// A constant as a check knows it: a `const` of a body, a `const`
/// parameter, or the value a `const` argument is given. Two `PerCopy` of
/// one type are equal: no copy is made from one (`Types::arguments_open`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CheckedConstant {
    /// Its type and value.
    Known(Constant),
    /// Only its type, in a generic declaration's own check: each copy gives
    /// the value, as it does a `const N: usize` parameter's, or `N * 2`.
    /// Read, it is `ExprKind::Undecided` of that type.
    PerCopy(TypeId),
}

/// `value`, of the type `ty`, as Peeper text: an integer in decimal, read
/// through its type's sign, when 128 bits hold it, else every limb in hex
/// (`integer_text`); a float as the shortest text that reads back as it, in
/// its own precision when it holds an `f32` exactly (a value that does not
/// shows in full); a `&str` as a `"..."` literal, a `&cstr` as `c"..."`; `none` for the null
/// address; a reference as `&` and what it refers to.
pub fn value_text<'v>(
    value: &'v constant::Value,
    types: &'v Types,
    ty: TypeId,
) -> impl Display + 'v {
    fmt::from_fn(move |out| match (value, &types[ty]) {
        (constant::Value::Bool(value), _) => write!(out, "{value}"),
        (constant::Value::Null, _) => out.write_str("none"),
        (constant::Value::Aggregate(parts), _) => write!(out, "<{} values>", parts.len()),
        (constant::Value::Reference(pointed), viewed) => {
            // A slice's elements are values of no type of their own.
            let pointed_type = viewed.pointee().unwrap_or(ty);
            write!(out, "&{}", value_text(pointed, types, pointed_type))
        }
        (constant::Value::Bytes(bytes), Type::Str) => write!(out, "\"{}\"", bytes.escape_ascii()),
        (constant::Value::Bytes(bytes), _) => write!(out, "c\"{}\"", bytes.escape_ascii()),
        (constant::Value::Float(bits), Type::Float(Float::F32))
            if f64::from(f64::from_bits(*bits) as f32) == f64::from_bits(*bits) =>
        {
            write!(out, "{}", f64::from_bits(*bits) as f32)
        }
        (constant::Value::Float(bits), _) => write!(out, "{}", f64::from_bits(*bits)),
        (constant::Value::Integer(limbs), Type::Integer(integer)) => {
            let value = match integer.bits {
                ..=128 => bigint::extend(integer.bits, integer.signed, limbs, 128),
                _ => limbs.clone(),
            };
            let [low, high, rest @ ..] = value.as_slice() else {
                unreachable!("an integer constant has at least two limbs")
            };
            let low = *low as u128 | (*high as u128) << 64;
            if !rest.iter().all(|&limb| limb == 0) {
                write!(out, "{}", constant::integer_text(&value))
            } else if integer.signed && integer.bits <= 128 {
                write!(out, "{}", low as i128)
            } else {
                write!(out, "{low}")
            }
        }
        (constant::Value::Integer(_), _) => unreachable!("an integer constant has an integer type"),
    })
}
