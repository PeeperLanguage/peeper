# Generics: open types and copies

Only the angle list declares type parameters. In
`fn New<T>(T: type, value: T) -> T` the caller supplies `T` in
parentheses, as in `New(i32, 42)`. Both occurrences name one type. There
is one slot in the copy and no runtime argument for it. A type argument
takes no modifier. Use `const` on a value parameter such as `const n: T`
to require a value known at compile time.

In `fn F<T, U>(T: type, x: U)` the caller must supply `T` there.
It can leave `U` to inference with `F(i32, true)` or spell it out with
`F::<bool>(i32, true)`. All types bind before constant values are checked,
even if a value appears first.

A generic declaration such as `fn Max<T>` or `struct Box<T>` has two checks.

1. **Its own check**, once, with no call: each type parameter stands for
   itself, `Type::Parameter { definition, place }`. It reports what is
   wrong whatever the parameters are, and an editor reads its types
   (`given: T`). Its body is never lowered.
2. **Each copy**, one per list of arguments (`Max<i32>`), re-reads the
   written declaration with the parameters bound (`resolve_global` gives
   `Symbol::TypeArgument`). A copy is checked, laid out and lowered like
   any declaration.

With `type Meters = i32`, `Max::<Meters>` and `Max::<i32>` share one
copy. The caller reads the alias and keeps its spelling for argument
errors, hover and the label on a shared error. The copy sees `i32`.
For `fn F<T>(const n: T)`, the type of `n` in the copy key also uses
the identity behind the alias. Different values of `n` still make different copies.

An alias can name a whole generic type. With `type Parcel = Box<Meters>`,
a parameter written as `Parcel` appears as `Parcel (aka Box<i32>)`.
The inner type uses its underlying name, so `Box<Meters>` and `Box<i32>`
still share one type.

## Distinct types and aliases

```peeper
type UserId u64;
type Account = UserId;
type OrderId u64;

fn UserId::Next(self) -> UserId { return self + UserId::(1); }
fn Keep<T>(T: type, x: T) -> T { return x; }

fn main() {
    let user = Keep(Account, UserId::(42));
    let next = user.Next();
    let order = next as OrderId;
}
```

`UserId` and `OrderId` occupy the same space as `u64`. Each has its own
methods and takes its own type for arithmetic. Both `user + 1` and
`user + order` are errors. Construction takes the declared target as
input. For example, with `type Customer UserId`, write `Customer::(user)`.

`Account` is another name for `UserId`. Both use the same method and the
same copy of `Keep`. Passing `OrderId` makes a separate copy. This rule
also applies inside `Box<Account>` and `Box<OrderId>`.

A constructor or explicit conversion produces a value. Borrowing that
value borrows a temporary. The usual move and lifetime rules still apply
to anything inside it.

A raw pointer can name a distinct type before its layout is known. For
example, `type Link *Link;` is valid. The checker rejects taking the address
of a value containing a loan or accessing it through a raw pointer. It
also rejects direct pointer targets such as `*&i32` and pointers to owned
interfaces, even when the interface is declared later.

## Open types

A type is **open** when it depends on a type parameter, an undecided
type or a value supplied by each copy. The type table records this at
interning time (`Types::is_open`). A call given an open argument makes
no copy. `Type::Invalid` still means an error was reported.

An open type can have a known layout. A local of type `&T` needs one
pointer and `[2]*T` needs two. Equality on `*T` compares addresses, so a
constant can compare those pointers immediately. Equality on `&T` reads
the target, so it waits until the comparison for `T` is known.

What depends on a type each copy decides (a bare `T`, or `Undecided`,
`Type::is_decided_per_copy`) is left to each copy, silently, in the own
check. A type that only holds one, as `[2]T` or `Box<T>`, is still an
array or a struct, and what is wrong for it whatever `T` is, is reported:
`-pair` or `let flag: bool = pair` for `pair: [2]T`. A slice spread copies
its elements, so spreading `&[]Box<T>` fails even before a call when
`Box` is a struct. Spreading `&[]T` waits for the element type.

| Case | Own check gives |
| --- | --- |
| `t.*`, `t.x`, `t.Name()` on a bare `T` | `Expr::UNDECIDED` (a call's arguments are checked) |
| `t[i]`, `&t[i..]` on a bare `T` | check the index and keep the operation. The element is undecided, the slice has type `&[]_` |
| a conversion that some copy makes and another refuses, such as `T` to `i64` or `&mut T` to `&i32` | `Conversion::Undecided` (`Types::could_be_same`) |
| `&Box<T>` to an interface reference | check the named type's methods and known signature parts. Build a method table only for a concrete receiver |
| an operator on a bare `T` | the operator's own result type |
| printing a bare `T`, or a reference to one | the value is left out |
| `for` over a bare `T`, or a reference to one | the body is checked as a range's, its value undecided |
| a `where` constraint on a bare `T`, a call run at compile time given an open type | not known (`None`) |
| `x...` of a bare `T` in `[ ... ]` with no array type, or a `...` argument | the array literal's length is each copy's count (`ArrayLength::PerCopy`, written `[_]i32`): its element type is checked once, and its `.len` is undecided; a `...` argument still lends it as the parameter's slice; `[ ... ]` given `[N]E` keeps that type, and more than `N` values counted now is reported |
| a `const` parameter's value, or a `const` worked out from one (`N * 2`) | `semantic_types::CheckedConstant::PerCopy`: its type is known; read, it is `ExprKind::Undecided` of that type; given to a `const` parameter, `ConstArgument::Value` holds it, which makes the arguments open, so no copy is made; a value of a type each copy gives, as `3` for a `const n: T`, is one too. A call finds `T` from a `const n: T` argument as from any other, and checks the value as that type |
| a field of `Box<T>` | the written field type, re-read with `T` bound (`part_types_given`) |

An open struct, such as `Box<T>` inside a generic body, stays
`Type::Named`: it has no copy and no layout, since its size is each copy's.

In `size_of(T) + first(7, xs[i])` with a fixed array and a fully typed
`first`, computing the index needs `i`. Only the interpreter can tell
whether `first` reads that element. It checks this when the whole constant
can run. A direct calculation such as `n + 1` still needs `n` immediately.

The declaration's checked fields or enum payloads are part of its
fingerprint. Given open arguments, the checker shares the resolved parts
and their reads for one compile. Each caller inherits those reads. When
checking the parts produces a diagnostic or records a nested generic
use, the caller also records where it used that type. This
preserves the path to an error inside a nested type.

When reporting errors, the checker starts at each declaration's own
signature and body. It follows uses through live copies, including uses
that make a method table. Removing the last caller silences a cached
copy even if it calls itself. A concrete body supplies its own call sites.
An open field or payload inherits the first live site that required its
parent. Preparing a body for constant evaluation adds no source use.

## Finding type arguments

A call finds `<T>` by matching types, not syntax: each parameter's type in
the function's own type is the pattern, the argument's type the actual
(`Types::find_parameters`). `Box<T>` against `Box<i32>`, `&[]T` against
`&[3]i32` and nested copies all find `T` the same way.

The expected result type does not supply missing type arguments. For
`fn Zero<T>() -> T`, write `let x: i32 = Zero::<i32>();`. The annotation
alone in `let x: i32 = Zero();` leaves `T` unknown.

An open call makes no function copy. It checks dependent parameter and
result types in the callee's scope. A bare type parameter takes its bound
value type directly. Composite types are read as written. A `const` value's
expected type includes all explicitly supplied types, even later ones. For example, if
`Make<T, U>` returns `?[1]Box<T>`, `Make::<i32, V>()` needs a checked
`Box<i32>` before the optional can be laid out, even while `V` is open.
The function's `where` and body still wait for a concrete call.

For closed arguments, a direct call and a method found by an interface
conversion ask for the same kind of check (`FunctionUse`).

- A runtime call in a generic declaration needs the exact signature,
  including loan origins. It can check that methods match an interface
  without making method copies or a table. This stays true even if another
  caller has already made those copies.
- A concrete use checks `where`, records the use and requests the body.
  This includes a closed call needed at compile time and a method needed
  to prove an interface bound.

An interface use first matches every required method signature. A missing
or incompatible method stops the conversion or bound before any method's
`where` is checked. Once the signatures match, a concrete use requests the
methods in interface order and stops at the first failed constraint.

`Checker::check_body` gets the current signature for the requested copy.
A rejected constant can invalidate a `where` check. The first reader
then rechecks the signature without scheduling a second body. Preparing
the body adds no call label or second `where` error.

Expansion stops when one branch would make more than 64 copies of one
declaration. A separate diagnostic limits total nesting to 256 copies,
even when every declaration is different.
Each new copy belongs to the expansion of the result that requested it,
even when the checker is reading a callee's signature for that result.
Reusing a copy adds no link to that chain.

Reaching a limit stops work under that root. Another caller can still
need a pending body, even through a wrapper checked earlier. The checker
follows recorded uses from that caller and resumes the shared branch in
its original request order. The first module keeps the copy and its
diagnostics. Interrupted checks stay local to this compile, including
those resumed under another caller.
