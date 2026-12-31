# Peeper compiler glossary

Look up a word from the Rust source or a compiler message. For a quick
tour, start with [compiler](#compiler). For `builder.make_place(array)`,
see [place](#place),
[make_place](#make_place) and [temporary](#temporary).

[A](#abi) · [B](#backend) · [C](#call) · [D](#dataflow) · [E](#enum) ·
[F](#field) · [G](#generic) · [H](#holder) · [I](#id) · [L](#layout) ·
[M](#make_place) · [N](#name-resolution) · [O](#offset) · [P](#parameter) ·
[R](#range) · [S](#scalar) · [T](#tag) · [V](#value) · [W](#word)

**One example to try.** Save this as `example.peep` and run `peeper run example.peep`.

```peeper
fn pair() -> [2]i32 {
    return [10, 20];
}

fn main() {
    let mut a = pair();
    let r = &a[1];
    println(r.*);
    a[1] = 30;
    println(a[1], pair()[1]);
}
```

The first line prints `20`. The second prints `30 20`. The program changed
the second element of `a`. Calling `pair()` again gives a fresh array.

| In the example | What it means |
| --- | --- |
| `[10, 20]` | An [aggregate](#aggregate) with two parts. |
| `a[1]` | The [place](#place) holding the second element. Its [value](#value) changes from `20` to `30`. |
| `&a[1]` | The program [borrows](#borrowing) that element. The array [lends](#lending) it. |
| `r` | A variable holding a [reference](#reference) to the element. |
| `r.*` | Follow the reference to reach the element. |
| `pair()[1]` | The compiler gives the returned array a [temporary](#temporary) so it can select the second element. |

## ABI

An **application binary interface** is the set of rules that let separately
compiled code work together. For example, caller and function must agree on
where to put the arguments and where to find the result.

## Address

A number that tells a running program where to find something in memory.
The compiler can describe a [place](#place) like `a[i]` before it knows
the address or even the value of `i`.

## Aggregate

One value made of several parts. An array has elements, a struct has named
fields, and a tuple has numbered parts. In `[10, 20]`, each number is a
[scalar](#scalar) and the whole array is an aggregate.

## Alignment

A rule about where a value can start in memory. A value with alignment
four must start at an address divisible by four. This can leave unused
bytes between fields, called **padding**.

## Arena

A collection where the compiler stores related items together and looks
them up by [ID](#id). For example, a function's expressions share an
[arena](../crates/base/arena/src/lib.rs). An index expression can refer
to its two children by ID.

## Argument

A value supplied in a call. In `println(r.*)`, the argument is the number
read through `r`. The name that receives an argument in a function definition
is a [parameter](#parameter).

## Array

A fixed number of elements of the same type. `[2]i32` holds two signed
32-bit integers. The first is at index `0`. Compare [slice](#slice).

## AST

The **abstract syntax tree** records how the pieces of a source file fit
together. The [parser](#parser) reads `a[1]` as one indexing operation
with two children, `a` and `1`. The [checker](#checker) works out what
`a` means and whether it supports indexing.

## Backend

The part of the compiler that turns checked operations into code for a
particular machine or tool. Peeper's [LLVM backend](../crates/backend/llvm/src/lib.rs)
writes LLVM instructions from [MIR](#mir).

## Basic block

A sequence of instructions with one way in, at the start. Execution
continues in order until the [terminator](#terminator) decides what
happens next. An `if` can send execution to two different basic blocks.

## Binding

An association between a name and what it stands for. `let r = &a[1];`
binds the name `r` to a local variable.

## Block

A group of statements inside braces, such as the code inside `main`.
One block of Peeper source can become several [basic blocks](#basic-block)
if it contains a branch or a loop.

## Body

The part of a function that says what to do when it runs. In `pair` the
body contains one `return`. The compiler also treats a constant's expression
as a body when it needs to run that expression at compile time.

## Borrowing

Using a place through a reference while the original owner keeps the
value. In `let r = &a[1];` the program borrows the second element for
reading. Move `a[1] = 30;` above `println(r.*);` and Peeper reports
`T0037` because the write would change an element that `r` still needs.

## Bounds check

A check that an index names an existing element. Replace `&a[1]` with
`&a[2]` in the example. Peeper can already see that only `0` and `1`
are valid, so it reports `T0004`. An index known only when the program
runs may need a check then.

## Builder

Code that constructs a result piece by piece. The `builder` in
[arrays::index](../crates/check/src/core/concepts/arrays.rs) is a
[ThirBuilder](../crates/check/src/core/builder.rs). It records what each
expression means while checking the function.

## Call

Asking a function to run. In `main`, `pair()` is a call. `main` is the
**caller** and `pair` is the **callee**.

## Checker

The part that asks whether the code makes sense. For `a[1]` it checks
that `a` can be indexed and that `1` is an integer. It also records the
element's type so later stages can use it.

## Class

In [MIR](#mir), the kind of value a [register](#register) holds. For
example, signed and unsigned 32-bit integers share the same register
class. An operation that needs the distinction, such as division,
specifies how to interpret the bits.

## Compile time

When Peeper checks and translates a program. For example, it knows the
length of `[2]i32` at compile time. Compare [run time](#run-time).

## Compiler

A program that checks source code and translates it into instructions.
Follow `a[1]` through Peeper to see what each stage contributes.

1. The [lexer](#lexer) finds four tokens. The [parser](#parser) groups
   them into an indexing expression in the [AST](#ast).
2. The [checker](#checker) finds the declaration of `a`, checks the index
   and records the result type `i32` in [THIR](#thir).
3. [Lowering](#lowering) describes how to reach the element in [MIR](#mir).
   The [flow checks](#flow-checks) use MIR to check whether the program
   can read or change that element at this point.
4. The [backend](#backend) translates MIR into LLVM instructions for a
   native build. The [interpreter](#interpreter) can also run MIR directly.

## Constant

A value the compiler knows before the program runs. `const Limit: i32 = 7;`
names one. In a [constant value](../crates/mir/src/constant.rs), a
reference records what it refers to. The actual address can wait until
the program runs.

## Constant evaluation

Computing a value while compiling. **Constant folding** simplifies an
expression such as `2 + 3` to `5`. For a function call needed to compute
a constant, Peeper can run the function's MIR in its [interpreter](#interpreter).

## Control flow

The possible routes through a function. An `if` splits a route, a loop
can return to an earlier point, and `return` leaves the function. Drawing
the basic blocks and the routes between them gives a **control-flow graph**.

## Copy

Giving another variable a value while keeping the original usable.
If `x` is an `i32`, `let y = x;` leaves both variables usable.
Compare [move](#move).

## Crate

A unit of Rust code compiled together. In this repository, `check`, `lower`
and `flow` are crates that implement different parts of the compiler.

## Dataflow

Following facts along every possible route through a function. For
example, if only one branch sets `x`, the compiler cannot assume that
`x` has a value after the branches meet.

## Dead

A [MIR instruction](../crates/mir/src/lib.rs) that marks the end of a
[slot](#slot)'s storage. A function cannot return a reference to a local
whose storage ends on return. Peeper reports `T0036` for that mistake.

## Declaration

Code that introduces a name and describes it. `fn pair() -> [2]i32`
declares a function, and the following body says how it works.

## Dereference

Follow a reference or pointer to the place it points to. Peeper spells
this `r.*`. In `println(r.*)`, the program reads the number there.

## Diagnostic

A message from the compiler, such as an error or warning. Its code
identifies the problem and its [spans](#span) show the relevant source.
A borrow error can mark both the change and the later use that conflicts
with it.

## Enum

A type with a list of possible cases, called **variants**. A value has
one active case at a time. A case can carry additional data called its
[payload](#payload).

## Expression

A piece of code that can be evaluated, such as `10`, `a[1]` or `pair()`.
An expression can contain other expressions. In `a[1]`, the index `1`
is itself an expression.

## Field

A named part of a struct. If a point has fields `x` and `y`, then
`point.x` selects just its `x` field.

## Flow checks

Checks that depend on what can happen along different routes through code.
The [flow crate](../crates/flow/src/lib.rs) checks for missing returns,
unreachable code, variables used before being set and conflicting borrows.

## Function

A piece of code you can call by name. It can receive inputs and return
a result. The function `pair` takes no inputs and returns an array.

## Generic

A definition that works with different types or compile-time values.
In `fn Size<T>(T: type)`, `<T>` declares the type and `Size(i32)`
supplies it. A **specialization** is a version for particular arguments.

## Global

In Peeper MIR, read-only data the program can refer to by address.
For example, several uses of a constant table in one function can read
the same [stored data](../crates/lower/src/constants.rs).

## Holder

A part of a value where the compiler tracks a reference. If a struct has
two reference fields, each can hold a different [loan](#loan). Reading
one field can leave the other field's loan unused.

## ID

A small identifier used to look something up. `Id<Expr>` identifies an
expression in its arena. `TypeId` identifies a type in the compiler's
type table.

## Index

The position of an element. Peeper counts from zero. In `a[1]`, the
index is `1` and the selected element is the second one.

## Instruction

One operation in the compiler's description of a program, such as reading
a number from memory or adding two numbers. A single source expression
can require several instructions.

## Interface

A set of methods a type must provide to be used through that interface.
For example, a function can ask a shape for its area without knowing
whether the shape is a circle or a square.

## Interning

Storing one shared entry for each distinct item. Peeper
[interns types](../crates/model/src/semantic_types.rs), so it can compare
two types by comparing their IDs.

## Interpreter

Code that runs the program's instructions directly. `peeper run -interpret`
uses the [MIR interpreter](../crates/eval/src/interpreter.rs). Peeper
also uses it to compute constants.

## IR

An **intermediate representation** is a form of the program the compiler
uses between reading the source and producing machine code. Peeper uses
[THIR](#thir) to describe meaning and [MIR](#mir) to describe execution.

## Layout

How a value fits in memory, including its size, [alignment](#alignment)
and the location of each part. In `[2]i32` the second element starts
four bytes after the first.

## Lending

Providing access to a place. **Lending** and [borrowing](#borrowing)
describe the same operation from opposite sides. In `let r = &a[1];`,
`a` lends its second element and `r` holds the resulting reference.

## Lexer

The part that splits source text into [tokens](#token). For `a[1]`,
it recognizes the name `a`, the opening bracket, the number `1` and
the closing bracket.

## Lifetime

The period during which something stays valid. A reference must remain
usable for as long as the program needs it, and the storage it refers
to must last at least that long. Compare [scope](#scope).

## Literal

A value written directly in the source, such as `20`, `true` or
`"hello"`. A name like `Limit` can stand for a constant without being
a literal.

## Liveness

Whether a value might still be used later along some route through the
program. In the example, `r` is still in scope after `println(r.*)`,
but the program has finished using its value. The write can go ahead.

## LLVM

The compiler tools Peeper uses to produce native code. Peeper writes
**LLVM IR**, a language those tools understand. Clang compiles it for
the chosen [target](#target).

## Load

Read a value from a place in memory. Compare [store](#store).

## Loan

The compiler's record of a borrow. It tracks which place the reference
can reach and what access is allowed while the reference is in use.
The [loan checker](../crates/flow/src/loans/mod.rs) follows references
even when a program passes them to another function.

## Local

A name declared inside a function. In the example, `a` and `r` are local
variables of `main`. The function `pair` cannot use those names to reach
the variables in `main`.

## Lowering

Translating a program into simpler, more explicit steps. For example,
lowering `a[i]` can produce a bounds check, a calculation of where the
element lives and a load to read its value.

## make_place

In [arrays.rs](../crates/check/src/core/concepts/arrays.rs), read
`builder.make_place(array)` as “make sure there is somewhere to read
this array from.” The [implementation](../crates/check/src/core/expression/borrows.rs)
looks at where the expression starts.

- In `a[1]`, the variable `a` already provides storage.
- In `pair()[1]`, the compiler introduces a [temporary](#temporary) for
  the returned array.
- A constant array already kept in read-only storage can be used directly.

This step makes indexing possible. Write permission is checked separately.

## Method

A function called through a value. In `shape.Area()`, `shape` is the
**receiver**. It supplies the method's `self` argument.

## MIR

Peeper's [mid-level representation](../crates/mir/src/lib.rs) describes
how a function runs using basic blocks, instructions and places.
By this point a field like `point.y` can be described by its byte offset.
The flow checks, interpreter and LLVM backend all read MIR.

## Module

In Peeper, one loaded source file and a list of its imports.
In the compiler's Rust code, `mod constants;` declares a Rust
module whose code lives in `constants.rs`.

## Move

Transferring a value so the old place can no longer supply it.
For example, if `first` holds a mutable reference, `let second = first;`
moves that reference. Using `first` again before assigning it a new
value is an [error](../test_programs/references/negative_reference_moves.peep).

## Mutable

Allowed to change. `let mut a` lets the program change `a`.
A **mutable reference** such as `&mut a[1]` gives exclusive access to
the element while the borrow is in use.

## Name resolution

Finding which declaration a name refers to. For example, the compiler
connects the `a` in `&a[1]` to the local variable introduced by `let mut a`.

## Offset

A distance from a starting point. In a memory layout, an offset of four
means “start four bytes after the beginning.”

## Operand

An input to an instruction. In `x + 1`, the addition has two operands.
A value supplied directly, such as `1`, is called an **immediate**.

## Optional

A type that allows a value to be absent. `?i32` can hold an integer or
`none`. Zero is a present integer and differs from `none`.

## Owner

The part of the program that controls a value's storage. Borrowing a
local variable lets another part of the program use it while the local
keeps its storage. In design discussions, the **owner of a rule** is
the code responsible for making that decision.

## Parameter

A named input in a function's declaration. In `fn double(n: i32) -> i32`,
`n` is the parameter. In `double(5)`, `5` is the [argument](#argument).

## Parser

The part that groups tokens into an [AST](#ast) according to Peeper's
grammar. It recognizes `a[1]` as indexing and `pair()` as a call.

## Payload

The data carried inside something. For example, an enum case describing
a successful result might carry a number. That number is its payload.

## Place

A location that can hold a value. A variable, a field like `point.x`
and an element like `a[1]` can all be places. A place can be read-only.

In `a[1] = 30;`, **where** is `a[1]` and **what goes there** is `30`.
The place stays the same when its [value](#value) changes.

## Pointer

A value that contains an address. A **raw pointer** such as `*i32`
requires the programmer to ensure that the address is valid when used.
A [reference](#reference) lets Peeper check borrowing rules.

## Projection

Selecting part of a place, such as the field in `point.x` or the element
in `a[i]`. In `points[i].x` the program first selects an element, then
a field of that element.

## Range

A sequence of positions or numbers. `0..2` includes `0` and `1` and stops
before `2`. `0..=2` includes `2` as well.

## Reborrow

Borrowing through an existing reference. If `p` is a mutable reference,
`&mut p.*` lends its target again. A function can use that shorter borrow
and then the caller can continue using `p`.

## Reference

A value that gives access to a [place](#place). In `let r = &a[1];`,
`r` refers to the second element. `&i32` allows reading an integer.
`&mut i32` also allows writing it. Use `r.*` to reach the integer itself.

## Register

In MIR, a single value an instruction can use directly, such as a number
or an address. The backend later decides where the machine keeps it.

## Root

The starting point of a place. In `points[i].x`, the root is `points`.
The index and field are steps from that root.

## Run time

When the compiled or interpreted program executes. A length supplied by
someone running the program may be known only at run time.

## Scalar

A single simple value, such as a number or a boolean. Compare
[aggregate](#aggregate).

## Scope

The region of source code where a name is visible. A local name usually
stays in scope until the closing brace of its block. Its last use can
come earlier. See [liveness](#liveness).

## Shared reference

A reference such as `&a[1]` that lets several readers use the same place.
The place cannot be changed while those readers still need it.

## Signature

What a caller needs to know to call a function, including the parameter
types and result type. `pair() -> [2]i32` takes no arguments and returns
an array of two integers.

## Slice

A view of consecutive elements. `&a[0..1]` views just the first element.
A slice carries the address of its first element and a length. The length
of `&[]i32` can vary, while `[2]i32` always holds two elements.

## Slot

Storage in a function's MIR for a parameter, local variable or temporary.
A [place](#place) can describe a whole slot or just part of it.

## Span

A stretch of source text, recorded as a start and end position in bytes.
The compiler uses spans to underline the right part of a line in a message.

## Statement

A step in a block of code. `let r = &a[1];` is a statement that declares
a variable. The expression `&a[1]` gives it its initial value.

## Store

Write a value to a place in memory. In `a[1] = 30;` the program stores
`30` in the second element. Compare [load](#load).

## Struct

A type that groups named fields into one value. A `Point` could group
two integers called `x` and `y`. See [aggregate](#aggregate).

## Tag

A value that tells the program which case of an enum it has. The tag
identifies the case and the [payload](#payload) holds that case's data.

## Target

The machine and operating system the compiler is building for. The target
determines details such as the size of an address.

## Temporary

A hidden variable the compiler creates to hold an intermediate result.
In `pair()[1]` it holds the returned array long enough to read one element.
You could give the result a name yourself with `let p = pair();` and
then read `p[1]`.

## Terminator

The last operation of a basic block. It decides where execution goes
next, for example by jumping, choosing between branches or returning
from the function.

## THIR

Peeper's [typed tree](../crates/model/src/thir.rs) for a checked body.
Here the compiler has connected names to declarations and worked out
types. For `a[1]` it knows that `a` has type `[2]i32` and the selected
element has type `i32`.

## Token

A single piece of source text recognized by the lexer, such as a name,
a number or a bracket. Several tokens together can form an expression.

## Tuple

An ordered group of values that can have different types. A tuple can
pair a number with a boolean. Its parts are identified by position.

## Type

A description of what a value can be and which operations make sense
for it. `i32` is a signed 32-bit integer type. `&i32` is the type of a
shared reference to one.

`type UserId u64;` declares a **distinct type**. Construct one with
`UserId::(42)` or an explicit conversion. `type Key = UserId;` declares
an **alias**. A `Key` and a `UserId` are the same type.

## Value

The data an expression gives. Before the assignment in the example,
reading the place `a[1]` gives the value `20`. After it, the same read
gives `30`.

## Variable

Named storage such as `a` in `let mut a = pair();`. The compiler can also
introduce unnamed variables called [temporaries](#temporary).

## Word

In Peeper's memory layouts, a piece of data the size of an address on
the target machine. A slice occupies two words, one for the address
and one for the length.
