//! THIR: a function body after checking. Every expression has its type, every
//! name is resolved to the variable or constant it means, implicit conversions
//! are explicit nodes, and constant expressions are folded to their values.
//! Its nodes live in typed arenas, as the syntax tree's do.

use std::fmt::{Display, Write};

use crate::Callee;
use crate::entries::EntryKind;
use crate::layout;
use crate::program;
use crate::program::ImportId;
use crate::semantic_types::value_text;
use crate::semantic_types::{
    CheckedConstant, Conversion, FunctionSignature, ImplementationId, Naming, Type, TypeId, Types,
};
use arena::nodes;
use arena::{Arena, Id, List, Lists, Node};
use ids::DefId;
use mir::constant;
use source::Span;
use tree::operators::{BinaryOp, UnaryOp};

nodes! {
    Body;
    Expr => exprs,
    Stmt => stmts,
    Block => blocks,
    Variable => variables,
    FieldValue => children.field_values,
}

/// One function's checked body. The function's parameters are its first
/// variables, in order.
#[derive(Default)]
pub struct Body {
    pub exprs: Arena<Expr>,
    pub stmts: Arena<Stmt>,
    /// Each block, with its span, braces included: the scope of the names it
    /// declares. The first is the function's, which also holds the parameters;
    /// a block comes before the blocks inside it.
    pub blocks: Arena<Block>,
    pub variables: Arena<Variable>, // with the span of each name
    /// Each `const` of the body, with the span of its name. Uses of it are
    /// folded.
    pub constants: Arena<LocalConstant>,
    pub children: Children,
    /// Blocks execution even if the error was reported in a different body.
    /// Independent statements can still supply borrow effects.
    pub has_errors: bool,
}

/// How a node holds several others: storage reached only through the node
/// that holds it, never by an id from elsewhere.
#[derive(Default)]
pub struct Children {
    pub field_values: Arena<FieldValue>, // with the span of each field's name
    pub lists: Lists,
}

/// What a name stands for: first where it is declared, then its kind. A
/// module's scope holds the declared ones but `Local`; a body adds its own.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Symbol {
    /// An imported module, by the import that declares the name.
    Module(ImportId),
    /// A function or method.
    Function(DefId),
    /// A `const` declared at module scope. One declared in a body is
    /// `Local::Constant`.
    Constant(DefId),
    /// A type declaration or alias.
    Type(DefId),
    /// A name declared in a body.
    Local(Local),
    /// A built-in type, such as `i32`, which no declaration hides.
    Builtin(TypeId),
    /// The case at `place`, in declaration order, of the enum declaration
    /// `owner`: `Shape::Circle`.
    Case { owner: DefId, place: u32 },
    /// A parameter declared in `<T>`. Its type is open in the declaration's
    /// own check. In a copy it holds the type supplied by the caller.
    TypeArgument { ty: TypeId, declared: Span },
}

impl Symbol {
    /// What the declaration `definition` of `modules` stands for by its name.
    pub fn declared(modules: &[program::Module], definition: DefId) -> Symbol {
        match program::entry(modules, definition).kind {
            EntryKind::Function(_) => Symbol::Function(definition),
            EntryKind::Constant => Symbol::Constant(definition),
            EntryKind::Struct { .. }
            | EntryKind::Interface { .. }
            | EntryKind::Enum { .. }
            | EntryKind::Distinct
            | EntryKind::Alias => Symbol::Type(definition),
        }
    }

    /// Whether it stands for a type: a declared one, a built-in or a type
    /// parameter. No value or type parameter takes the name of one.
    pub fn is_type(self) -> bool {
        matches!(
            self,
            Symbol::Type(_) | Symbol::Builtin(_) | Symbol::TypeArgument { .. }
        )
    }

    /// `p.move_by()` can call a function with `self`. `Point::new` needs a path.
    pub fn is_method(self, modules: &[program::Module]) -> bool {
        matches!(self, Symbol::Function(id) if program::entry(modules, id).function().takes_self)
    }
}

/// Parameters are shared by the signature's constraints and the body.
/// A block's locals belong only to the body that declares them.
#[derive(Clone, Copy, Debug)]
pub enum BindingSite {
    Parameter,
    Block,
}

/// A name declared in a body, by its kind: checked in place with the
/// body, never asked for on its own.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Local {
    /// A parameter or `let`: it holds a value at run time.
    Variable(Id<Variable>),
    /// A `const`, folded where it is used.
    Constant(Id<LocalConstant>),
}

/// A parameter or a `let` binding, or one the checker makes.
#[derive(Clone, Debug)]
pub struct Variable {
    pub ty: TypeId,
    pub mutable: bool,
    /// Set where declared; false for `let x: T;`, whose first assignment
    /// sets it, even without `mut`.
    pub initialized: bool,
    /// The block it is declared in, whose end ends its name's scope; the
    /// function's block for a parameter.
    pub scope: Id<Block>,
    /// For a temporary, the variable it ends with: the one a `let` declares
    /// or an assignment sets with a value computed with it
    /// (`Body::keep_temporaries`). `None`: it ends with its statement.
    pub kept_by: Option<Id<Variable>>,
    /// Where its name starts to be visible: the end of the statement that
    /// declares it, or its block's start for a parameter or a loop's
    /// variable. `None` for a name that is never visible: one the scope
    /// refused, one of a statement cut short, or none at all (no `name`).
    pub visible_from: Option<u32>,
    /// The name it is declared with; `None` for one the checker made, whose
    /// span is the code it was made for (a `for` loop's array or counter, a
    /// temporary's value), not a name.
    pub name: Option<Box<str>>,
}

/// A `const` statement or a `const` parameter of a body.
pub struct LocalConstant {
    /// As the check knows it; `None` when its value had an error.
    pub value: Option<CheckedConstant>,
    /// As a variable's (`Variable::scope`).
    pub scope: Id<Block>,
    /// As a variable's (`Variable::visible_from`).
    pub visible_from: Option<u32>,
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub ty: TypeId,
    pub kind: ExprKind,
}

impl Expr {
    /// An expression whose error was already reported.
    pub const INVALID: Expr = Expr {
        ty: TypeId::INVALID,
        kind: ExprKind::Invalid(List::EMPTY),
    };

    /// A value each copy computes its own way (`ExprKind::Undecided`), of a
    /// type each copy decides.
    pub const UNDECIDED: Expr = Expr {
        ty: TypeId::UNDECIDED,
        kind: ExprKind::Undecided,
    };

    /// For `a[i]` or `a[i..]`, `3` gives `Some(Some(3))`, a runtime `i` gives
    /// `Some(None)`, and `-1` or a constant too large for u64 gives `None`.
    pub fn position(&self, types: &Types) -> Option<Option<u64>> {
        let ExprKind::Constant(constant::Value::Integer(value)) = &self.kind else {
            return Some(None);
        };
        let Type::Integer(integer) = types[self.ty] else {
            return None;
        };
        bigint::to_u64(integer.bits, integer.signed, value).map(Some)
    }

    /// A failed call can keep its result type. A variable can keep its
    /// binding even when its declared type failed.
    pub fn is_invalid(&self) -> bool {
        self.ty == TypeId::INVALID || matches!(self.kind, ExprKind::Invalid(_))
    }
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    /// A value known at compile time: a literal, a constant, or an operation
    /// on them, folded.
    Constant(constant::Value),
    Variable(Id<Variable>),
    /// Refers to the place selected by `Stmt::Prepare` without repeating its effects.
    Prepared(Id<Stmt>),
    /// The enclosing body's reads, moves and loan uses after a constant
    /// is evaluated, in execution order.
    CaptureUses(Box<[(Id<Variable>, Span, mir::CaptureUse)]>),
    Binary {
        op: BinaryOp,
        left: Id<Expr>,
        right: Id<Expr>,
    },
    Unary {
        op: UnaryOp,
        value: Id<Expr>,
    },
    /// A call of a module's function, or of an interface reference's
    /// method; calls are never folded.
    Call {
        callee: Callee,
        signature: FunctionSignature, // the callee's type; a method's as the interface declares it
        arguments: List<Expr>,
    },
    /// A value converted to `ty`. A change of type alone still takes the
    /// value out of its place (`Types::conversion`).
    Convert(Id<Expr>),
    /// A value of the struct or tuple type `ty`, each field (a tuple's part)
    /// set once, in the order written, which is the order the values are
    /// computed in.
    RecordLiteral(List<FieldValue>),
    /// A value of the array type `ty` from its parts, in order, which give
    /// exactly its length of elements: a part of the element type is one
    /// element, and any other a spread, an array or a slice of elements or
    /// a range of them, giving each element or value, as `Stmt::ForRange`
    /// counts a range's.
    ArrayLiteral(List<Expr>),
    /// The field at `index`, in declaration order, of a struct value; the
    /// part at `index` of a tuple or array pattern; of a `&str`, its
    /// bytes' address (0) or its length (1).
    Field {
        value: Id<Expr>,
        index: u64,
    },
    /// A value of the enum type `ty` whose case is the one at `case`, in
    /// declaration order, with `payload` when the case has one.
    Variant {
        case: u32,
        payload: Option<Id<Expr>>,
    },
    /// Whether the enum value `value`, a place, is of the case at `case`: a
    /// `bool`, read without moving the value.
    IsCase {
        value: Id<Expr>,
        case: u32,
    },
    /// The payload of a known case, or a part within it. Read in place
    /// because consuming a payload moves the enclosing tagged value.
    Part {
        value: Id<Expr>,
        place: u64,
    },
    /// `value orelse fallback`: `holds`, a `bool` computed first, then
    /// `value` when it is true, or else `fallback`, a value of `ty`.
    OrElse {
        holds: Id<Expr>,
        value: Id<Expr>,
        fallback: Id<Expr>,
    },
    /// `array.len`, a `usize`. For a slice, its length, read when the
    /// program runs. For an array, or a reference or raw pointer to one, only
    /// where computing `array` runs something (a call, a run-time index, a
    /// literal's parts): the array is computed, never read, and the value is
    /// its type's length. Otherwise an array's `.len` is a `Constant`.
    Length(Id<Expr>),
    /// The element of the array, a place, or of the slice at the index, an
    /// integer; outside the array or slice, the program fails. A slice's
    /// elements are behind it, as a reference's target: lowering adds that
    /// step, which THIR does not write.
    #[non_exhaustive]
    Index {
        array: Id<Expr>,
        index: Id<Expr>,
    },
    /// What the reference, a place, refers to: `r.*`, and the implicit step
    /// of `r.x` and `r[i]`.
    Dereference(Id<Expr>),
    /// `&place` or `&mut place`, as its reference or slice type says, and a
    /// `&mut` or `&mut []` variable passed to a call (lent again, not moved);
    /// the place is a `Variable`, a `Temporary`, a `Dereference`, a `Constant`,
    /// whose data lasts for the whole run, or a `Field` or `Index` of a place. As a slice, the place is an array, whose elements it views,
    /// or a slice, whose elements it lends again.
    Borrow(Id<Expr>),
    /// `@place` as a raw pointer, which no loan follows. The address keeps
    /// its own span because a no-op cast can widen the expression's span.
    Address {
        place: Id<Expr>,
        span: Span,
    },
    /// The reference to a value as the interface reference `ty`, with its
    /// type's functions that are the interface's methods.
    ToInterface {
        reference: Id<Expr>,
        implementation: ImplementationId,
    },
    /// `value`, stored into the hidden `variable` where it is computed, so
    /// a place starts there: a value not in a variable (a call's result, a
    /// literal, a constant's copy to change) that is lent, indexed or gone through. The variable ends
    /// as its `Variable::kept_by` says.
    Temporary {
        variable: Id<Variable>,
        value: Id<Expr>,
    },
    /// `&array[start..end]`, `&mut` as the slice type `ty` says, or `..=`
    /// when `inclusive`: a slice of the elements of the array, a place as a
    /// `Borrow`'s, from `start`, or 0 when not written, up to `end`, or its
    /// length. The ends are integers of one type; outside the array or out
    /// of order, the program fails.
    Slice {
        array: Id<Expr>,
        start: Option<Id<Expr>>,
        end: Option<Id<Expr>>,
        inclusive: bool,
    },
    /// `start..end`, or `..=` when `inclusive`, a value of the type
    /// `range[T]` (`ty`): integers from `start` toward `end`, `step` apart,
    /// up or down as `start <= end`. The ends are `T`s, the step is of the
    /// range type's step type (1 when not written); a step of zero stops
    /// the program when the range is made, so a range value's step is
    /// never zero.
    Range {
        start: Id<Expr>,
        end: Id<Expr>,
        step: Id<Expr>,
        inclusive: bool,
    },
    /// The statements of the block, run where the expression is computed,
    /// then its tail, whose value it gives. Without a tail, `ty` is `never`
    /// when its last statement leaves, else `void`.
    Block(Id<Block>),
    /// `then` when `condition` is true, else `otherwise`, a `Block` or an
    /// `If`, or nothing: the value of the one computed. Each gives `ty` or
    /// leaves.
    If {
        condition: Id<Expr>,
        then: Id<Block>,
        otherwise: Option<Id<Expr>>,
    },
    /// Assignment to a place, of type `void`. With `op`, read the place
    /// after evaluating `value`.
    #[non_exhaustive]
    Assign {
        target: Id<Expr>,
        op: Option<BinaryOp>,
        value: Id<Expr>,
    },
    /// `return` or `return value`, of type `never`, as the rest below.
    Return(Option<Id<Expr>>),
    /// `panic message`: the message is a constant `Value::Bytes`.
    Panic(Id<Expr>),
    /// Leaves the innermost loop.
    Break,
    /// Starts the innermost loop's next pass.
    Continue,
    /// A value each copy computes its own way, in a generic declaration's
    /// own check, which never runs: an operation whose meaning depends on an
    /// open type (`Types::is_open`), as `t[0]` of a `t: T`, or the value
    /// of a `const` parameter. Its type is what is known of it,
    /// else `Type::Undecided`.
    Undecided,
    /// The operation failed. Its checked operands can still have effects.
    Invalid(List<Expr>),
}

/// `name = value` in a struct literal, the field by its index in declaration
/// order, or a tuple literal's part by its place.
#[derive(Clone, Copy, Debug)]
pub struct FieldValue {
    pub index: u32,
    pub value: Id<Expr>,
}

#[derive(Clone, Copy, Debug)]
pub enum Stmt {
    /// `let`; without a value, the variable is set later
    Let {
        variable: Id<Variable>,
        value: Option<Id<Expr>>,
    },
    Expression(Id<Expr>),
    /// Find a place once, even if several tests or bindings use it.
    Prepare(Id<Expr>),
    /// Read the selected payload parts, then move the tagged value.
    Move {
        place: Id<Expr>,
        bindings: List<Stmt>,
    },
    /// `for { }`, or `for condition { }`, which ends when the condition is
    /// false before a pass.
    Loop {
        condition: Option<Id<Expr>>,
        body: Id<Block>,
    },
    /// `for index, value in range { }`: `value`, declared in `body`, is
    /// each integer of the range value `range` (`ExprKind::Range`), with
    /// `end` when the range includes it; `index` counts the passes from 0.
    /// The range is computed once, before the first pass. `for start..end
    /// { }` has no `value`.
    ForRange {
        index: Option<Id<Variable>>,
        value: Option<Id<Variable>>,
        range: Id<Expr>,
        body: Id<Block>,
    },
}

/// What remains when an expression statement discards its result.
pub enum StatementEffect {
    /// Flow needs the operand to be available, but nobody needs its bytes.
    Read(Id<Variable>, Span),
    Evaluate(Id<Expr>),
}

/// Whether an expression can run as a separate compile-time body.
#[derive(Debug, PartialEq, Eq)]
pub enum EvaluationStatus {
    Ready,
    /// An open or incomplete expression supplies only its required reads.
    Deferred,
    /// A jump needs a function or loop outside the expression.
    OuterJump(Id<Expr>),
}

#[derive(Clone, Copy, Debug)]
pub struct Block {
    pub parent: Option<Id<Block>>, // `None` for the body's root
    pub statements: List<Stmt>,
    /// the block's value, computed after its statements; its type is the
    /// block's
    pub tail: Option<Id<Expr>>,
}

impl Body {
    /// Evaluation and dumps see the bindings before the move that consumes their source.
    fn statements(&self, list: List<Stmt>) -> impl Iterator<Item = Id<Stmt>> + '_ {
        self.children.lists.items(list).flat_map(|id| {
            let bindings = match self.stmts[id] {
                Stmt::Move { bindings, .. } => bindings,
                _ => List::EMPTY,
            };
            self.children.lists.items(bindings).chain([id])
        })
    }

    /// Empties it for another function's body, keeping the memory.
    pub fn clear(&mut self) {
        // Named in full, so a new field cannot be missed.
        let Body {
            exprs,
            stmts,
            blocks,
            variables,
            constants,
            children: Children {
                field_values,
                lists,
            },
            has_errors,
        } = self;
        exprs.clear();
        stmts.clear();
        blocks.clear();
        variables.clear();
        field_values.clear();
        constants.clear();
        lists.clear();
        *has_errors = false;
    }

    /// Adds `node` with `span` to its arena.
    pub fn add<T: Node<Container = Body>>(&mut self, node: T, span: Span) -> Id<T> {
        T::arena(self).push(node, span)
    }

    /// A block needs an ID before its locals and child blocks can refer to it.
    pub fn add_empty_block(&mut self, parent: Option<Id<Block>>, span: Span) -> Id<Block> {
        self.add(
            Block {
                parent,
                statements: List::EMPTY,
                tail: None,
            },
            span,
        )
    }

    /// Keep evaluated operands for loan checking, even if the operation failed.
    pub fn failed_expr(&mut self, ty: TypeId, operands: &[std::num::NonZeroU32]) -> Expr {
        Expr {
            ty,
            kind: ExprKind::Invalid(self.children.lists.add(operands)),
        }
    }

    /// Only a constant index can be out of bounds before the program runs.
    pub fn index(
        &mut self,
        types: &Types,
        array: Id<Expr>,
        index: Id<Expr>,
        (element, length): (TypeId, Option<u64>),
    ) -> Option<Expr> {
        if let Some(at) = self.exprs[index].position(types)?
            && length.is_some_and(|length| at >= length)
        {
            return None;
        }
        // In rows[3][4], check the outer bound even if the inner index failed.
        if self.exprs[array].is_invalid() || self.exprs[index].is_invalid() {
            return Some(self.failed_expr(element, &[array.into(), index.into()]));
        }
        Some(Expr {
            ty: element,
            kind: ExprKind::Index { array, index },
        })
    }

    /// Only storage owned by a binding can extend a temporary's lifetime.
    pub fn assign(
        &mut self,
        writable: Option<Id<Expr>>,
        op: Option<BinaryOp>,
        value: Id<Expr>,
        binding: Option<Id<Variable>>,
    ) -> Option<Expr> {
        let target = writable?;
        if self.exprs[target].is_invalid() || self.exprs[value].is_invalid() {
            return None;
        }
        if let (None, Some(binding)) = (op, binding) {
            self.keep_temporaries(value, binding);
        }
        Some(Expr {
            ty: TypeId::VOID,
            kind: ExprKind::Assign { target, op, value },
        })
    }

    /// Positions before the first and just past the last element. An omitted
    /// end takes the source length, a runtime end stays unknown. Reject an
    /// out-of-bounds constant before any target-sized arithmetic.
    pub fn slice_positions(
        &self,
        types: &Types,
        ends: [Option<Id<Expr>>; 2],
        inclusive: bool,
        length: Option<u64>,
    ) -> Option<[Option<u64>; 2]> {
        let limit = length.unwrap_or(u64::MAX >> (64 - types.target.pointer_bits));
        let mut positions = [Some(0), length];
        for ((position, end), past) in positions
            .iter_mut()
            .zip(ends)
            .zip([0, u64::from(inclusive)])
        {
            let Some(end) = end else { continue };
            let Some(at) = self.exprs[end].position(types)? else {
                *position = None;
                continue;
            };
            let at = at.checked_add(past)?;
            if at > limit {
                return None;
            }
            *position = Some(at);
        }
        Some(positions)
    }

    /// A known value or a field/index read from one, without computing a place.
    /// A temporary, dereference or runtime index needs ordinary lowering.
    pub fn constant_value<'a>(
        &'a self,
        kind: &'a ExprKind,
        types: &Types,
    ) -> Option<&'a constant::Value> {
        fn project<'a>(
            body: &'a Body,
            kind: &'a ExprKind,
            types: &Types,
            depth: usize,
        ) -> Option<&'a constant::Value> {
            let (base, index) = match kind {
                ExprKind::Constant(value) => return Some(value),
                ExprKind::Field { value, index } => (*value, usize::try_from(*index).ok()?),
                ExprKind::Index { array, index } => {
                    let index = body.exprs[*index].position(types)??;
                    (*array, usize::try_from(index).ok()?)
                }
                _ => return None,
            };
            let constant::Value::Aggregate(parts) =
                project(body, &body.exprs[base].kind, types, depth.checked_sub(1)?)?
            else {
                return None;
            };
            parts.get(index)
        }

        // A longer place cannot be read entirely from a constant payload.
        project(self, kind, types, constant::MAX_AGGREGATE_DEPTH)
    }

    /// Whether no value of `expression` arrives: its type is `never`.
    pub fn never_arrives(&self, expression: Id<Expr>) -> bool {
        self.exprs[expression].ty == TypeId::NEVER
    }

    /// If a value fails, keep its complete operands in evaluation order.
    /// Branches and returns lower their own contents on the paths they take.
    pub fn recovery_operands(
        &self,
        value: Id<Expr>,
        prepared: impl Fn(Id<Stmt>) -> bool,
    ) -> Option<Vec<Id<Expr>>> {
        if !self.has_errors {
            return None;
        }
        let mut kept = Vec::new();
        self.collect_operands(value, &mut Vec::new(), &mut kept, &prepared)
            .then_some(kept)
    }

    fn collect_operands(
        &self,
        value: Id<Expr>,
        parts: &mut Vec<Id<Expr>>,
        kept: &mut Vec<Id<Expr>>,
        prepared: &impl Fn(Id<Stmt>) -> bool,
    ) -> bool {
        source::grow_stack(|| {
            let expr = &self.exprs[value];
            let start = parts.len();
            let before = kept.len();
            // A failed index leaves no place for later tests and bindings.
            let mut failed = expr.is_invalid()
                || matches!(expr.kind, ExprKind::Undecided)
                || matches!(expr.kind, ExprKind::Prepared(id) if !prepared(id));
            if !matches!(expr.kind, ExprKind::Return(_)) {
                self.push_parts(&expr.kind, parts);
            }
            let choice = match expr.kind {
                ExprKind::If { .. } | ExprKind::OrElse { .. } => true,
                ExprKind::Binary { op, .. } => op.short_circuit_value().is_some(),
                _ => false,
            };
            for i in start..parts.len() {
                let broken = self.collect_operands(parts[i], parts, kept, prepared);
                if choice && i == start && (broken || self.exprs[parts[i]].ty != TypeId::BOOL) {
                    // No condition can choose a branch.
                    parts.truncate(start);
                    return true;
                }
                failed |= broken;
            }
            parts.truncate(start);
            // A complete parent already evaluates its operands. A choice
            // must keep its branches together even if one of them failed.
            if !failed || choice || matches!(expr.kind, ExprKind::Block(_)) {
                kept.truncate(before);
                kept.push(value);
            }
            failed
        })
    }

    /// Discard eager arithmetic, keeping its operands in evaluation order.
    /// The concrete copy rechecks the operation once its type is known.
    pub fn visit_statement_effects(
        &self,
        id: Id<Expr>,
        types: &Types,
        visit: &mut impl FnMut(StatementEffect) -> Option<()>,
    ) -> Option<()> {
        let mut operand = |mut part| {
            // Every conversion must be able to disappear in the same copy.
            // For example, i32 through T to i64 always needs the value.
            let mut ty = self.exprs[part].ty;
            while let ExprKind::Convert(from) = self.exprs[part].kind
                && types.could_be_same(self.exprs[from].ty, ty)
            {
                part = from;
                if types.is_open(ty) {
                    ty = self.exprs[part].ty;
                }
            }
            match self.exprs[part].kind {
                ExprKind::Constant(_) => Some(()),
                ExprKind::Variable(variable) => {
                    visit(StatementEffect::Read(variable, self.exprs.span(part)))
                }
                _ => source::grow_stack(|| self.visit_statement_effects(part, types, visit)),
            }
        };
        let expr = &self.exprs[id];
        match expr.kind {
            ExprKind::Binary { op, left, right }
                if op.short_circuit_value().is_none()
                    && !op.can_trap()
                    && types[expr.ty].can_be_number() =>
            {
                operand(left)?;
                operand(right)
            }
            ExprKind::Unary { value, .. } if types[expr.ty].can_be_number() => operand(value),
            _ => visit(StatementEffect::Evaluate(id)),
        }
    }

    /// Whether computing `expression` calls a function, which could change
    /// a value read before it; a block's statements are not looked into,
    /// so it counts as one that does.
    pub fn has_call(&self, expression: Id<Expr>) -> bool {
        // A list, not recursion: `a[0][0]...` nests as deep as it is written.
        // `pending` stays empty, so unallocated, for one with no parts.
        let mut part = expression;
        let mut pending = Vec::new();
        loop {
            let kind = &self.exprs[part].kind;
            if matches!(
                kind,
                ExprKind::Call { .. }
                    | ExprKind::Block(_)
                    | ExprKind::If { .. }
                    | ExprKind::Assign { .. }
            ) {
                return true;
            }
            self.push_parts(kind, &mut pending);
            match pending.pop() {
                Some(next) => part = next,
                None => return false,
            }
        }
    }

    /// Whether the constant can run on its own, then its captures and
    /// temporaries in slot order. Lowering needs even the skipped branches.
    /// Only an open expression needs a separate walk for required reads.
    /// Arena order cannot identify the slots:
    /// checking other arguments can allocate slots in between.
    pub fn expression_variables(
        &self,
        expression: &Expr,
        types: &Types,
    ) -> (EvaluationStatus, Vec<Id<Variable>>, Vec<Id<Variable>>) {
        let mut captures = Vec::new();
        let mut temporaries = Vec::new();
        let mut collect = |all_slots| {
            captures.clear();
            temporaries.clear();
            self.visit_evaluation(expression, types, all_slots, |part| {
                if all_slots && self.needs_specialization(part, types) {
                    return true;
                }
                match part {
                    EvaluationPart::Expression(expr) => match &expr.kind {
                        ExprKind::Variable(variable) => captures.push(*variable),
                        ExprKind::CaptureUses(uses) if all_slots => {
                            captures.extend(uses.iter().map(|&(variable, ..)| variable));
                        }
                        ExprKind::Temporary { variable, .. } => temporaries.push(*variable),
                        _ => {}
                    },
                    EvaluationPart::Local(variable) => temporaries.push(variable),
                }
                false
            })
        };

        // Extracting the result can follow a reference all the way to its target.
        let evaluation = if expression.is_invalid() || types.is_open(expression.ty) {
            EvaluationStatus::Deferred
        } else {
            collect(true)
        };
        if evaluation == EvaluationStatus::Deferred {
            collect(false);
        }
        temporaries.sort_unstable();
        temporaries.dedup();
        captures.sort_unstable();
        captures.dedup();
        captures.retain(|id| temporaries.binary_search(id).is_err());
        (evaluation, captures, temporaries)
    }

    /// Lowering needs every slot and call, even in a branch the interpreter
    /// will skip. A closed result can still depend on an open operand.
    fn needs_specialization(&self, part: EvaluationPart<'_>, types: &Types) -> bool {
        // Equality can read through a reference. At a raw pointer it stops.
        fn comparison_is_open(types: &Types, ty: TypeId) -> bool {
            if !types.is_open(ty) || types[ty].compares_held() {
                return false;
            }
            layout::depends_on_copy(types, ty)
                || types
                    .reached(ty)
                    .any(|part| source::grow_stack(|| comparison_is_open(types, part)))
        }

        match part {
            EvaluationPart::Local(variable) => {
                layout::depends_on_copy(types, self.variables[variable].ty)
            }
            EvaluationPart::Expression(expr) if layout::depends_on_copy(types, expr.ty) => true,
            EvaluationPart::Expression(expr) => match expr.kind {
                ExprKind::Undecided => true,
                ExprKind::Convert(value) => {
                    let from = self.exprs[value].ty;
                    (types.is_open(from) || types.is_open(expr.ty))
                        && matches!(
                            types.direct_conversion(from, expr.ty),
                            Conversion::Undecided | Conversion::ToInterface
                        )
                }
                ExprKind::Binary { op, left, .. } if op.tests_equality() => {
                    comparison_is_open(types, self.exprs[left].ty)
                }
                ExprKind::Slice { .. } => types[expr.ty]
                    .elements()
                    .is_some_and(|(element, _)| layout::depends_on_copy(types, element)),
                ExprKind::Call {
                    callee: Callee::Function(copy),
                    ..
                } => types.arguments_open(copy.arguments),
                _ => false,
            },
        }
    }

    /// A case test can save its operand in a temporary or read it through
    /// a reference. Looking up the tag must leave the read itself in THIR.
    fn known_condition(&self, condition: Id<Expr>, types: &Types) -> Option<bool> {
        let kind = &self.exprs[condition].kind;
        let ExprKind::IsCase { value, case } = *kind else {
            return match self.constant_value(kind, types)? {
                constant::Value::Bool(value) => Some(*value),
                _ => None,
            };
        };
        let mut tested = &self.exprs[value];
        while let ExprKind::Temporary { value, .. }
        | ExprKind::Borrow(value)
        | ExprKind::Dereference(value) = tested.kind
        {
            tested = &self.exprs[value];
        }
        if let ExprKind::Variant { case: tag, .. } = tested.kind {
            return Some(tag == case);
        }
        let mut constant = self.constant_value(&tested.kind, types)?;
        while let constant::Value::Reference(inner) = constant {
            constant = inner;
        }
        // A raw pointer (including a null one) gives no known case.
        let constant::Value::Aggregate(_) = constant else {
            return None;
        };
        Some(types.case_constant(self.exprs[value].ty, constant).1 == case)
    }

    /// Finding `xs[i]` needs i and, for a slice, the pointer in xs.
    /// Return an owned root for any later pattern test or binding to read.
    fn place_root(
        &self,
        mut place: Id<Expr>,
        types: &Types,
        mut read: impl FnMut(Id<Expr>),
    ) -> Option<Id<Expr>> {
        loop {
            match self.exprs[place].kind {
                ExprKind::Variable(_) => return Some(place),
                ExprKind::Field { value, .. } => place = value,
                ExprKind::Index { array, index }
                    if matches!(types[self.exprs[array].ty], Type::Array { .. }) =>
                {
                    read(index);
                    place = array;
                }
                _ => {
                    read(place);
                    return None;
                }
            }
        }
    }

    /// Visits evaluated expressions and their block-local declarations. An
    /// open check follows only branches the condition guarantees will run,
    /// a loop's body only when it is sure to run once: a `for` without a
    /// condition, a known `true` one, a `..=` range, or a `..` range of known
    /// ends that differ; and a block only up to a statement that leaves it
    /// (`never_arrives`).
    fn visit_evaluation<'a>(
        &'a self,
        mut expression: &'a Expr,
        types: &Types,
        all_parts: bool,
        mut collect: impl FnMut(EvaluationPart<'_>) -> bool,
    ) -> EvaluationStatus {
        let known_not_empty = |range: Id<Expr>| match self.exprs[range].kind {
            ExprKind::Range {
                start,
                end,
                inclusive,
                ..
            } => match (&self.exprs[start].kind, &self.exprs[end].kind) {
                // It counts up or down to its end, so `..=` gives one at least.
                _ if inclusive => true,
                (ExprKind::Constant(start), ExprKind::Constant(end)) => start != end,
                _ => false,
            },
            _ => false,
        };
        let recovering = expression.is_invalid();
        let mut pending = Vec::new();
        let mut blocks = Vec::new();
        let mut in_loop = false;
        let mut evaluation = EvaluationStatus::Ready;
        loop {
            if collect(EvaluationPart::Expression(expression)) {
                return EvaluationStatus::Deferred;
            }
            match expression.kind {
                // Only the interpreter can tell whether a closed call reads its arguments.
                ExprKind::Call { .. } if recovering => {}
                ExprKind::Call {
                    callee, arguments, ..
                } if !all_parts => {
                    let mut inputs = self.children.lists.items(arguments);
                    match callee {
                        Callee::Method(_) => pending.extend(inputs.next()), // dispatch reads the receiver
                        Callee::Function(copy) if types.arguments_open(copy.arguments) => {
                            pending.extend(inputs.by_ref());
                        }
                        Callee::Function(_) => {}
                    }
                    for argument in inputs {
                        self.place_root(argument, types, |input| pending.push(input));
                    }
                }
                ExprKind::Prepared(statement) if !all_parts => {
                    let Stmt::Prepare(value) = self.stmts[statement] else {
                        unreachable!("a prepared place names its preparation")
                    };
                    // The preparation already checked the indexes and pointers.
                    pending.extend(self.place_root(value, types, |_| {}));
                }
                ExprKind::Block(block) => blocks.push((block, in_loop)),
                ExprKind::If {
                    condition,
                    then,
                    otherwise,
                } => {
                    let taken = if all_parts {
                        None
                    } else {
                        self.known_condition(condition, types)
                    };
                    if all_parts || taken == Some(true) {
                        blocks.push((then, in_loop));
                    }
                    if all_parts || taken == Some(false) {
                        pending.extend(otherwise);
                    }
                    pending.push(condition);
                }
                ExprKind::OrElse {
                    holds,
                    value,
                    fallback,
                } if !all_parts => {
                    if let Some(taken) = self.known_condition(holds, types) {
                        pending.push(if taken { value } else { fallback });
                    }
                    pending.push(holds);
                }
                ExprKind::Binary { op, left, right }
                    if !all_parts && let Some(stop) = op.short_circuit_value() =>
                {
                    if self.known_condition(left, types) == Some(!stop) {
                        pending.push(right);
                    }
                    pending.push(left);
                }
                _ => self.push_parts(&expression.kind, &mut pending),
            }
            // All pending operands belong to the current block. Only a loop's
            // body catches jumps. Its condition or iterable still runs outside.
            'blocks: while pending.is_empty()
                && let Some((block, inside)) = blocks.pop()
            {
                in_loop = inside;
                let Block {
                    statements, tail, ..
                } = self.blocks[block];
                for statement in self.statements(statements) {
                    match self.stmts[statement] {
                        Stmt::Let { variable, value } => {
                            if collect(EvaluationPart::Local(variable)) {
                                return EvaluationStatus::Deferred;
                            }
                            pending.extend(value);
                        }
                        Stmt::Expression(value) if !all_parts => {
                            let mut collect = |effect| match effect {
                                StatementEffect::Read(..) => Some(()),
                                StatementEffect::Evaluate(part) => {
                                    pending.push(part);
                                    (!self.never_arrives(part)).then_some(())
                                }
                            };
                            if self
                                .visit_statement_effects(value, types, &mut collect)
                                .is_none()
                            {
                                continue 'blocks;
                            }
                        }
                        Stmt::Prepare(value) if !all_parts => {
                            self.place_root(value, types, |input| pending.push(input));
                        }
                        Stmt::Expression(value)
                        | Stmt::Prepare(value)
                        | Stmt::Move { place: value, .. } => {
                            pending.push(value);
                        }
                        Stmt::Loop { condition, body } => {
                            pending.extend(condition);
                            if all_parts
                                || condition
                                    .is_none_or(|c| self.known_condition(c, types) == Some(true))
                            {
                                blocks.push((body, true));
                            }
                        }
                        Stmt::ForRange {
                            index,
                            value,
                            range,
                            body,
                        } => {
                            if index
                                .into_iter()
                                .chain(value)
                                .any(|variable| collect(EvaluationPart::Local(variable)))
                            {
                                return EvaluationStatus::Deferred;
                            }
                            pending.push(range);
                            if all_parts || known_not_empty(range) {
                                blocks.push((body, true));
                            }
                        }
                    }
                }
                pending.extend(tail);
            }
            let Some(next) = pending.pop() else { break };
            expression = &self.exprs[next];
            if all_parts
                && (matches!(expression.kind, ExprKind::Return(_))
                    || !in_loop && matches!(expression.kind, ExprKind::Break | ExprKind::Continue))
            {
                // A later open operand can still defer the whole calculation.
                evaluation = EvaluationStatus::OuterJump(next);
            }
        }
        evaluation
    }

    /// Keeps every temporary made in computing `value`, the value a `let` or
    /// an assignment gives the variable `kept_by`, as long as `kept_by`: so
    /// what `kept_by` may hold a loan on lasts as long as it does.
    pub fn keep_temporaries(&mut self, value: Id<Expr>, kept_by: Id<Variable>) {
        // A list, not recursion: `id(id(...))` nests as deep as it is written.
        let mut parts = vec![value];
        while let Some(part) = parts.pop() {
            if let ExprKind::Temporary { variable, .. } = self.exprs[part].kind {
                self.variables[variable].kept_by = Some(kept_by);
            }
            self.push_parts(&self.exprs[part].kind, &mut parts);
        }
    }

    /// Push direct operands. The caller handles blocks and conditional reads.
    fn push_parts(&self, kind: &ExprKind, pending: &mut Vec<Id<Expr>>) {
        match *kind {
            ExprKind::If { condition, .. } => pending.push(condition),
            ExprKind::Assign { target, value, .. } => pending.extend([value, target]),
            ExprKind::Constant(_)
            | ExprKind::Variable(_)
            | ExprKind::Prepared(_)
            | ExprKind::CaptureUses(_)
            | ExprKind::Block(_)
            | ExprKind::Break
            | ExprKind::Continue
            | ExprKind::Undecided => {}
            ExprKind::Return(value) | ExprKind::Variant { payload: value, .. } => {
                pending.extend(value);
            }
            ExprKind::Binary { left, right, .. }
            | ExprKind::Index {
                array: left,
                index: right,
            } => pending.extend([left, right]),
            ExprKind::OrElse {
                holds,
                value,
                fallback,
            } => pending.extend([holds, value, fallback]),
            ExprKind::Unary { value, .. }
            | ExprKind::Convert(value)
            | ExprKind::Field { value, .. }
            | ExprKind::IsCase { value, .. }
            | ExprKind::Part { value, .. }
            | ExprKind::Length(value)
            | ExprKind::Panic(value)
            | ExprKind::Dereference(value)
            | ExprKind::Borrow(value)
            | ExprKind::Address { place: value, .. }
            | ExprKind::ToInterface {
                reference: value, ..
            }
            | ExprKind::Temporary { value, .. } => pending.push(value),
            ExprKind::Range {
                start, end, step, ..
            } => pending.extend([start, end, step]),
            ExprKind::Slice {
                array, start, end, ..
            } => {
                pending.push(array);
                pending.extend(start);
                pending.extend(end);
            }
            ExprKind::RecordLiteral(fields) => {
                let items = self.children.lists.items(fields);
                pending.extend(items.map(|field| self.children.field_values[field].value));
            }
            ExprKind::Call {
                arguments: parts, ..
            }
            | ExprKind::ArrayLiteral(parts)
            | ExprKind::Invalid(parts) => pending.extend(self.children.lists.items(parts)),
        }
    }

    /// Where the body declares `local`: its name.
    pub fn declared_at(&self, local: Local) -> Span {
        match local {
            Local::Variable(variable) => self.variables.span(variable),
            Local::Constant(constant) => self.constants.span(constant),
        }
    }

    /// The body as text, one statement per line, for `peeper -dump`.
    /// `name_of` gives a declaration's or type parameter's name. A
    /// variable shows as its name and index (`x.2`), a constant other than a
    /// `bool` with its type (`1:i32`), an operation in parentheses, and a
    /// field by its index (`p.0[1]`, `Point.{ [1] = 2:i32 }`).
    pub fn text<N: Display>(&self, types: &Types, name_of: impl Fn(Naming) -> N + Copy) -> String {
        let mut printer = Printer {
            body: self,
            types,
            name_of,
            out: String::new(),
        };
        printer.write_statements(self.blocks[Id::from_index(0)].statements, 1);
        printer.out
    }
}

/// A part of a THIR expression's evaluation, including its nested blocks.
#[derive(Clone, Copy)]
enum EvaluationPart<'a> {
    Expression(&'a Expr),
    Local(Id<Variable>),
}

/// What `Body::text` writes with.
struct Printer<'b, F> {
    body: &'b Body,
    types: &'b Types,
    name_of: F,
    out: String,
}

impl<N: Display, F: Fn(Naming) -> N + Copy> Printer<'_, F> {
    /// Each of `statements` on its own line, `depth` levels in.
    fn write_statements(&mut self, statements: List<Stmt>, depth: usize) {
        for statement in self.body.statements(statements) {
            for _ in 0..depth {
                self.out.push_str("    ");
            }
            self.write_statement(statement, depth);
            self.out.push('\n');
        }
    }

    /// `statement` without its indent and line end; a block's lines are
    /// `depth + 1` levels in.
    fn write_statement(&mut self, statement: Id<Stmt>, depth: usize) {
        match self.body.stmts[statement] {
            Stmt::Let { variable, value } => {
                let mutable = self.body.variables[variable].mutable;
                self.out.push_str(if mutable { "let mut " } else { "let " });
                self.write_variable(variable);
                if let Some(value) = value {
                    self.out.push_str(" = ");
                    self.write_expr(value);
                }
            }
            Stmt::Expression(value) => self.write_lines(value, depth),
            Stmt::Prepare(place) => {
                _ = write!(self.out, "place p{} = ", statement.index());
                self.write_expr(place);
            }
            Stmt::Move { place, .. } => {
                self.out.push_str("move ");
                self.write_expr(place);
            }
            Stmt::Loop { condition, body } => {
                self.out.push_str("for ");
                if let Some(condition) = condition {
                    self.write_expr(condition);
                    self.out.push(' ');
                }
                self.write_block(body, depth);
            }
            Stmt::ForRange {
                index,
                value,
                range,
                body,
            } => {
                self.out.push_str("for ");
                if let Some(index) = index {
                    self.write_variable(index);
                    self.out.push_str(", ");
                }
                if let Some(value) = value {
                    self.write_variable(value);
                    self.out.push_str(" in ");
                }
                self.write_expr(range);
                self.out.push(' ');
                self.write_block(body, depth);
            }
        }
    }

    /// `{`, the statements one level in, and `}` at `depth`.
    fn write_block(&mut self, block: Id<Block>, depth: usize) {
        self.out.push_str("{\n");
        let Block {
            statements, tail, ..
        } = self.body.blocks[block];
        self.write_statements(statements, depth + 1);
        if let Some(tail) = tail {
            for _ in 0..=depth {
                self.out.push_str("    ");
            }
            self.write_lines(tail, depth + 1);
            self.out.push('\n');
        }
        for _ in 0..depth {
            self.out.push_str("    ");
        }
        self.out.push('}');
    }

    /// `value` without its indent and line end: a block, or an `if` of
    /// blocks, on lines `depth + 1` levels in, as a statement's; any other
    /// value on its line.
    fn write_lines(&mut self, value: Id<Expr>, depth: usize) {
        match self.body.exprs[value].kind {
            ExprKind::Block(block) => self.write_block(block, depth),
            ExprKind::If {
                condition,
                then,
                otherwise,
            } => {
                self.out.push_str("if ");
                self.write_expr(condition);
                self.out.push(' ');
                self.write_block(then, depth);
                if let Some(otherwise) = otherwise {
                    self.out.push_str(" else ");
                    self.write_lines(otherwise, depth);
                }
            }
            _ => self.write_expr(value),
        }
    }

    fn write_variable(&mut self, variable: Id<Variable>) {
        let name = self.body.variables[variable].name.as_deref().unwrap_or("_");
        _ = write!(self.out, "{name}.{}", variable.index());
    }

    /// `block` on one line: its statements, each ending with `;`, then its
    /// tail.
    fn write_inline_block(&mut self, block: Id<Block>) {
        let Block {
            statements, tail, ..
        } = self.body.blocks[block];
        self.out.push('{');
        for statement in self.body.statements(statements) {
            self.out.push(' ');
            self.write_statement(statement, 0);
            self.out.push(';');
        }
        if let Some(tail) = tail {
            self.out.push(' ');
            self.write_expr(tail);
        }
        self.out.push_str(" }");
    }

    /// `exprs`, separated by commas.
    fn write_exprs(&mut self, exprs: List<Expr>) {
        for (index, expr) in self.body.children.lists.items(exprs).enumerate() {
            if index > 0 {
                self.out.push_str(", ");
            }
            self.write_expr(expr);
        }
    }

    fn write_expr(&mut self, expr: Id<Expr>) {
        let Expr { ty, kind } = &self.body.exprs[expr];
        match kind {
            ExprKind::Constant(value) => {
                _ = write!(self.out, "{}", value_text(value, self.types, *ty));
                if !matches!(value, constant::Value::Bool(_) | constant::Value::Bytes(_)) {
                    _ = write!(self.out, ":{}", self.types.text(*ty, self.name_of));
                }
            }
            ExprKind::Variable(variable) => self.write_variable(*variable),
            ExprKind::Prepared(statement) => {
                _ = write!(self.out, "p{}", statement.index());
            }
            ExprKind::CaptureUses(uses) => {
                self.out.push_str("uses(");
                for (index, (variable, _, usage)) in uses.iter().enumerate() {
                    if index != 0 {
                        self.out.push_str(", ");
                    }
                    match usage {
                        mir::CaptureUse::Locate => self.out.push_str("locate "),
                        mir::CaptureUse::Read(_) => {}
                        mir::CaptureUse::Hold(_) => self.out.push_str("hold "),
                    }
                    self.write_variable(*variable);
                    for part in usage.parts() {
                        _ = write!(self.out, ".{part}");
                    }
                }
                self.out.push(')');
            }
            ExprKind::Binary { op, left, right } => {
                self.out.push('(');
                self.write_expr(*left);
                _ = write!(self.out, " {op:?} ");
                self.write_expr(*right);
                self.out.push(')');
            }
            ExprKind::Unary { op, value } => {
                _ = write!(self.out, "({op:?} ");
                self.write_expr(*value);
                self.out.push(')');
            }
            ExprKind::Convert(value) => {
                self.out.push_str("convert(");
                self.write_expr(*value);
                _ = write!(self.out, "):{}", self.types.text(*ty, self.name_of));
            }
            ExprKind::Call {
                callee, arguments, ..
            } => {
                match callee {
                    Callee::Function(function) => {
                        let name =
                            (self.name_of)(Naming::Declaration(function.definition)).to_string();
                        let copy = self.types.copy_text(name, function.arguments, self.name_of);
                        _ = write!(self.out, "call {copy}(");
                    }
                    Callee::Method(slot) => _ = write!(self.out, "call method {slot}("),
                }
                self.write_exprs(*arguments);
                _ = write!(self.out, "):{}", self.types.text(*ty, self.name_of));
            }
            ExprKind::RecordLiteral(fields) => {
                _ = write!(self.out, "{}.{{", self.types.text(*ty, self.name_of));
                for (position, field) in self.body.children.lists.items(*fields).enumerate() {
                    let FieldValue { index, value } = self.body.children.field_values[field];
                    let separator = if position > 0 { ", " } else { " " };
                    _ = write!(self.out, "{separator}[{index}] = ");
                    self.write_expr(value);
                }
                self.out.push_str(" }");
            }
            ExprKind::ArrayLiteral(parts) => {
                _ = write!(self.out, "{}{{", self.types.text(*ty, self.name_of));
                let Type::Array { element, .. } = self.types[*ty] else {
                    unreachable!("an array literal makes an array")
                };
                for (index, part) in self.body.children.lists.items(*parts).enumerate() {
                    self.out.push_str(if index > 0 { ", " } else { " " });
                    if self.types.same(self.body.exprs[part].ty, element) {
                        self.write_expr(part);
                    } else {
                        self.out.push('(');
                        self.write_expr(part);
                        self.out.push_str(")...");
                    }
                }
                self.out.push_str(" }");
            }
            ExprKind::Field { value, index } => {
                self.write_expr(*value);
                _ = write!(self.out, "[{index}]");
            }
            ExprKind::Length(array) => {
                self.write_expr(*array);
                self.out.push_str(".len");
            }
            ExprKind::Index { array, index } => {
                self.write_expr(*array);
                self.out.push_str("[at ");
                self.write_expr(*index);
                self.out.push(']');
            }
            ExprKind::Dereference(reference) => {
                self.write_expr(*reference);
                self.out.push_str(".*");
            }
            ExprKind::Variant { case, payload } => {
                _ = write!(self.out, "{}::[{case}]", self.types.text(*ty, self.name_of));
                if let Some(payload) = payload {
                    self.out.push_str("::(");
                    self.write_expr(*payload);
                    self.out.push(')');
                }
            }
            ExprKind::IsCase { value, case } => {
                self.out.push('(');
                self.write_expr(*value);
                _ = write!(self.out, " is [{case}])");
            }
            ExprKind::Part { value, place } => {
                self.write_expr(*value);
                _ = write!(self.out, ".[{place}]");
            }
            ExprKind::OrElse {
                holds,
                value,
                fallback,
            } => {
                self.out.push('(');
                self.write_expr(*holds);
                self.out.push_str(" then ");
                self.write_expr(*value);
                self.out.push_str(" orelse ");
                self.write_expr(*fallback);
                self.out.push(')');
            }
            ExprKind::Borrow(place) => {
                let mutable = self.types[*ty].borrows() == Some(true);
                self.out.push_str(if mutable { "&mut " } else { "&" });
                self.write_expr(*place);
            }
            ExprKind::Address { place, .. } => {
                self.out.push('@');
                self.write_expr(*place);
            }
            ExprKind::ToInterface {
                reference,
                implementation,
            } => {
                self.out.push_str("interface(");
                self.write_expr(*reference);
                for &method in self.types.implementation(*implementation) {
                    let name = (self.name_of)(Naming::Declaration(method.definition)).to_string();
                    let copy = self.types.copy_text(name, method.arguments, self.name_of);
                    _ = write!(self.out, ", {copy}");
                }
                _ = write!(self.out, "):{}", self.types.text(*ty, self.name_of));
            }
            ExprKind::Temporary { variable, value } => {
                let kept = self.body.variables[*variable].kept_by.is_some();
                self.out.push_str(if kept { "(kept " } else { "(" });
                self.write_variable(*variable);
                self.out.push_str(" = ");
                self.write_expr(*value);
                self.out.push(')');
            }
            ExprKind::Slice {
                array,
                start,
                end,
                inclusive,
            } => {
                let mutable = self.types[*ty].borrows() == Some(true);
                self.out.push_str(if mutable { "&mut " } else { "&" });
                self.write_expr(*array);
                self.out.push('[');
                if let Some(start) = start {
                    self.write_expr(*start);
                }
                self.out.push_str(if *inclusive { "..=" } else { ".." });
                if let Some(end) = end {
                    self.write_expr(*end);
                }
                self.out.push(']');
            }
            ExprKind::Range {
                start,
                end,
                step,
                inclusive,
            } => {
                self.write_expr(*start);
                self.out.push_str(if *inclusive { "..=" } else { ".." });
                self.write_expr(*end);
                self.out.push_str(" by ");
                self.write_expr(*step);
            }
            // On one line where a value goes, as in an `orelse` fallback.
            ExprKind::Block(block) => self.write_inline_block(*block),
            ExprKind::If {
                condition,
                then,
                otherwise,
            } => {
                self.out.push_str("if ");
                self.write_expr(*condition);
                self.out.push(' ');
                self.write_inline_block(*then);
                if let Some(otherwise) = otherwise {
                    self.out.push_str(" else ");
                    self.write_expr(*otherwise);
                }
            }
            ExprKind::Assign { target, op, value } => {
                self.write_expr(*target);
                self.out.push(' ');
                if let Some(op) = op {
                    self.out.push_str(op.symbol());
                }
                self.out.push_str("= ");
                self.write_expr(*value);
            }
            ExprKind::Return(value) => {
                self.out.push_str("return");
                if let Some(value) = value {
                    self.out.push(' ');
                    self.write_expr(*value);
                }
            }
            ExprKind::Panic(message) => {
                self.out.push_str("panic ");
                self.write_expr(*message);
            }
            ExprKind::Break => self.out.push_str("break"),
            ExprKind::Continue => self.out.push_str("continue"),
            ExprKind::Undecided => self.out.push_str("undecided"),
            ExprKind::Invalid(_) => self.out.push_str("invalid"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use machine::Machine;

    #[test]
    fn a_const_dependency_can_be_in_a_conditional_block() {
        let mut body = Body::default();
        let span = Span::at(0);
        let condition = body.add(
            Expr {
                ty: TypeId::BOOL,
                kind: ExprKind::Constant(constant::Value::Bool(false)),
            },
            span,
        );
        let tail = body.add(
            Expr {
                ty: TypeId::BOOL,
                kind: ExprKind::Undecided,
            },
            span,
        );
        let then = body.add(
            Block {
                parent: None,
                statements: List::EMPTY,
                tail: Some(tail),
            },
            span,
        );
        let types = Types::new(Machine::named("x86_64-linux").unwrap());
        for kind in [
            ExprKind::Block(then),
            ExprKind::If {
                condition,
                then,
                otherwise: None,
            },
        ] {
            let expression = Expr {
                ty: TypeId::BOOL,
                kind,
            };
            let (evaluation, ..) = body.expression_variables(&expression, &types);
            assert_eq!(evaluation, EvaluationStatus::Deferred);
        }
    }

    #[test]
    fn a_const_slot_walk_distinguishes_conditional_and_required_operands() {
        let mut body = Body::default();
        let span = Span::at(0);
        let capture = body.add(
            Variable {
                ty: TypeId::BOOL,
                mutable: false,
                initialized: true,
                scope: Id::from_index(0),
                kept_by: None,
                visible_from: None,
                name: Some("b".into()),
            },
            span,
        );
        let left = body.add(
            Expr {
                ty: TypeId::BOOL,
                kind: ExprKind::Constant(constant::Value::Bool(true)),
            },
            span,
        );
        let right = body.add(
            Expr {
                ty: TypeId::BOOL,
                kind: ExprKind::Variable(capture),
            },
            span,
        );
        let then = body.add(
            Block {
                parent: None,
                statements: List::EMPTY,
                tail: Some(left),
            },
            span,
        );
        let mut types = Types::new(Machine::named("x86_64-linux").unwrap());
        let open = types.intern(Type::Parameter {
            definition: DefId {
                module: ids::ModuleId::from_index(0),
                index: 0,
            },
            place: 0,
        });
        let choices = [
            (
                ExprKind::Binary {
                    op: BinaryOp::LogicalAnd,
                    left,
                    right,
                },
                true,
            ),
            (
                ExprKind::Binary {
                    op: BinaryOp::LogicalOr,
                    left,
                    right,
                },
                false,
            ),
            (
                ExprKind::If {
                    condition: left,
                    then,
                    otherwise: Some(right),
                },
                false,
            ),
        ];
        for (kind, continues) in choices {
            let mut expression = Expr {
                ty: TypeId::BOOL,
                kind,
            };
            body.exprs[left].kind = ExprKind::Undecided;
            let (evaluation, required, _) = body.expression_variables(&expression, &types);
            assert_eq!(evaluation, EvaluationStatus::Deferred);
            assert!(required.is_empty());

            body.exprs[left].kind = ExprKind::Constant(constant::Value::Bool(!continues));
            let (evaluation, all, _) = body.expression_variables(&expression, &types);
            assert_eq!(evaluation, EvaluationStatus::Ready);
            assert_eq!(all, [capture]);

            expression.ty = open;
            let (evaluation, required, _) = body.expression_variables(&expression, &types);
            assert_eq!(evaluation, EvaluationStatus::Deferred);
            assert!(required.is_empty());
            body.exprs[left].kind = ExprKind::Constant(constant::Value::Bool(continues));
            let (_, required, _) = body.expression_variables(&expression, &types);
            assert_eq!(required, [capture]);
        }
    }
}
