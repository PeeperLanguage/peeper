//! What hover shows for a symbol that does something different in each
//! place it is written: what it does there, under what the check found
//! there.

use arena::Id;
use model::Callee;
use model::editor_facts;
use model::semantic_types;
use model::thir;
use source::Span;
use token::{Token, TokenKind};
use tree::ast;

use crate::Found;
use crate::binding;
use crate::markdown;
use crate::one_line;

/// What `...` does in a parameter's type.
const VARIADIC_PARAMETER: &str = "\
Takes the call's last arguments, any number of them, as a slice.

`values: ...T` is a `&[]T`, and `values: ...mut T` a `&mut []T`. It is the \
last parameter, and `f()` gives it an empty slice.

```peeper
fn sum(values: ...i32) -> i32 {
    let mut total = 0;
    for value in values {
        total = total + value.*;
    }
    return total;
}
```";

/// What `...` does after a call's argument.
const SPREAD_ARGUMENT: &str = "\
Passes each value of the array, slice or range on its left as one more \
argument for the `...` parameter.

`f(1, 2, a...)` passes a slice of a new array of those values, as \
`f(&[1, 2, a...])` would, so each value moves or copies into it, and a write \
through `...mut T` reaches that array only. `f(s...)` with a slice passes the \
slice itself, so writes through it reach what it views, and `f(&mut a...)` \
lends the array, so writes reach `a`; a slice or a reference spread must then \
be the only argument for the parameter.

```peeper
let a = [1, 2];
sum(5, a...); // 8
```";

/// What `...` does after an array literal's entry.
const SPREAD_ENTRY: &str = "\
Puts each value of the array, slice or range on its left into the array, in \
order.

`a...` gives each element of `a`, which must hold the literal's element \
type, and `(0..3)...` each value of the range, as a `for` loop counts it; the \
parentheses may be left out. Without a length from the array's type, a \
spread range's ends and step must be known at compile time; with `[N]T` \
given, a range known only at run time is counted then, and the program stops \
unless the entries give exactly `N` values.

```peeper
let a = [1, 2];
let b = [a..., (5..=7)..., 0]; // [1, 2, 5, 6, 7, 0]
```";

/// What `...` does in a pattern.
const REST: &str = "\
Leaves out the fields, elements or parts the pattern does not name.

A struct, array or tuple pattern takes at most one.

```peeper
let [first, ..., last] = [1, 4, 9, 16];
let (x, ...) = (1, true, 2.5);
```";

/// What `..` does as a range.
const RANGE: &str = "\
The integers from the left value up to the right one, without it.

A `for` loop counts each value of it, and counts down when the left value \
is larger. `a..b:step` steps by more than one. In an array literal, \
`(0..3)...` spreads those values (`...`). A range is a value of the type \
`range[T]`, `T` the integer type of its values: it can be kept, passed and \
returned, and it copies.

```peeper
for i in 0..3 {
    print(i); // 0, 1, 2
}
```";

/// What `..=` does as a range.
const RANGE_WITH_END: &str = "\
The integers from the left value up to the right one, with it.

A `for` loop counts each value of it, even the type's largest, and counts \
down when the left value is larger. `a..=b:step` steps by more than one. In \
an array literal, `(1..=3)...` spreads those values (`...`). A range is a \
value of the type `range[T]`, `T` the integer type of its values: it can be \
kept, passed and returned, and it copies.

```peeper
for b in 250u8..=255 {
    print(b); // 250 up to 255
}
```";

/// What `..` does in an index.
const SLICE: &str = "\
Views the elements of the array or slice from the left index up to the \
right one, without it.

`&a[1..3]` lends those elements of `a` as a `&[]T`, and `&mut a[1..3]` as a \
`&mut []T`. A left-out start is the first element, a left-out end the \
length, so `&a[..]` views all of `a`. An end outside the elements, or a \
start after the end, is an error when the ends are known at compile time; \
else it stops the program when it runs.

```peeper
let a = [1, 4, 9, 16];
let middle = &a[1..3]; // 4, 9
```";

/// What `..=` does in an index.
const SLICE_WITH_END: &str = "\
Views the elements of the array or slice from the left index up to the \
right one, with it.

`&a[1..=2]` lends those elements of `a` as a `&[]T`, and `&mut a[1..=2]` as \
a `&mut []T`. A left-out start is the first element. An end outside the \
elements, or a start after the end, is an error when the ends are known at \
compile time; else it stops the program when it runs.

```peeper
let a = [1, 4, 9, 16];
let middle = &a[1..=2]; // 4, 9
```";

/// What `_` does as a match arm's whole pattern.
const FALLBACK: &str = "\
Matches every value the arms above it leave.

An arm after it never runs, which is an error.

```peeper
let name = match count {
    0 => \"none\",
    1 => \"one\",
    _ => \"many\",
};
```";

impl Found<'_> {
    /// What hover shows for `_` at `token`: the value it leaves out, with
    /// its type where the check gives one, and whether, as a match arm's
    /// whole pattern, it matches all the arms above leave.
    pub(crate) fn underscore_hover(&self, token: Token) -> Option<String> {
        let tree = &self.module().ast;
        let wildcard = (tree.patterns.ids()).find(|&pattern| {
            matches!(tree.patterns[pattern], ast::Pattern::Wildcard)
                && tree.patterns.span(pattern) == token.span
        });
        let arms = &tree.children.match_arms;
        let fallback =
            wildcard.is_some_and(|wildcard| (arms.ids()).any(|arm| arms[arm].pattern == wildcard));
        let matched = self.facts.iter().find_map(|fact| match fact.kind {
            editor_facts::FactKind::Matched(ty) if fact.span == token.span => Some(ty),
            _ => None,
        });
        // `_:` names no parameter; its type is as written.
        let params = &tree.children.params;
        let parameter = (params.ids()).find(|&parameter| {
            let span = params.span(parameter);
            params[parameter].name.is_none()
                && span.start <= token.span.start
                && token.span.end <= tree.types.span(params[parameter].ty).start
        });
        let ty = match (matched, parameter) {
            (Some(ty), _) => self.known_type(ty),
            (None, Some(parameter)) => {
                let written = tree.types.span(params[parameter].ty);
                Some(one_line(&tree.file, written))
            }
            (None, None) => None,
        };
        let shown = ty.map_or_else(|| "_".to_string(), |ty| format!("_: {ty}"));
        let doc = if fallback {
            FALLBACK
        } else {
            token.kind.doc()?
        };
        Some(markdown::doc_hover(&shown, doc))
    }

    /// What hover shows for `..` or `..=` at `token`: the range it makes,
    /// or the slice when that range is an index, with its type, else
    /// after an error just the symbol; then what it does there.
    pub(crate) fn range_hover(&self, token: Token) -> Option<String> {
        let tree = &self.module().ast;
        let holds = |span: Span| span.start <= token.span.start && token.span.end <= span.end;
        let range = (tree.exprs.ids())
            .filter(|&expression| {
                matches!(tree.exprs[expression], ast::Expr::Range(_))
                    && holds(tree.exprs.span(expression))
            })
            .min_by_key(|&expression| tree.exprs.span(expression).range().len())?;
        let indexed = (tree.exprs.ids()).find(|&expression| {
            matches!(tree.exprs[expression], ast::Expr::Index { index, .. } if index == range)
        });
        let exprs = &self.body.exprs;
        let checked = if let Some(indexed) = indexed {
            // Only a written slice checks into one.
            let written = tree.exprs.span(indexed);
            let slices = (exprs.ids()).filter(|&expression| {
                let span = exprs.span(expression);
                matches!(exprs[expression].kind, thir::ExprKind::Slice { .. })
                    && span.start <= written.start
                    && written.end <= span.end
            });
            slices.min_by_key(|&expression| exprs.span(expression).range().len())
        } else {
            // A range in parentheses is checked where they are written.
            let written: Vec<Span> = (tree.exprs.ids())
                .filter(|&expression| tree.unparenthesized(expression) == range)
                .map(|expression| tree.exprs.span(expression))
                .collect();
            (exprs.ids()).find(|&expression| {
                matches!(exprs[expression].kind, thir::ExprKind::Range { .. })
                    && written.contains(&exprs.span(expression))
            })
        };
        let shown = checked.and_then(|expression| self.known_type(exprs[expression].ty));
        let symbol = tree.file.slice(token.span);
        let doc = match (indexed.is_some(), token.kind == TokenKind::DotDotEqual) {
            (false, false) => RANGE,
            (false, true) => RANGE_WITH_END,
            (true, false) => SLICE,
            (true, true) => SLICE_WITH_END,
        };
        Some(markdown::doc_hover(shown.as_deref().unwrap_or(symbol), doc))
    }

    /// What hover shows for `...` at `token`, by where it is written: a
    /// variadic parameter's binding, the parameter a spread argument fills,
    /// the value a spread entry gives, or what a pattern's `...` leaves
    /// out, else after an error just `...`; then what it does there.
    pub(crate) fn ellipsis_hover(&self, token: Token) -> Option<String> {
        let tree = &self.module().ast;
        let params = &tree.children.params;
        let variadic = (params.ids()).find(|&parameter| {
            let ty = params[parameter].ty;
            matches!(tree.types[ty], ast::Type::Variadic { .. })
                && tree.types.span(ty).start == token.span.start
        });
        let spread = (tree.exprs.ids()).find(|&expression| {
            matches!(tree.exprs[expression], ast::Expr::Spread(_))
                && tree.exprs.span(expression).end == token.span.end
        });
        let (shown, doc) = if let Some(parameter) = variadic {
            (self.variadic_binding(parameter), VARIADIC_PARAMETER)
        } else if let Some(spread) = spread {
            let lists = &tree.children.lists;
            let call = (tree.exprs.ids()).find(|&expression| {
                let ast::Expr::Call { arguments, .. } = tree.exprs[expression] else {
                    return false;
                };
                lists.items(arguments).any(|argument| argument == spread)
            });
            if let Some(call) = call {
                let shown = self.variadic_parameter(tree.exprs.span(call));
                (shown, SPREAD_ARGUMENT)
            } else {
                let ast::Expr::Spread(values) = tree.exprs[spread] else {
                    unreachable!("found as a spread")
                };
                let written = tree.exprs.span(values);
                let ty = self.checked_type(written);
                let shown = ty.map(|ty| format!("{}: {ty}", one_line(&tree.file, written)));
                (shown, SPREAD_ENTRY)
            }
        } else {
            let rest = (tree.patterns.ids()).find(|&pattern| {
                matches!(tree.patterns[pattern], ast::Pattern::Rest)
                    && tree.patterns.span(pattern) == token.span
            })?;
            (self.left_out(rest), REST)
        };
        Some(markdown::doc_hover(shown.as_deref().unwrap_or("..."), doc))
    }

    /// The variadic `parameter` as a binding, with the slice type it is.
    fn variadic_binding(&self, parameter: Id<ast::Param>) -> Option<String> {
        let tree = &self.module().ast;
        let name = tree.children.params[parameter].name?;
        let fact = self.facts.iter().find(|fact| fact.span == name.span)?;
        let (mutable, ty) = match fact.kind {
            editor_facts::FactKind::Parameter { ty, mutable } => (mutable, ty),
            editor_facts::FactKind::BoundParameter(thir::Local::Variable(variable)) => {
                let variable = &self.body.variables[variable];
                (variable.mutable, variable.ty)
            }
            _ => return None,
        };
        let ty = self.known_type(ty);
        let shown = binding(mutable, name.text(&tree.file), ty.as_deref());
        Some(format!("let {shown}"))
    }

    /// The `...` parameter of the call written at `call`, as the call's
    /// function takes it: `values: ...i32`.
    fn variadic_parameter(&self, call: Span) -> Option<String> {
        let exprs = &self.body.exprs;
        let checked = (exprs.ids()).find(|&expression| {
            exprs.span(expression) == call
                && matches!(exprs[expression].kind, thir::ExprKind::Call { .. })
        })?;
        let thir::ExprKind::Call {
            callee, signature, ..
        } = exprs[checked].kind
        else {
            unreachable!("found as a call")
        };
        let types = &self.tables.types;
        let semantic_types::Type::Function { parameters, .. } = &types[signature] else {
            unreachable!("a call's signature is a function type")
        };
        let semantic_types::Type::Slice { mutable, element } = types[*parameters.last()?] else {
            return None;
        };
        let mutable = if mutable { "mut " } else { "" };
        let element = self.known_type(element)?;
        let modules = self.program.modules.as_slice();
        let Callee::Function(function) = callee else {
            return Some(format!("...{mutable}{element}"));
        };
        let ast::Decl::Function(declared) =
            model::program::declaration(modules, function.definition)
        else {
            unreachable!("a called function is declared as one")
        };
        let tree = &modules[function.definition.module.index()].ast;
        let last = tree
            .children
            .lists
            .items(declared.signature.parameters)
            .last()?;
        let name = tree.children.params[last]
            .name
            .map_or("_", |name| name.text(&tree.file));
        Some(format!("{name}: ...{mutable}{element}"))
    }

    /// The type of the widest checked value written within `written`: the
    /// value itself, or what its parentheses hold.
    fn checked_type(&self, written: Span) -> Option<String> {
        let exprs = &self.body.exprs;
        let within = |span: Span| written.start <= span.start && span.end <= written.end;
        let widest = (exprs.ids())
            .filter(|&expression| within(exprs.span(expression)))
            .max_by_key(|&expression| exprs.span(expression).end - exprs.span(expression).start)?;
        self.known_type(exprs[widest].ty)
    }

    /// What the `...` pattern `rest` leaves out of the value its shape
    /// matches (`FactKind::Matched`): a tuple's parts in their places, the
    /// named ones as `_`; the array of elements left; a struct's fields.
    fn left_out(&self, rest: Id<ast::Pattern>) -> Option<String> {
        let tree = &self.module().ast;
        let lists = &tree.children.lists;
        let (shape, items) =
            (tree.patterns.ids()).find_map(|shape| match tree.patterns[shape] {
                ast::Pattern::Struct(items)
                | ast::Pattern::Array(items)
                | ast::Pattern::Tuple(items)
                    if lists.items(items).any(|item| item == rest) =>
                {
                    Some((shape, lists.items(items).collect::<Vec<_>>()))
                }
                _ => None,
            })?;
        let span = tree.patterns.span(shape);
        let ty = self.facts.iter().find_map(|fact| match fact.kind {
            editor_facts::FactKind::Matched(ty) if fact.span == span => Some(ty),
            _ => None,
        })?;
        let types = &self.tables.types;
        let viewed = types.real(types[ty].pointee().unwrap_or(ty));
        let before = items.iter().position(|&item| item == rest)?;
        let after = items.len() - before - 1;
        let text = |ty| model::program::type_text(&self.program.modules, types, ty);
        if let ast::Pattern::Struct(_) = tree.patterns[shape] {
            let named: Vec<&str> = (items.iter())
                .filter_map(|&item| match tree.patterns[item] {
                    ast::Pattern::Field { field, .. } => Some(field.text(&tree.file)),
                    _ => None,
                })
                .collect();
            let owner = types[viewed].definition()?;
            let modules = self.program.modules.as_slice();
            let left: Vec<u32> = (model::program::field_names(modules, owner).enumerate())
                .filter(|(_, name)| !named.contains(name))
                .map(|(place, _)| place as u32)
                .collect();
            return Some(self.struct_text(owner, Some(viewed), &left));
        }
        match &types[viewed] {
            semantic_types::Type::Tuple { parts } if before + after <= parts.len() => {
                let left = &parts[before..parts.len() - after];
                let shown: Vec<String> = (std::iter::repeat_n("_".to_string(), before))
                    .chain(left.iter().map(|&part| text(part)))
                    .chain(std::iter::repeat_n("_".to_string(), after))
                    .collect();
                // `(A)` would read as `A` grouped.
                let comma = if parts.len() == 1 { "," } else { "" };
                Some(format!("({}{comma})", shown.join(", ")))
            }
            ty => match ty.elements() {
                Some((element, Some(length))) => {
                    let left = length.checked_sub((before + after) as u64)?;
                    Some(format!("[{left}]{}", text(element)))
                }
                _ => self.known_type(viewed),
            },
        }
    }
}
