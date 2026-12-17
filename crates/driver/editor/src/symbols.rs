//! What hover shows for a symbol that does something different in each
//! place it is written: what it does there, under what the check found
//! there.

use arena::Id;
use model::Callee;
use model::editor_facts;
use model::semantic_types;
use model::thir;
use source::Span;
use token::Token;
use tree::ast;

use crate::Found;
use crate::markdown;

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

impl Found<'_> {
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
                let shown = ty.map(|ty| format!("{}: {ty}", crate::one_line(&tree.file, written)));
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
        let binding = crate::binding(mutable, name.text(&tree.file), ty.as_deref());
        Some(format!("let {binding}"))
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
