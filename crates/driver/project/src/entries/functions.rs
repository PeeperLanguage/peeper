//! A function's entry: its owner, whether it takes `self`, how many `<T>`
//! it declares, what a call of it runs, and what a copy of it is made for.

use arena::Id;
use model::entries;
use source::Span;
use tree::ast;
use tree::ast::Tree;

/// The entry of `function`, of `tree`, and what a copy of it is made for.
pub(super) fn entry(
    tree: &Tree,
    function: &ast::Function,
) -> (entries::EntryKind, Box<[Option<Span>]>) {
    let signature = function.signature;
    let lists = &tree.children.lists;
    let mut type_positions = vec![None; signature.type_parameters.len()];
    let first = lists.items(signature.parameters).next();
    // A `const` one is never `...T`: its check refuses that.
    let parameters = lists
        .items(signature.parameters)
        .enumerate()
        .map(|(position, id)| {
            let parameter = tree.children.params[id];
            match tree.types[parameter.ty] {
                _ if tree.is_type_parameter(parameter) => {
                    let mut declared = lists.items(signature.type_parameters);
                    if let Some(name) = parameter.name
                        && let Some(slot) = declared.position(|id| {
                            tree.file.slice(tree.children.names.span(id)) == name.text(&tree.file)
                        })
                    {
                        type_positions[slot].get_or_insert(position);
                    }
                    entries::ParameterKind::Type
                }
                _ if parameter.constant => entries::ParameterKind::Constant,
                ast::Type::Variadic { .. } => entries::ParameterKind::Variadic,
                _ => entries::ParameterKind::Value,
            }
        })
        .collect();
    let entry = entries::FunctionEntry {
        owner: function.owner,
        runs: runs(tree, function),
        takes_self: first.is_some_and(|id| tree.is_self(tree.children.params[id])),
        parameters,
        owner_parameters: signature.owner_parameters.len(),
        type_positions: type_positions.into(),
        marked_unsafe: function.marked_unsafe,
    };
    let copy_parameters = model::program::copy_parameters(tree, signature);
    (
        entries::EntryKind::Function(entry),
        copy_parameters.collect(),
    )
}

/// What a call of `function`, in `tree`, runs: C first, then the compiler,
/// then its body.
fn runs(tree: &Tree, function: &ast::Function) -> entries::Runs {
    let named = |name: &'static str| {
        (tree.children.lists.items(function.metadata.attributes)).filter(move |&attribute| {
            tree.children.attributes[attribute].name.text(&tree.file) == name
        })
    };
    if named(entries::EXTERN_ATTRIBUTE).next().is_some() {
        let symbol = extern_symbol(tree, named(entries::EXTERN_ATTRIBUTE));
        return entries::Runs::C { symbol };
    }
    if named(entries::BUILTIN_ATTRIBUTE).next().is_some() {
        return entries::Runs::Builtin;
    }
    if function.body.is_some() {
        return entries::Runs::Body;
    }
    entries::Runs::Nothing
}

/// The name in the `#[extern("name")]` of `attributes`, in `tree`, the
/// function's `extern` attributes. The error is where one of another
/// shape, a second one, or one whose name no symbol can have is written.
fn extern_symbol(
    tree: &Tree,
    mut attributes: impl Iterator<Item = Id<ast::Attribute>>,
) -> Result<Box<str>, Span> {
    let attribute = attributes.next().expect("a C function has an `extern`");
    let span = tree.children.attributes.span(attribute);
    let mut arguments = tree
        .children
        .lists
        .items(tree.children.attributes[attribute].arguments);
    let (Some(argument), None) = (arguments.next(), arguments.next()) else {
        return Err(span);
    };
    let ast::Expr::String(_) = tree.exprs[argument] else {
        return Err(span);
    };
    let text = tree.file.slice(tree.exprs.span(argument));
    let name = String::from_utf8_lossy(&literal::value(text)).into_owned();
    // No symbol has an empty name or one with a zero byte, which ends a C
    // name; `main` is the program's own, and `llvm.` names are LLVM's.
    if name.is_empty() || name.contains('\0') || name == "main" || name.starts_with("llvm.") {
        return Err(span);
    }
    if let Some(second) = attributes.next() {
        return Err(tree.children.attributes.span(second));
    }
    Ok(name.into_boxed_str())
}
