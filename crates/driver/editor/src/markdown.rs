//! What hover shows, as Markdown: what a name declares, and the docs of a
//! keyword or built-in.

use std::fmt::Write;
use std::sync::Arc;

use arena::Id;
use ids::DeclarationCopy;
use model::semantic_types;
use source::SourceFile;
use source::Span;
use token::TokenKind;
use tree::ast;

/// What hover writes in place of what it leaves out, as a function's body.
pub(crate) const HIDDEN: &str = "/* ... */";

/// The most columns a line of a hover's Peeper block takes before
/// `write_line` parts it.
const WIDTH: usize = 60;

/// What hover shows for `declaration` of the module at `module`
/// (`hover_text`), its attributes first: a constant as its name, type and
/// value, from `constant`, worked out from its initializer; a function up to
/// its body, which is `HIDDEN`, under `copy`, the signature of the copy a
/// call made of it, when hovered at one; a struct whole, then its functions (`write_functions`), only
/// the exported ones when hovered `from_elsewhere`, another module; another
/// declaration, or a constant with an error, whole.
pub(crate) fn declaration_hover(
    tree: &ast::Tree,
    declaration: Id<ast::Decl>,
    module: &str,
    constant: Option<&ConstantText>,
    copy: Option<&str>,
    from_elsewhere: bool,
) -> String {
    let span = tree.decls.span(declaration);
    let decl = &tree.decls[declaration];
    let metadata = decl.metadata();
    // The attributes are written before the declaration's span.
    let start = tree
        .children
        .lists
        .items(metadata.attributes)
        .next()
        .map_or(span.start, |first| {
            tree.children.attributes.span(first).start
        });
    let written = |end: u32| tree.file.text[start as usize..end as usize].trim();
    let (facts, from) = match (decl, constant) {
        (
            ast::Decl::Const {
                name,
                value: Some(value),
                ..
            },
            Some(ConstantText { ty, value: checked }),
        ) => {
            let mut facts = written(span.start).to_string(); // the attributes
            if !facts.is_empty() {
                facts.push('\n');
            }
            _ = write!(facts, "const {}: {ty} = {checked}", name.text(&tree.file));
            let initializer = tree.file.slice(tree.exprs.span(*value));
            (facts, (initializer != checked).then_some(initializer))
        }
        (ast::Decl::Function(ast::Function { body: Some(_), .. }), _) => {
            let signature = written(crate::head(tree, declaration).end);
            (format!("{signature} {{ {HIDDEN} }}"), None)
        }
        (ast::Decl::Type(declared), _) => {
            let mut facts = written(span.end).to_string();
            write_functions(tree, declared.name, from_elsewhere, &mut facts);
            (facts, None)
        }
        _ => (written(span.end).to_string(), None),
    };
    // A call's copy, worked out from the function as written.
    let (facts, from) = match copy {
        Some(copy) => (copy, Some(facts.as_str())),
        None => (facts.as_str(), from),
    };
    let declared = decl.name().span;
    hover_text(
        &tree.file,
        module,
        declared,
        facts,
        from,
        metadata.doc_comment,
    )
}
/// Writes to `facts` each function of the type named `owner` in `tree`,
/// its body as `HIDDEN`, after a blank line; only the exported ones when
/// `exported_only`. A type's functions are declared in the type's module,
/// where its name names one declaration, so the written name finds them.
fn write_functions(tree: &ast::Tree, owner: ast::Ident, exported_only: bool, facts: &mut String) {
    let owner = owner.text(&tree.file);
    let mut separator = "\n\n";
    for declaration in tree.decls.ids() {
        let ast::Decl::Function(function) = &tree.decls[declaration] else {
            continue;
        };
        let name = function.name.text(&tree.file);
        let owned = function
            .owner
            .is_some_and(|written| written.text(&tree.file) == owner);
        if !owned || (exported_only && !model::program::is_exported(name)) {
            continue;
        }
        facts.push_str(separator);
        facts.push_str(tree.file.slice(crate::head(tree, declaration)).trim());
        if function.body.is_some() {
            _ = write!(facts, " {{ {HIDDEN} }}");
        }
        separator = "\n";
    }
}
/// What hover shows, in Markdown: `facts`, what the compiler knows of a name,
/// as a Peeper block, ending with the text they were worked out `from`, as an
/// expansion shows its macro; then where the name `declared` is, in the module
/// `module` read from `file`, and its doc comment `doc_comment` as prose.
pub(crate) fn hover_text(
    file: &SourceFile,
    module: &str,
    declared: Span,
    facts: &str,
    from: Option<&str>,
    doc_comment: Option<Span>,
) -> String {
    let mut hover = match from {
        Some(from) => peeper_block(&format!("{facts}\n\n// from\n{from}")),
        None => peeper_block(facts),
    };
    hover.push_str("\n---\n\n");
    // Not in the block: a highlighter would read a path's `06_x` as a number.
    let line = file.line(declared.start as usize);
    _ = writeln!(hover, "*in* `{module}` *· line {line}*");
    if let Some(doc_comment) = doc_comment {
        hover.push('\n');
        for line in file.slice(doc_comment).lines() {
            let line = line.trim_start();
            let line = line.strip_prefix("///").unwrap_or(line);
            hover.push_str(line.strip_prefix(' ').unwrap_or(line));
            hover.push('\n');
        }
    }
    hover
}
/// What hover shows for a word the language gives, `word`, such as a
/// keyword or a built-in type: the word as a Peeper block, then `doc`,
/// Markdown.
pub(crate) fn doc_hover(word: &str, doc: &str) -> String {
    format!("{}\n---\n\n{doc}\n", peeper_block(word))
}

/// `text` as a Peeper block, each line as `write_line` writes it.
pub(crate) fn peeper_block(text: &str) -> String {
    let mut block = String::from("```peeper\n");
    for line in text.lines() {
        write_line(&mut block, line);
    }
    block.push_str("```\n");
    block
}

/// Writes `line` and a line break to `out`. A line past `WIDTH` columns is
/// parted at each of its outermost brackets that holds a list, of items
/// parted by commas; in a line with none, at each `(`, `<` or `{` that holds
/// one item. The text up to the opening bracket ends a line, each item takes
/// a line of its own four spaces further in, a list's with a `,`, and the
/// closing bracket starts the next line. Each line so made is written so
/// again. A `<` opens a list only right after a name, `Box<i32>`; with a
/// space before it, and a `>` that closes no `<`, it compares.
fn write_line(out: &mut String, line: &str) {
    if line.chars().count() <= WIDTH {
        out.push_str(line);
        out.push('\n');
        return;
    }
    let (tokens, _) = lexer::scan(&Arc::new(SourceFile::new("", line)));
    // `>>` closes two lists: one `>` for each.
    let tokens = tokens.iter().flat_map(|token| match token.kind {
        TokenKind::ShiftRight => vec![
            (TokenKind::Greater, token.span.start, token.span.start + 1),
            (TokenKind::Greater, token.span.start + 1, token.span.end),
        ],
        kind => vec![(kind, token.span.start, token.span.end)],
    });
    // Each outermost list: where its opening bracket ends, where each of its
    // commas starts, and where its closing bracket starts.
    let mut lists: Vec<(usize, Vec<usize>, usize)> = Vec::new();
    let mut opened: Vec<TokenKind> = Vec::new();
    let mut outermost = None;
    let mut commas = Vec::new();
    // The tokens after the outermost opening bracket, its closing one included.
    let mut inside = 0;
    let mut previous_end = None;
    for (kind, start, end) in tokens {
        if !opened.is_empty() {
            inside += 1;
        }
        let opens = match kind {
            TokenKind::LeftParen | TokenKind::LeftBracket | TokenKind::LeftBrace => true,
            TokenKind::Less => previous_end == Some(start),
            _ => false,
        };
        let closes = match kind {
            TokenKind::RightParen => Some(TokenKind::LeftParen),
            TokenKind::RightBracket => Some(TokenKind::LeftBracket),
            TokenKind::RightBrace => Some(TokenKind::LeftBrace),
            TokenKind::Greater => Some(TokenKind::Less),
            _ => None,
        };
        let start = start as usize;
        if opens {
            if opened.is_empty() {
                outermost = Some((kind, start + 1));
                commas.clear();
                inside = 0;
            }
            opened.push(kind);
        } else if closes.is_some() && opened.last().copied() == closes {
            opened.pop();
            if opened.is_empty()
                && let Some((opening, open_end)) = outermost.take()
                && (!commas.is_empty() || (inside > 1 && opening != TokenKind::LeftBracket))
            {
                lists.push((open_end, std::mem::take(&mut commas), start));
            }
        } else if kind == TokenKind::Comma && opened.len() == 1 {
            commas.push(start);
        }
        previous_end = Some(end);
    }
    if lists.iter().any(|(_, commas, _)| !commas.is_empty()) {
        lists.retain(|(_, commas, _)| !commas.is_empty());
    }
    if lists.is_empty() {
        out.push_str(line);
        out.push('\n');
        return;
    }
    let indent = &line[..line.len() - line.trim_start().len()];
    // What comes before the text of each line that starts with a closing
    // bracket: the line's own indent, which the first line already has.
    let mut lead = "";
    let mut start = 0;
    for (open, commas, close) in lists {
        write_line(out, &format!("{lead}{}", &line[start..open]));
        // One item is no list: `(a || b,)` would be a tuple.
        let comma = if commas.is_empty() { "" } else { "," };
        let mut item = open;
        for end in commas.into_iter().chain([close]) {
            let text = line[item..end].trim();
            // A last `,` before the closing bracket ends no item.
            if !text.is_empty() {
                write_line(out, &format!("{indent}    {text}{comma}"));
            }
            item = end + 1;
        }
        lead = indent;
        start = close;
    }
    write_line(out, &format!("{lead}{}", &line[start..]));
}

/// The signature of `copy`, a function of `modules` whose function type is
/// `ty` of `types`, as its declaration writes it, but each parameter with
/// the type the copy takes, a `const` one with what it is given, and no
/// type parameters.
pub(crate) fn copy_signature(
    modules: &[model::program::Module],
    copy: DeclarationCopy,
    ty: semantic_types::TypeId,
    types: &semantic_types::Types,
) -> String {
    let tree = &modules[copy.definition.module.index()].ast;
    let ast::Decl::Function(function) = model::program::declaration(modules, copy.definition)
    else {
        unreachable!("a copy is of a function")
    };
    let semantic_types::Type::Function {
        parameters, result, ..
    } = &types[ty]
    else {
        unreachable!("a copy has a function type")
    };
    let text = |ty: semantic_types::TypeId| model::program::type_text(modules, types, ty);
    // The types its type parameters, its type's (`fn Box<T>::name`) and
    // its own (`<T>`), are given come first (`copy_parameters`).
    let type_parameters = function.signature.type_parameter_count();
    let mut given = types.arguments(copy.arguments)[type_parameters..].iter();
    let mut taken = parameters.iter();
    let mut signature = String::from("fn ");
    if let Some(owner) = function.owner {
        _ = write!(signature, "{}::", owner.text(&tree.file));
    }
    signature.push_str(function.name.text(&tree.file));
    signature.push('(');
    for (place, parameter) in tree
        .children
        .lists
        .items(function.signature.parameters)
        .enumerate()
    {
        if place > 0 {
            signature.push_str(", ");
        }
        let written = tree.file.slice(tree.children.params.span(parameter));
        let parameter = tree.children.params[parameter];
        let name = parameter.name.map_or("_", |name| name.text(&tree.file));
        if parameter.constant {
            match given
                .next()
                .expect("a copy is given each `const` parameter")
            {
                semantic_types::ConstArgument::Type(ty) => {
                    _ = write!(signature, "const {name}: type = {}", text(*ty));
                }
                // Of the type this copy gives it: `i32`, not the `T` written.
                semantic_types::ConstArgument::Value(semantic_types::CheckedConstant::Known(
                    constant,
                )) => {
                    let value = semantic_types::value_text(&constant.value, types, constant.ty);
                    _ = write!(signature, "const {name}: {} = {value}", text(constant.ty));
                }
                // As `Types::argument_text` writes it: each copy gives it.
                semantic_types::ConstArgument::Value(semantic_types::CheckedConstant::PerCopy(
                    ty,
                )) => {
                    _ = write!(signature, "const {name}: {} = _", text(*ty));
                }
            }
            continue;
        }
        let ty = *taken.next().expect("a copy's type has each parameter");
        match (&tree.types[parameter.ty], &types[ty]) {
            _ if tree.is_self(parameter) => signature.push_str(written),
            (ast::Type::Variadic { .. }, semantic_types::Type::Slice { mutable, element }) => {
                let mutable = if *mutable { "mut " } else { "" };
                _ = write!(signature, "{name}: ...{mutable}{}", text(*element));
            }
            _ => {
                let mutable = if parameter.mutable { "mut " } else { "" };
                _ = write!(signature, "{mutable}{name}: {}", text(ty));
            }
        }
    }
    signature.push(')');
    if *result != semantic_types::TypeId::VOID {
        _ = write!(signature, " -> {}", text(*result));
    }
    let mut separator = " in ";
    for origin in tree.children.lists.items(function.signature.origins) {
        signature.push_str(separator);
        signature.push_str(tree.file.slice(tree.children.names.span(origin)));
        separator = ", ";
    }
    signature
}
/// A constant's checked type and value, as hover shows them.
pub(crate) struct ConstantText {
    pub(crate) ty: String,
    pub(crate) value: String,
}
impl ConstantText {
    /// `constant`, of `modules`, whose type is in `types`.
    pub(crate) fn new(
        modules: &[model::program::Module],
        constant: &semantic_types::Constant,
        types: &semantic_types::Types,
    ) -> ConstantText {
        ConstantText {
            ty: model::program::type_text(modules, types, constant.ty),
            value: semantic_types::value_text(&constant.value, types, constant.ty).to_string(),
        }
    }
}
