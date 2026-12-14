//! Leaving: `return`, `break`, `continue` and `panic` are expressions of
//! the type `never`, which produces no value.

use arena::Id;
use diagnostics::Diagnostic;
use model::semantic_types::TypeId;
use model::thir;
use source::Span;
use tree::ast;

use crate::base::builder;

/// `return` or `return value`, at `span`: it leaves the innermost function,
/// whose result the value is checked against, and no value run at compile
/// time on its own (`report_no_value_produced`).
pub(crate) fn check_return(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    value: Option<Id<ast::Expr>>,
    span: Span,
) -> thir::Expr {
    let function = (builder.leave_targets.iter().rev())
        .find(|target| !matches!(target, builder::LeaveTarget::Loop));
    // Every builder's outermost target is a function or a compile-time value.
    let Some(&builder::LeaveTarget::Function { result }) = function else {
        report_no_value_produced(builder, "return", diagnostics::INVALID_RETURN, span);
        if let Some(value) = value {
            builder.add_expr(value, None); // for its own errors
        }
        return thir::Expr::INVALID;
    };
    let value = match value {
        Some(value) if result == TypeId::VOID => {
            let message = "this function has no result, so `return` takes no value";
            builder.checker.error(
                diagnostics::INVALID_RETURN,
                message,
                builder.checker.module().ast.exprs.span(value),
            );
            builder.add_expr(value, None); // for its own errors
            None
        }
        Some(value) => {
            let value = builder.add_required(value, result);
            report_local_address(builder, value);
            Some(value)
        }
        None => {
            if result != TypeId::VOID && result != TypeId::INVALID {
                let result = builder.checker.type_text(result);
                let message = format!("`return` needs a value of type `{result}`");
                builder
                    .checker
                    .error(diagnostics::INVALID_RETURN, message, span);
            }
            None
        }
    };
    thir::Expr {
        ty: TypeId::NEVER,
        kind: thir::ExprKind::Return(value),
    }
}

/// Reports `value`, returned, when it is `@place` of the function's own
/// storage, gone once it returns.
/// Follows result-producing blocks and branches.
/// shortcut: an address kept in a variable or a field
/// first (`let p = @x; return p;`) is missed. Track where addresses flow in
/// MIR, as loans do, when that is decided.
pub(crate) fn report_local_address(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    value: Id<thir::Expr>,
) {
    let body = &*builder.body;
    match body.exprs[value].kind {
        thir::ExprKind::Block(block) => {
            if let Some(tail) = body.blocks[block].tail {
                source::grow_stack(|| report_local_address(builder, tail));
            }
            return;
        }
        thir::ExprKind::If {
            then, otherwise, ..
        } => {
            let tail = body.blocks[then].tail;
            source::grow_stack(|| {
                for result in tail.into_iter().chain(otherwise) {
                    report_local_address(builder, result);
                }
            });
            return;
        }
        _ => {}
    }

    if let thir::ExprKind::Address(place) = builder.body.exprs[value].kind
        && let (start, None) = builder.place_root(place)
        && let thir::ExprKind::Variable(variable) = builder.body.exprs[start].kind
    {
        let file = &builder.checker.module().ast.file;
        let owner = builder.checker.current_declaration();
        let declared = builder.body.variables.span(variable);
        let name = file.slice(declared);
        let message =
            format!("returns a pointer to `{name}`, which is gone once the function returns");
        builder.checker.report(
            Diagnostic::new(diagnostics::LOCAL_ADDRESS_RETURNED, message)
                .label(owner, builder.body.exprs.span(value), "")
                .label(owner, declared, "declared here"),
        );
    }
}

/// `panic message`: the message is a plain string literal.
pub(crate) fn check_panic(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    message: Id<ast::Expr>,
) -> thir::Expr {
    let tree = &builder.checker.module().ast;
    let message = tree.unparenthesized(message);
    let span = tree.exprs.span(message);
    // shortcut: a plain string literal only, as there are no run-time
    // strings; take a string value once there are.
    if !matches!(
        tree.exprs[message],
        ast::Expr::String(ast::StringKind::Plain)
    ) {
        let checked = builder.add_expr(message, None);
        if builder.body.exprs[checked].ty != TypeId::INVALID {
            let what = "`panic` messages other than string literals";
            builder.checker.not_supported(span, what);
        }
        return thir::Expr::INVALID;
    }
    let message = builder.string_literal(span, TypeId::STR);
    thir::Expr {
        ty: TypeId::NEVER,
        kind: thir::ExprKind::Panic(builder.body.add(message, span)),
    }
}

/// `break` or `continue`, `jump`, at `span`: it leaves the innermost loop,
/// which must be inside the innermost function or value run on its own.
pub(crate) fn check_jump(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    jump: thir::ExprKind,
    span: Span,
) -> thir::Expr {
    let target = builder.leave_targets.last();
    if !matches!(target, Some(builder::LeaveTarget::Loop)) {
        let in_constant = matches!(target, Some(builder::LeaveTarget::ConstantValue));
        // Nothing follows the keyword in the expression's text.
        let word = builder.checker.module().ast.file.slice(span).to_string();
        if in_constant {
            report_no_value_produced(builder, &word, diagnostics::INVALID_STATEMENT, span);
        } else {
            let message = format!("`{word}` outside a loop");
            builder
                .checker
                .error(diagnostics::INVALID_STATEMENT, message, span);
        }
        return thir::Expr::INVALID;
    }
    thir::Expr {
        ty: TypeId::NEVER,
        kind: jump,
    }
}

/// Reports `word`, a `return`, `break` or `continue` at `span`, stopped by a
/// value worked out at compile time: it would leave that value without one.
fn report_no_value_produced(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    word: &str,
    code: diagnostics::Code,
    span: Span,
) {
    let owner = builder.checker.current_declaration();
    let diagnostic = Diagnostic::new(code, format!("`{word}` never produces a value")).label(
        owner,
        span,
        "a compile-time value needs one",
    );
    builder.checker.report(diagnostic);
}

/// Reports `checked`, the value of `written`, of the type `never`, used
/// where a value is needed: it marks what leaves, and in a choice each way
/// that does.
pub(crate) fn report_never_value(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    checked: &thir::Expr,
    written: Id<ast::Expr>,
) {
    let tree = &builder.checker.module().ast;
    let span = tree.exprs.span(tree.unwrapped(written));
    let owner = builder.checker.current_declaration();
    let why = match checked.kind {
        thir::ExprKind::Return(_) => Some("`return` leaves the function here"),
        thir::ExprKind::Break => Some("`break` leaves the loop here"),
        thir::ExprKind::Continue => Some("`continue` starts the loop's next turn here"),
        thir::ExprKind::Panic(_) => Some("`panic` stops the program here"),
        _ => None,
    };
    // A choice: each of its ways leaves, and the first two and the last
    // are marked where they do.
    let mut places = Vec::new();
    let (label, help) = if let Some(why) = why {
        let text = tree.file.slice(span);
        (
            format!("{why}, so no value comes out"),
            format!("to leave, write `{text};` as a statement of its own"),
        )
    } else {
        leaving_places(builder.body, &checked.kind, span, &mut places);
        places.sort_by_key(|place| place.start);
        (
            "every way through this leaves, so no value comes out".to_string(),
            "to leave, write it as a statement of its own".to_string(),
        )
    };
    let mut diagnostic = Diagnostic::new(
        diagnostics::INVALID_OPERATION,
        "the `never` type does not produce a value",
    )
    .label(owner, span, label);
    let hidden = places.len().saturating_sub(3);
    if hidden > 0 {
        places.drain(2..2 + hidden);
    }
    for place in places {
        diagnostic = diagnostic.label(owner, place, "leaves here");
    }
    diagnostic = diagnostic.note("the code that would use this value can never run");
    if hidden > 0 {
        diagnostic = diagnostic.note(format!("{hidden} more way(s) like these are not shown"));
    }
    let diagnostic = diagnostic.help(help, Vec::new());
    builder.checker.report(diagnostic);
}

/// Adds to `places` where each way through `kind`, a value at `span` of
/// the type `never`, leaves.
fn leaving_places(body: &thir::Body, kind: &thir::ExprKind, span: Span, places: &mut Vec<Span>) {
    let block = match *kind {
        thir::ExprKind::If {
            then, otherwise, ..
        } => {
            if let Some(otherwise) = otherwise {
                let otherwise_span = body.exprs.span(otherwise);
                leaving_places(body, &body.exprs[otherwise].kind, otherwise_span, places);
            }
            then
        }
        thir::ExprKind::Block(block) => block,
        _ => return places.push(span),
    };
    if let Some(leaving) = block_exit(body, block).or(body.blocks[block].tail) {
        leaving_places(
            body,
            &body.exprs[leaving].kind,
            body.exprs.span(leaving),
            places,
        );
    }
}

/// The first statement that necessarily leaves `block`, before its tail.
pub(crate) fn block_exit(body: &thir::Body, block: Id<thir::Block>) -> Option<Id<thir::Expr>> {
    body.children
        .lists
        .items(body.blocks[block].statements)
        .find_map(|statement| statement_exit(body, statement))
}

/// An expression statement that cannot reach the next statement.
pub(crate) fn statement_exit(
    body: &thir::Body,
    statement: Id<thir::Stmt>,
) -> Option<Id<thir::Expr>> {
    match body.stmts[statement] {
        thir::Stmt::Expression(value) if body.never_arrives(value) => Some(value),
        _ => None,
    }
}
