//! Checking a function body into THIR: its statements, and the names its
//! blocks declare.

mod assignments;
mod locals;
mod loops;

use std::num::NonZeroU32;

use arena::Id;
use diagnostics::Diagnostic;
use diagnostics::fix::Fix;
use ids::ConstArguments;
use ids::DeclarationCopy;
use mir::constant;
use model::editor_facts::FactKind;
use model::semantic_types::CheckedConstant;
use model::semantic_types::ConstArgument;
use model::semantic_types::Type;
use model::semantic_types::TypeId;
use model::thir;
use model::thir::Block;
use model::thir::Body;
use model::thir::Expr;
use model::thir::ExprKind;
use model::thir::Local;
use model::thir::Stmt;
use model::thir::Symbol;
use source::Span;
use tree::ast;

use crate::Checker;
use crate::Checking;
use crate::builder;
use crate::builder::BindingSite;
use crate::concepts::leaving;
use crate::expression::expected::DeferredStep;
use crate::expression::expected::Expected;
use crate::expression::expected::PartialType;
use crate::expression::expected::Target;
use crate::functions::Signature;
use crate::results::Declaration;

/// One choice shares a target while checking its paths. Even with a known
/// target, `if b { return } else { return }` has type `never`.
pub(crate) struct Paths<'a> {
    target: Target<'a>,
    ty: TypeId,
}

impl<'a> Paths<'a> {
    fn new(target: Target<'a>) -> Self {
        Self {
            target,
            ty: TypeId::NEVER,
        }
    }

    fn expression(&self, kind: ExprKind) -> Expr {
        let ty = if self.ty.gives_no_value() {
            self.ty
        } else {
            self.target
                .result()
                .expect("a value establishes the target")
        };
        Expr { ty, kind }
    }

    /// The tests in a chain share its result, even if placement decides it later.
    pub(crate) fn add_joined(&mut self, body: &mut Body, kind: ExprKind, span: Span) -> Id<Expr> {
        let id = body.add(self.expression(kind), span);
        self.target.join(id);
        id
    }
}

/// A path that exits contributes nothing. A path that continues without a
/// value makes the whole choice void. Otherwise keep the first value's type.
pub(crate) fn choice_type(first: TypeId, next: TypeId) -> TypeId {
    if first == TypeId::NEVER || next == TypeId::VOID {
        next
    } else {
        first
    }
}

impl Checker<'_, '_> {
    /// Check `copy` with its current signature and return that signature
    /// for lowering. Without a body or usable parameter types, leave
    /// `body` untouched and return `None`. A failed constraint still lets
    /// us check the body, but the call signature stays invalid.
    /// A generic declaration is checked with its own parameters, so
    /// errors common to every copy are found even without a caller.
    pub fn check_body(
        &mut self,
        copy: DeclarationCopy,
        used_at: Span,
        body: &mut Body,
    ) -> Option<TypeId> {
        let call_type = self.body_signature(copy, used_at);
        let DeclarationCopy {
            definition,
            arguments,
        } = copy;
        let signature = if call_type == TypeId::INVALID && arguments == ConstArguments::NONE {
            let checks = &self.tables.module_checks[definition.module.index()];
            let Some(Declaration::Function(Signature::FailedConstraint(ty))) =
                checks.declarations[definition.index as usize]
            else {
                return None;
            };
            ty
        } else {
            call_type
        };
        let Type::Function {
            parameters, result, ..
        } = &self.tables.types[signature]
        else {
            return None; // the signature's error was reported
        };
        let (parameters, result) = (parameters.clone(), *result);
        let by = Checking::Body(copy);
        let module = self.tables.result_module(by).index();
        let before = self.tables.module_checks[module]
            .emitted_diagnostics()
            .len();
        let has_body = self.in_result(by, used_at, |checker| {
            // Record the signature's dependencies under the body that uses it.
            checker.read_copy_type(copy, signature);
            let function = checker.function_declaration(definition);
            let Some(block) = function.body else {
                return false;
            };
            let tree = &checker.module().ast;
            body.clear();
            let outermost = builder::LeaveTarget::Function { result };
            let mut builder =
                builder::ThirBuilder::new(checker, body, outermost, tree.blocks.span(block));
            builder.declare_parameters(function.signature, &parameters);
            if copy.arguments == ConstArguments::NONE {
                builder.record_body_parameters(definition);
            }
            // The `where` check has separate locals. Names after `in` in
            // the body's facts must refer to the body's bindings.
            for origin in tree.children.lists.items(function.signature.origins) {
                let span = tree.children.names.span(origin);
                if let Some(binding) = builder.local_binding(tree.file.slice(span)) {
                    builder
                        .checker
                        .record(span, FactKind::BoundParameter(binding.local));
                }
            }
            // The body's names are a scope inside the parameters' own, so a
            // `let` there may hide a parameter, as an inner block's may hide
            // an outer name.
            builder.block_start = builder.names.len();
            // Even an unreachable function tail must match the declared result.
            let (mut checked, tail, reaches_tail) =
                builder.check_statements(&[], tree.blocks[block]);
            if let Some(tail) = tail {
                let result = builder.check_body_tail(tail, result, reaches_tail);
                checked.push(result.into());
            }
            builder.body.blocks[builder.block].statements =
                builder.body.children.lists.add(&checked);
            true
        });
        if !has_body {
            return None;
        }
        body.has_errors |= self.tables.types.signature_failed(call_type)
            || self.tables.module_checks[module]
                .diagnostics
                .has_error_since(by, before);
        Some(call_type)
    }
}

impl<'a, 'p> builder::ThirBuilder<'a, '_, 'p> {
    /// Bind value parameters in the current block. A `const` parameter
    /// gets its value from the active copy. The original declaration knows
    /// only its type. Type parameters resolve as types (`resolve_global`).
    pub(crate) fn declare_parameters(&mut self, signature: ast::Signature, types: &[TypeId]) {
        let tree = &self.checker.module().ast;
        let arguments = self.checker.frame().source.arguments;
        let mut copy_place = signature.type_parameter_count();
        let mut types = types.iter().copied();
        let visible_from = Some(self.body.blocks.span(self.block).start);
        for parameter in tree.children.lists.items(signature.parameters) {
            let parameter = tree.children.params[parameter];
            if tree.is_type_parameter(parameter) {
                continue;
            }
            let given = if parameter.constant {
                let argument = &self.checker.tables.types.arguments(arguments)[copy_place];
                copy_place += 1;
                Some(argument)
            } else {
                None
            };
            let ty = types.next().expect("each value parameter has a type");
            let name = parameter.name.unwrap_or_default();
            let local = if let Some(argument) = given {
                let value = match argument {
                    ConstArgument::Value(value) => value.clone(),
                    ConstArgument::Type(_) => CheckedConstant::PerCopy(ty),
                };
                let constant = thir::LocalConstant {
                    value: Some(value),
                    scope: self.block,
                    visible_from: None,
                };
                Local::Constant(self.body.constants.push(constant, name.span))
            } else {
                Local::Variable(self.add_named_variable(name, ty, parameter.mutable, true))
            };
            let borrowed_self = matches!(tree.types[parameter.ty], ast::Type::Reference { .. })
                && tree.is_self(parameter);
            let read_only_kind = borrowed_self.then_some("borrowed `self`");
            self.bind(local, BindingSite::Parameter, visible_from, read_only_kind);
        }
    }

    /// The THIR of `written`'s statements, in the current block, after
    /// `first`, the statements the checker made for the block, with the tail
    /// still to check and whether control reaches it. In a copy, the code after
    /// an `if` its constants decided that always leaves the block is not
    /// checked: it may be wrong for those constants, as `n - 1` past
    /// `if n == 0 { return 0; }` for an unsigned `n` of 0.
    fn check_statements(
        &mut self,
        first: &[Id<Stmt>],
        written: ast::Block,
    ) -> (Vec<NonZeroU32>, Option<Id<ast::Expr>>, bool) {
        let ast::Block { statements, tail } = written;
        let mut checked: Vec<NonZeroU32> = Vec::with_capacity(first.len() + statements.len());
        checked.extend(first.iter().map(|&statement| NonZeroU32::from(statement)));
        let mut reaches_tail = !first
            .iter()
            .any(|&stmt| leaving::statement_exit(self.body, stmt).is_some());
        for written in self.checker.module().ast.children.lists.items(statements) {
            let Some(statement) = self.check_statement(written, &mut checked) else {
                continue;
            };
            checked.push(statement.into());
            if leaving::statement_exit(self.body, statement).is_none() {
                continue;
            }
            reaches_tail = false;
            // A decided `if` in a copy may make otherwise invalid code
            // unreachable. A written `return` still permits checking it.
            if !self.checker.frame().is_original() {
                let tree = &self.checker.module().ast;
                let decided = matches!(
                    tree.stmts[written],
                    ast::Stmt::Expression(value)
                        if matches!(tree.exprs[tree.unwrapped(value)], ast::Expr::If { .. })
                ) && !matches!(
                    self.body.stmts[statement],
                    Stmt::Expression(value) if matches!(self.body.exprs[value].kind, ExprKind::If { .. })
                );
                if decided {
                    return (checked, None, false);
                }
            }
        }
        (checked, tail, reaches_tail)
    }

    /// The statement that ends the function body with `tail`, its last
    /// expression, for a function whose result is `result`: `return tail`;
    /// `tail` itself when it leaves, or, without a result, when it gives no
    /// value, as it must.
    fn check_body_tail(
        &mut self,
        tail: Id<ast::Expr>,
        result: TypeId,
        reaches_tail: bool,
    ) -> Id<Stmt> {
        let span = self.checker.module().ast.exprs.span(tail);
        let target = (result != TypeId::VOID).then_some(result);
        let checked = self.check_way(tail, &mut target.into());
        let value = if checked.ty.gives_no_value() {
            checked
        } else if target.is_some() {
            if reaches_tail && checked.ty != TypeId::INVALID && self.checker.frame().is_original() {
                let owner = self.checker.current_declaration();
                let fixes = vec![
                    Fix::insert(owner, span.start, "return "),
                    Fix::insert(owner, span.end, ";"),
                ];
                self.checker.report(
                    Diagnostic::new(
                        diagnostics::IMPLICIT_RETURN,
                        "write `return` to make the function result explicit",
                    )
                    .label(owner, span, "")
                    .help("add `return` and a trailing `;`", fixes),
                );
            }
            let value = self.body.add(checked, span);
            leaving::return_expression(self, Some(value))
        } else {
            if checked.ty != TypeId::INVALID {
                let owner = self.checker.current_declaration();
                let fix = Fix::insert(owner, span.end, ";");
                let found = self.checker.type_text(checked.ty);
                let message =
                    format!("this function has no result, so its body cannot end in a `{found}`");
                self.checker.report(
                    Diagnostic::new(diagnostics::INVALID_RETURN, message)
                        .label(owner, span, "")
                        .help("end it with `;` to drop the value", vec![fix]),
                );
            }
            checked
        };
        let value = self.body.add(value, span);
        self.body.add(Stmt::Expression(value), span)
    }

    /// A block on its own keeps the actual tail type, including a failed check.
    pub(crate) fn check_block(&mut self, block: Id<ast::Block>, target: Target<'_>) -> Expr {
        let mut paths = Paths::new(target);
        let checked = self.block_path(block, &mut paths);
        Expr {
            ty: paths.ty,
            kind: ExprKind::Block(checked),
        }
    }

    fn block_path(&mut self, block: Id<ast::Block>, paths: &mut Paths<'_>) -> Id<Block> {
        let tree = &self.checker.module().ast;
        let enclosing = self.open_block(tree.blocks.span(block));
        self.close_block(tree.blocks[block], enclosing, &[], paths)
    }

    /// A feature supplies the tests and bodies. Each path contributes its
    /// result as it is checked, before its local names go out of scope.
    pub(crate) fn check_choice(
        &mut self,
        target: Target<'_>,
        build: impl FnOnce(&mut Self, &mut Paths<'_>) -> ExprKind,
    ) -> Expr {
        let mut paths = Paths::new(target);
        let kind = build(self, &mut paths);
        paths.expression(kind)
    }

    fn add_path(
        &mut self,
        value: Option<Id<ast::Expr>>,
        paths: &mut Paths<'_>,
    ) -> Option<Id<Expr>> {
        let checked = value.map(|value| self.add_path_value(value, &mut paths.target));
        let ty = checked.map_or(TypeId::VOID, |id| self.body.exprs[id].ty);
        paths.ty = choice_type(paths.ty, ty);
        checked
    }

    /// Record leaf values in a flat list, even in a long chain of else-if blocks.
    fn add_path_value(&mut self, written: Id<ast::Expr>, target: &mut Target<'_>) -> Id<Expr> {
        let span = self.checker.module().ast.exprs.span(written);
        let (width, steps, saved_names) = match target {
            Target::Known(hint) => {
                let value = self.check_way(written, hint);
                return self.body.add(value, span);
            }
            Target::Unplaced {
                width,
                steps,
                saved_names,
                ..
            } => (*width, steps, saved_names),
            Target::Resolved(..) => unreachable!("only calls resume with a resolved callee"),
        };
        let start = steps.len();
        let (input, value) = self.check_partial(written, width, None, false, steps, saved_names);
        let pending_in_unsafe = value.is_none().then_some(self.in_unsafe);
        let result = self.body.add(value.unwrap_or(Expr::UNDECIDED), span);
        if self.body.exprs[result].ty.gives_no_value() {
            return result;
        }
        if steps.len() != start {
            target.join(result);
            return result;
        }
        if pending_in_unsafe.is_some() && **saved_names < self.names.len() {
            steps.push(DeferredStep::Enter(self.names[**saved_names..].to_vec()));
            **saved_names = self.names.len();
        }
        steps.push(DeferredStep::Value {
            written,
            result,
            input,
            block: self.block,
            pending_in_unsafe,
        });
        result
    }

    /// `if condition { } else ...`: the value of its branches
    /// (`check_way`), checked against `target`; without `else`, `void`.
    /// In a copy, a condition its constants decide gives the one branch it
    /// takes, which alone is checked.
    pub(crate) fn check_if(
        &mut self,
        condition: Id<ast::Expr>,
        then: Option<Id<ast::Block>>,
        otherwise: Option<Id<ast::Expr>>,
        mut target: Target<'_>,
        span: Span,
    ) -> Result<Expr, PartialType> {
        let condition = self.add_required(condition, TypeId::BOOL);
        let Some(then) = then else {
            return Ok(Expr::INVALID); // missing after a syntax error
        };
        // Without `else`, the `if` gives no value, so `then` gives none
        // either: unless one is needed, where the `if` itself is reported.
        if otherwise.is_none() {
            target = match target.result() {
                Some(ty) if !ty.gives_no_value() && ty != TypeId::INVALID => {
                    Target::Known(Expected::Infer(None))
                }
                _ => Target::Known(Expected::Exact(TypeId::VOID)),
            };
        }
        if let ExprKind::Constant(constant::Value::Bool(taken)) = self.body.exprs[condition].kind
            && !self.checker.frame().is_original()
        {
            return Ok(match (taken, otherwise) {
                (true, _) => {
                    let mut value = self.check_block(then, target);
                    // Without `else`, it gives no value; it leaves when the
                    // way it takes does, as the way past it is not taken.
                    if otherwise.is_none() && value.ty != TypeId::NEVER {
                        value.ty = TypeId::VOID;
                    }
                    value
                }
                (false, Some(otherwise)) => {
                    let Target::Known(mut hint) = target else {
                        return self.check_with_target(otherwise, target.value_only());
                    };
                    self.check_way(otherwise, &mut hint)
                }
                (false, None) => Expr {
                    ty: TypeId::VOID,
                    kind: ExprKind::Block(self.body.add_empty_block(Some(self.block), span)),
                },
            });
        }
        Ok(self.check_choice(target, |builder, paths| ExprKind::If {
            condition,
            then: builder.block_path(then, paths),
            otherwise: builder.add_path(otherwise, paths),
        }))
    }

    /// The first branch that produces a value sets the inferred type.
    /// A branch that leaves never needs a conversion.
    pub(crate) fn check_way(&mut self, value: Id<ast::Expr>, expected: &mut Expected<'_>) -> Expr {
        let checked = self.check_may_leave(value, *expected);
        if checked.ty.gives_no_value() {
            return checked;
        }
        match expected.target() {
            None => {
                *expected = Expected::Exact(checked.ty);
                checked
            }
            Some(ty) if ty != TypeId::INVALID => self.require(checked, value, ty),
            _ => Expr {
                ty: TypeId::INVALID,
                ..checked
            },
        }
    }

    /// A block inside the current one, made for the code at `span`, of the
    /// statements `build` gives, which declare no name; the hidden
    /// variables `build` makes end with it. It is added before the blocks
    /// `build` adds.
    pub(crate) fn add_block(
        &mut self,
        span: Span,
        build: impl FnOnce(&mut Self) -> Vec<Id<Stmt>>,
    ) -> Id<Block> {
        let block = self.body.add_empty_block(Some(self.block), span);
        let enclosing = std::mem::replace(&mut self.block, block);
        let statements = build(self);
        self.block = enclosing;
        self.body.blocks[block].statements = self.body.children.lists.add_ids(&statements);
        block
    }

    /// Makes a new block, written at `span`, the current block, for names
    /// declared before its statements; gives the enclosing block and where
    /// its names start, for `close_block`.
    pub(crate) fn open_block(&mut self, span: Span) -> (Id<Block>, usize) {
        let opened = self.body.add_empty_block(Some(self.block), span);
        let start = std::mem::replace(&mut self.block_start, self.names.len());
        (std::mem::replace(&mut self.block, opened), start)
    }

    /// Checks the statements of `written`, opened by `open_block`, after
    /// `first` (`check_statements`), then its reachable tail against the shared
    /// target, and makes `enclosing` the current block again.
    pub(crate) fn close_block(
        &mut self,
        written: ast::Block,
        enclosing: (Id<Block>, usize),
        first: &[Id<Stmt>],
        paths: &mut Paths<'_>,
    ) -> Id<Block> {
        let (mut statements, tail, reaches_tail) = self.check_statements(first, written);
        if !reaches_tail && let Some(tail) = tail {
            let span = self.checker.module().ast.exprs.span(tail);
            let value = self.check_may_leave(tail, None);
            let value = self.body.add(value, span);
            statements.push(self.body.add(Stmt::Expression(value), span).into());
        }
        self.body.blocks[self.block].statements = self.body.children.lists.add(&statements);
        if reaches_tail {
            self.body.blocks[self.block].tail = self.add_path(tail, paths);
        }
        if let Target::Unplaced {
            steps, saved_names, ..
        } = &mut paths.target
            && **saved_names > self.block_start
        {
            steps.push(DeferredStep::Leave(self.block_start));
            **saved_names = self.block_start;
        }
        self.pop_names(self.block_start);
        let closed = self.block;
        (self.block, self.block_start) = enclosing;
        closed
    }

    /// Use each checked result once. Only values waiting for a type need their names back.
    /// Keep the common evidence separate from the type used for evaluation.
    pub(crate) fn finish_branches(
        &mut self,
        mut value: Expr,
        steps: &[DeferredStep],
        hint: Expected<'_>,
    ) -> (Expr, Option<PartialType>) {
        let ty = hint.target().unwrap_or(TypeId::INVALID);
        let mut minimum: Option<PartialType> = None;
        let mut valid = !value.is_invalid();
        for step in steps {
            let (written, result, block, pending, input) = match step {
                DeferredStep::Enter(names) => {
                    for declared in names {
                        let span = self.body.declared_at(declared.local);
                        let name = self.checker.module().ast.file.slice(span);
                        self.push_name(
                            name,
                            declared.local,
                            declared.site,
                            declared.read_only_kind,
                        );
                    }
                    continue;
                }
                &DeferredStep::Leave(start) => {
                    self.pop_names(start);
                    continue;
                }
                &DeferredStep::Join(id) => {
                    self.body.exprs[id].ty = ty;
                    continue;
                }
                &DeferredStep::Value {
                    written,
                    result,
                    block,
                    pending_in_unsafe,
                    input,
                } => (written, result, block, pending_in_unsafe, input),
            };
            let outer = std::mem::replace(&mut self.block, block);
            let mut checked = if let Some(in_unsafe) = pending {
                let old = std::mem::replace(&mut self.in_unsafe, in_unsafe);
                let checked = self.check_may_leave(written, hint);
                self.in_unsafe = old;
                checked
            } else {
                std::mem::replace(&mut self.body.exprs[result], Expr::INVALID)
            };
            if ty == TypeId::INVALID {
                minimum = match minimum {
                    None => Some(input),
                    Some(prior) => prior.common(self.checker, input),
                };
                valid &= minimum.is_some();
            } else {
                checked = self.require(checked, written, ty);
            }
            self.block = outer;
            valid &= !checked.is_invalid();
            self.body.exprs[result] = checked;
        }
        if !value.ty.gives_no_value() {
            value.ty = if valid { ty } else { TypeId::INVALID };
        }
        (value, minimum.filter(|_| valid))
    }

    fn pop_names(&mut self, start: usize) {
        let file = &self.checker.module().ast.file;
        for declared in self.names.drain(start..).rev() {
            let name = file.slice(self.body.declared_at(declared.local));
            match declared.hides {
                Some(outer) => self.innermost.insert(name, outer),
                None => self.innermost.remove(name),
            };
        }
    }

    /// Restoring a name for a deferred expression must not redeclare it or emit editor facts twice.
    fn push_name(
        &mut self,
        text: &'p str,
        local: Local,
        site: BindingSite,
        read_only_kind: Option<&'static str>,
    ) {
        let hides = self.innermost.insert(text, self.names.len());
        self.names.push(builder::Declared {
            local,
            site,
            read_only_kind,
            hides,
        });
    }

    /// Binds `local` in a block or the enclosing parameter list.
    /// On success `local` is visible from
    /// `visible_from` (`Variable::visible_from`). It may shadow a name of an
    /// outer scope until the scope ends. A name the scope already declares is
    /// reported and keeps its first meaning. A type's name, built-in or
    /// declared, is reported and stays the type's: a value never hides a
    /// type.
    fn bind(
        &mut self,
        local: Local,
        site: BindingSite,
        visible_from: Option<u32>,
        read_only_kind: Option<&'static str>,
    ) {
        let span = self.body.declared_at(local);
        let text = self.checker.module().ast.file.slice(span);
        if text.is_empty() {
            return; // missing after a syntax error
        }
        if let Some(&position) = self.innermost.get(text)
            && position >= self.block_start
        {
            let first = self.body.declared_at(self.names[position].local);
            let place = match site {
                BindingSite::Parameter => "parameter list",
                BindingSite::Block => "block",
            };
            let owner = self.checker.current_declaration();
            self.checker
                .report(Diagnostic::redeclared(owner, text, place, span, first));
            return;
        }
        // No local holds a type's name, so only top-level names can clash.
        let symbol = self.checker.resolve_global(text);
        if self.checker.report_type_name_taken(span, symbol, "a value") {
            return;
        }
        self.push_name(text, local, site, read_only_kind);
        match local {
            Local::Variable(id) => self.body.variables[id].visible_from = visible_from,
            Local::Constant(id) => self.body.constants[id].visible_from = visible_from,
        }
        if matches!(site, BindingSite::Block) {
            self.checker
                .record(span, FactKind::Name(Symbol::Local(local)));
        }
    }

    /// What the name written at `span` stands for: a name of the current
    /// block or an outer one, else a top-level name (`Checker::resolve_global`),
    /// recorded (`Checker::record`). `None` after reporting that nothing
    /// declares it.
    pub(crate) fn resolve(&mut self, span: Span) -> Option<Symbol> {
        let found = self.lookup(span);
        if found.is_none() {
            let file = &self.checker.module().ast.file;
            let locals = self
                .names
                .iter()
                .map(|declared| file.slice(self.body.declared_at(declared.local)));
            self.checker
                .report_unknown_name(file.slice(span), span, locals);
        }
        found
    }

    /// A missing name in an incomplete call needs its parameter's namespace
    /// before we can suggest a replacement.
    pub(crate) fn lookup(&mut self, span: Span) -> Option<Symbol> {
        let name = self.checker.module().ast.file.slice(span);
        if let Some(declared) = self.local_binding(name) {
            let symbol = Symbol::Local(declared.local);
            let fact = match declared.site {
                BindingSite::Parameter => FactKind::BoundParameter(declared.local),
                BindingSite::Block => FactKind::Name(symbol),
            };
            self.checker.record(span, fact);
            return Some(symbol);
        }
        let symbol = self.checker.resolve_global(name)?;
        self.checker.record(span, FactKind::Name(symbol));
        Some(symbol)
    }

    /// The THIR of `statement`, or `None` for a bare name, a `const` with
    /// no remaining uses, or a statement with an error. A destructuring
    /// `let` adds all but its last binding to the current block's `checked`.
    #[deny(
        clippy::wildcard_enum_match_arm,
        clippy::match_wildcard_for_single_variants
    )]
    fn check_statement(
        &mut self,
        statement: Id<ast::Stmt>,
        checked: &mut Vec<NonZeroU32>,
    ) -> Option<Id<Stmt>> {
        // Blocks in blocks and long `else if` chains are a deep recursion.
        source::grow_stack(|| {
            let tree = &self.checker.module().ast;
            let span = tree.stmts.span(statement);
            // A statement cut short makes no name visible.
            let visible_after = |value: Option<Id<ast::Expr>>| {
                let cut_short = value.is_some_and(|value| tree.ends_in_hole(value));
                (!cut_short).then_some(span.end)
            };
            let checked_statement = match tree.stmts[statement] {
                // The statement itself, so a name it declares stays visible.
                ast::Stmt::Unsafe(inner) => {
                    let enclosing = std::mem::replace(&mut self.in_unsafe, true);
                    let last = self.check_statement(inner, checked);
                    self.in_unsafe = enclosing;
                    return last;
                }
                ast::Stmt::Let {
                    mutable,
                    name,
                    ty,
                    value,
                } => self.check_let_statement(mutable, name, ty, value, visible_after(value)),
                ast::Stmt::Const(declaration) => {
                    let (value, uses) = match self.check_const_initializer(declaration) {
                        Some((value, uses)) => (Some(value), uses),
                        None => (None, None),
                    };
                    // An unused constant leaves no expression to reject at lowering.
                    self.body.has_errors |= value.is_none();
                    let ast::Decl::Const {
                        name,
                        value: written,
                        ..
                    } = tree.decls[declaration]
                    else {
                        unreachable!("a const statement holds a const declaration")
                    };
                    let constant = thir::LocalConstant {
                        value,
                        scope: self.block,
                        visible_from: None,
                    };
                    let local = Local::Constant(self.body.constants.push(constant, name.span));
                    self.bind(local, BindingSite::Block, visible_after(written), None);
                    Stmt::Expression(uses?)
                }
                ast::Stmt::Expression(value) => {
                    let checked = self.check_may_leave(value, None);
                    // Resolution records the name for the editor. An identity
                    // cast can also yield a Variable, but takes its value.
                    if matches!(checked.kind, ExprKind::Variable(_))
                        && !checked.is_invalid()
                        && matches!(tree.exprs[tree.unwrapped(value)], ast::Expr::Name { .. })
                    {
                        return None;
                    }
                    Stmt::Expression(self.body.add(checked, tree.exprs.span(value)))
                }
                // `let .{ a, b } = value;`: a `let` for each name, in this
                // block, so the names stay visible after it.
                ast::Stmt::Destructure { pattern, value } => {
                    let value = self.add_expr(value, None);
                    let subject = crate::destructure::subject(self, value, checked);
                    let binds = crate::destructure::Binds {
                        lends: subject.lends,
                        visible_from: span.end,
                    };
                    let mut bindings =
                        crate::destructure::destructure(self, subject.place, pattern, binds)?;
                    subject.locate_if_ignored(self.body, &mut bindings);
                    let (&last, before) = bindings.split_last()?;
                    checked.extend(before.iter().map(|&binding| NonZeroU32::from(binding)));
                    return Some(last);
                }
                ast::Stmt::Loop { control, body } => 'checked: {
                    let mut condition = None;
                    if let Some(control) = control {
                        let checked = self.check_expr(control, None);
                        let control_span = tree.exprs.span(control);
                        if let Type::Range { .. } = self.checker.tables.types[checked.ty] {
                            let range = self.body.add(checked, control_span);
                            break 'checked self.check_for_range(None, None, range, body?);
                        }
                        let checked = self.require(checked, control, TypeId::BOOL);
                        condition = Some(self.body.add(checked, control_span));
                    }
                    let body = body.map(|body| {
                        let enclosing = self.open_block(tree.blocks.span(body));
                        self.check_loop_body(body, enclosing, &[])
                    });
                    Stmt::Loop {
                        condition,
                        body: body?, // missing after a syntax error
                    }
                }
                ast::Stmt::ForIn {
                    index,
                    value,
                    iterable,
                    body,
                } => {
                    let iterable = self.add_expr(iterable, None);
                    self.check_for_in(index, value, iterable, body?)
                }
            };
            Some(self.body.add(checked_statement, span))
        })
    }
}

#[cfg(test)]
mod tests;
