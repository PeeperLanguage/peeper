//! Checking a function body into THIR: its statements, and the names its
//! blocks declare.

mod assignments;
mod loops;

use std::num::NonZeroU32;

use arena::Id;
use arena::List;
use diagnostics::Diagnostic;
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
use model::thir::Variable;
use source::Span;
use tree::ast;
use tree::ast::Ident;

use crate::Checker;
use crate::Checking;
use crate::Context;
use crate::Frame;
use crate::base::builder;
use crate::base::builder::BindingSite;
use crate::concepts::leaving;

impl Checker<'_, '_> {
    /// Puts in `body` the THIR of the function `copy`, given its checked
    /// `signature` and use at `used_at`. Records its facts, as the body's
    /// one check, when the compile keeps them (`Checker::record`), and sets
    /// `has_errors` when the body has an error (`Body`);
    /// what `body` held is dropped, its memory kept. False, with `body`
    /// untouched, for a function without a body or usable signature.
    /// A failed constraint leaves the parameter and result types known,
    /// but prevents lowering. A generic given nothing is checked
    /// as its signature is, each type parameter standing for itself and no
    /// value for a `const` one (`own_arguments`): what its body names is
    /// found, and it reports what is wrong whatever those are.
    pub fn check_body(
        &mut self,
        copy: DeclarationCopy,
        signature: TypeId,
        used_at: Span,
        body: &mut Body,
    ) -> bool {
        let DeclarationCopy {
            definition,
            arguments,
        } = copy;
        let invalid_signature = self.tables.types.signature_failed(signature);
        let signature = if signature == TypeId::INVALID && arguments == ConstArguments::NONE {
            let found = &self.tables.module_checks[definition.module.index()].found;
            let Some(&ty) = found.failed_constraint_signatures.get(&definition.index) else {
                return false;
            };
            ty
        } else {
            signature
        };
        let Type::Function {
            parameters, result, ..
        } = &self.tables.types[signature]
        else {
            return false; // the signature's error was reported
        };
        let (parameters, result) = (parameters.clone(), *result);
        let arguments = match arguments {
            ConstArguments::NONE => self.own_arguments(definition),
            copy => copy,
        };
        let by = Checking::Body(copy);
        let module = self.tables.result_module(by).index();
        let reported = self.tables.module_checks[module].findings.len();
        self.tables.begin_result(by);
        // The body works with its signature's types, what they hold too.
        self.tables.read_copy(copy);
        self.read_types(Some(signature));
        let frame = Frame {
            definition,
            arguments,
            used_at,
            context: Context::Declaration,
        };
        let has_body = self.in_frame(frame, |checker| {
            let function = checker.function_declaration(definition);
            let Some(block) = function.body else {
                return false;
            };
            let tree = &checker.module().ast;
            body.clear();
            let outermost = builder::LeaveTarget::Function { result };
            let mut builder = builder::ThirBuilder::new(checker, body, outermost);
            let outermost = builder.body.add(
                Block {
                    parent: None,
                    statements: List::EMPTY,
                    tail: None,
                },
                tree.blocks.span(block),
            );
            builder.declare_parameters(function.signature, arguments, &parameters, outermost);
            if copy.arguments == ConstArguments::NONE {
                builder.record_body_parameters(definition);
            }
            // The `where` check has separate locals. Names after `in` in
            // the body's facts must refer to the body's bindings.
            for origin in tree.children.lists.items(function.signature.origins) {
                let span = tree.children.names.span(origin);
                if let Some(&position) = builder.innermost.get(tree.file.slice(span)) {
                    let local = builder.names[position].local;
                    builder
                        .checker
                        .record(span, FactKind::BoundParameter(local));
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
            builder.body.blocks[outermost].statements = builder.body.children.lists.add(&checked);
            true
        });
        self.tables.end_result();
        if !has_body {
            return false;
        }
        // A part of the signature that failed was reported with the signature,
        // and so was what a call of another function with such a signature
        // leaves here: an invalid expression, with nothing reported again.
        body.has_errors |= invalid_signature
            || self.tables.module_checks[module].reported_error(by, reported)
            || (body.exprs.ids()).any(|id| matches!(body.exprs[id].kind, ExprKind::Invalid));
        true
    }
}

impl<'a, 'p> builder::ThirBuilder<'a, '_, 'p> {
    /// Links signature facts to the parameters that actually bound in the
    /// body, in source order, and records accepted `const` value parameters
    /// that had no signature fact. Rejected parameters remain signature facts.
    fn record_body_parameters(&mut self, definition: ids::DefId) {
        let Some(by_result) = &mut self.checker.tables.facts else {
            return;
        };
        // The signature's facts, which its own result found.
        let signature = Checking::Declaration(ids::DeclarationCopy {
            definition,
            arguments: ConstArguments::NONE,
        });
        if let Some(facts) = by_result.get_mut(&signature) {
            let variables = self
                .names
                .iter()
                .filter_map(|declared| match declared.local {
                    local @ Local::Variable(_) => Some((self.body.declared_at(local), local)),
                    Local::Constant(_) => None,
                });
            let mut variables = variables.peekable();
            for fact in facts.iter_mut() {
                if matches!(fact.kind, FactKind::Parameter { .. })
                    && let Some(&(span, local)) = variables.peek()
                    && fact.span == span
                {
                    fact.kind = FactKind::BoundParameter(local);
                    variables.next();
                }
            }
        }
        for declared in &self.names {
            if let local @ Local::Constant(_) = declared.local {
                let span = self.body.declared_at(local);
                self.checker.record(span, FactKind::BoundParameter(local));
            }
        }
    }

    /// Declares the parameters of `signature`, of the function being
    /// checked, in `scope`: each one that is not `const` as a variable of
    /// its type in `types`, and each `const` value as a constant, the value
    /// `arguments` give it or, in the function's own body or signature
    /// (`own_arguments`), one known by its type only, each copy giving the
    /// value (`CheckedConstant::PerCopy`). A type parameter, `<T>` or
    /// `const T: type`, is a type (`resolve_global`). Nothing is recorded
    /// (`check_body`).
    pub(crate) fn declare_parameters(
        &mut self,
        signature: ast::Signature,
        arguments: ConstArguments,
        types: &[TypeId],
        scope: Id<Block>,
    ) {
        let tree = &self.checker.module().ast;
        // Empty, so nothing is allocated, for a function without `const` parameters.
        let given = self.checker.tables.types.arguments(arguments).to_vec();
        // The type parameters come first (`copy_parameters`).
        let mut given = given.into_iter().skip(signature.type_parameter_count());
        let mut types = types.iter();
        let visible_from = Some(self.body.blocks.span(scope).start);
        for parameter in tree.children.lists.items(signature.parameters) {
            let parameter = tree.children.params[parameter];
            let name = parameter.name.unwrap_or_default();
            if !parameter.constant {
                let ty = *types
                    .next()
                    .expect("the signature has each parameter that is not `const`");
                let variable = self.body.add(
                    Variable {
                        ty,
                        mutable: parameter.mutable,
                        initialized: true,
                        scope,
                        kept_by: None,
                        visible_from: None,
                        name: Some(name.text(&tree.file).into()),
                    },
                    name.span,
                );
                let local = Local::Variable(variable);
                self.bind(name, local, BindingSite::Parameter, visible_from);
                continue;
            }
            let given = given.next();
            if !matches!(tree.types[parameter.ty], ast::Type::Type) {
                // A copy is given the value; the own check knows only its
                // type, which the signature already read, with its facts.
                let constant = if let Some(ConstArgument::Value(constant)) = given {
                    constant
                } else {
                    let frame = Frame {
                        definition: self.checker.current_declaration(),
                        arguments,
                        used_at: tree.types.span(parameter.ty),
                        context: Context::Reread,
                    };
                    let ty = self
                        .checker
                        .in_frame(frame, |checker| checker.resolve_value_type(parameter.ty));
                    CheckedConstant::PerCopy(ty)
                };
                let constant = thir::LocalConstant {
                    value: Some(constant),
                    scope,
                    visible_from: None,
                };
                let constant = self.body.constants.push(constant, name.span);
                let local = Local::Constant(constant);
                self.bind(name, local, BindingSite::Parameter, visible_from);
            }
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
        // A copy's constants may rule out code.
        let in_copy = self.checker.in_copy();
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
            if in_copy {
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
        let checked = self.check_may_leave(tail, target);
        let value = if checked.ty.gives_no_value() {
            checked
        } else if let Some(result) = target {
            let checked = self.require(checked, tail, result);
            if reaches_tail && checked.ty != TypeId::INVALID && !self.checker.in_copy() {
                let fixes = vec![
                    self.checker
                        .fix(Span::at(span.start as usize), "return ".into()),
                    self.checker.fix(Span::at(span.end as usize), ";".into()),
                ];
                self.checker.report(
                    Diagnostic::new(
                        diagnostics::IMPLICIT_RETURN,
                        "write `return` to make the function result explicit",
                    )
                    .label(self.checker.current_declaration(), span, "")
                    .help("add `return` and a trailing `;`", fixes),
                );
            }
            let value = self.body.add(checked, span);
            leaving::return_expression(self, Some(value))
        } else {
            if checked.ty != TypeId::INVALID {
                let fix = self
                    .checker
                    .fix(Span::at(span.end as usize), ";".to_string());
                let found = self.checker.type_text(checked.ty);
                let message =
                    format!("this function has no result, so its body cannot end in a `{found}`");
                self.checker.report(
                    Diagnostic::new(diagnostics::INVALID_RETURN, message)
                        .label(self.checker.current_declaration(), span, "")
                        .help("end it with `;` to drop the value", vec![fix]),
                );
            }
            checked
        };
        let value = self.body.add(value, span);
        self.body.add(Stmt::Expression(value), span)
    }

    /// The reachable tail's type; without one, `never` when a statement
    /// always leaves, otherwise `void`.
    pub(crate) fn block_type(&self, block: Id<Block>) -> TypeId {
        if let Some(tail) = self.body.blocks[block].tail {
            return self.body.exprs[tail].ty;
        }
        if leaving::block_exit(self.body, block).is_some() {
            TypeId::NEVER
        } else {
            TypeId::VOID
        }
    }

    /// The THIR of `block`; the names it declares end with it. It is added
    /// before the blocks inside it. Its value is checked as `check_way`
    /// does, against `target`.
    pub(crate) fn check_block(
        &mut self,
        block: Id<ast::Block>,
        target: &mut Option<TypeId>,
    ) -> Id<Block> {
        let tree = &self.checker.module().ast;
        let enclosing = self.open_block(tree.blocks.span(block));
        self.close_block(tree.blocks[block], enclosing, &[], target)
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
        mut target: Option<TypeId>,
        span: Span,
    ) -> Expr {
        let condition = self.add_required(condition, TypeId::BOOL);
        let Some(then) = then else {
            return Expr::INVALID; // missing after a syntax error
        };
        // Without `else`, the `if` gives no value, so `then` gives none
        // either: unless one is needed, where the `if` itself is reported.
        target = match target {
            expected if otherwise.is_some() => expected,
            Some(ty) if !ty.gives_no_value() && ty != TypeId::INVALID => None,
            _ => Some(TypeId::VOID),
        };
        if let ExprKind::Constant(constant::Value::Bool(taken)) = self.body.exprs[condition].kind
            && self.checker.in_copy()
        {
            return match (taken, otherwise) {
                (true, _) => {
                    let then = self.check_block(then, &mut target);
                    let ty = self.block_type(then);
                    // Without `else`, it gives no value; it leaves when the
                    // way it takes does, as the way past it is not taken.
                    Expr {
                        ty: match otherwise {
                            None if ty != TypeId::NEVER => TypeId::VOID,
                            _ => ty,
                        },
                        kind: ExprKind::Block(then),
                    }
                }
                (false, Some(otherwise)) => self.check_way(otherwise, &mut target),
                (false, None) => Expr {
                    ty: TypeId::VOID,
                    kind: ExprKind::Block(self.add_block(span, |_| Vec::new())),
                },
            };
        }
        let then = self.check_block(then, &mut target);
        let then_type = self.block_type(then);
        let otherwise = otherwise.map(|otherwise| {
            let value = self.check_way(otherwise, &mut target);
            self.body
                .add(value, self.checker.module().ast.exprs.span(otherwise))
        });
        // Without `else`, the way past the `if` gives nothing.
        let otherwise_type =
            otherwise.map_or(TypeId::VOID, |otherwise| self.body.exprs[otherwise].ty);
        Expr {
            ty: self.choice_type([then_type, otherwise_type], target),
            kind: ExprKind::If {
                condition,
                then,
                otherwise,
            },
        }
    }

    /// The type of a choice whose ways give `ways`, checked against
    /// `target` (`check_way`): `never` when none arrives, `void` when one
    /// gives nothing, so the choice gives no value, else `target`.
    pub(crate) fn choice_type(
        &self,
        ways: impl IntoIterator<Item = TypeId>,
        target: Option<TypeId>,
    ) -> TypeId {
        let mut arrives = false;
        for way in ways {
            if way == TypeId::VOID {
                return TypeId::VOID;
            }
            arrives |= way != TypeId::NEVER;
        }
        match target {
            Some(ty) if arrives => ty,
            _ => TypeId::NEVER,
        }
    }

    /// One of the values that together give a value of one type: a block's
    /// tail, an `if`'s or a `match`'s ways. With `target`, the type the
    /// values before it gave or the one expected, `value` must be one; else
    /// the type it gives becomes `target`. A value of `never` fits any type,
    /// and a choice that gives nothing makes the one it is in give nothing
    /// too (`choice_type`): neither is made one.
    pub(crate) fn check_way(&mut self, value: Id<ast::Expr>, target: &mut Option<TypeId>) -> Expr {
        let checked = self.check_may_leave(value, *target);
        let checked = match *target {
            Some(ty) if !checked.ty.gives_no_value() => self.require(checked, value, ty),
            _ => checked,
        };
        if target.is_none() && !checked.ty.gives_no_value() {
            *target = Some(checked.ty);
        }
        checked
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
        let block = Block {
            parent: Some(self.block),
            statements: List::EMPTY,
            tail: None,
        };
        let block = self.body.add(block, span);
        let enclosing = std::mem::replace(&mut self.block, block);
        let statements: Vec<NonZeroU32> = build(self).into_iter().map(Id::into).collect();
        self.block = enclosing;
        self.body.blocks[block].statements = self.body.children.lists.add(&statements);
        block
    }

    /// Makes a new block, written at `span`, the current block, for names
    /// declared before its statements; gives the enclosing block and where
    /// its names start, for `close_block`.
    pub(crate) fn open_block(&mut self, span: Span) -> (Id<Block>, usize) {
        let opened = Block {
            parent: Some(self.block),
            statements: List::EMPTY,
            tail: None,
        };
        let opened = self.body.add(opened, span);
        let start = std::mem::replace(&mut self.block_start, self.names.len());
        (std::mem::replace(&mut self.block, opened), start)
    }

    /// Checks the statements of `written`, opened by `open_block`, after
    /// `first` (`check_statements`), then its tail against `target`
    /// (`check_way`), and makes `enclosing` the current block again.
    /// A block without a reachable tail does not constrain `target`.
    pub(crate) fn close_block(
        &mut self,
        written: ast::Block,
        enclosing: (Id<Block>, usize),
        first: &[Id<Stmt>],
        target: &mut Option<TypeId>,
    ) -> Id<Block> {
        let (mut statements, mut tail, reaches_tail) = self.check_statements(first, written);
        if !reaches_tail && let Some(tail) = tail.take() {
            let span = self.checker.module().ast.exprs.span(tail);
            let value = self.check_may_leave(tail, None);
            let value = self.body.add(value, span);
            statements.push(self.body.add(Stmt::Expression(value), span).into());
        }
        let statements = self.body.children.lists.add(&statements);
        let closed = self.block;
        self.body.blocks[closed].statements = statements;
        let tail = tail.map(|tail| {
            let value = self.check_way(tail, target);
            self.body
                .add(value, self.checker.module().ast.exprs.span(tail))
        });
        self.body.blocks[closed].tail = tail;
        for declared in self.names.drain(self.block_start..).rev() {
            match declared.hides {
                Some(outer) => self.innermost.insert(declared.name, outer),
                None => self.innermost.remove(declared.name),
            };
        }
        (self.block, self.block_start) = enclosing;
        closed
    }

    /// A variable of the current block with no name, made for the code at
    /// `span`.
    pub(crate) fn add_hidden_variable(
        &mut self,
        ty: TypeId,
        mutable: bool,
        span: Span,
    ) -> Id<Variable> {
        let variable = Variable {
            ty,
            mutable,
            initialized: true,
            scope: self.block,
            kept_by: None,
            visible_from: None,
            name: None,
        };
        self.body.add(variable, span)
    }

    /// Declares `name` in the current block as `local`, visible from
    /// `visible_from` (`bind`), recorded as what it is where it is declared.
    pub(crate) fn declare(&mut self, name: Ident, local: Local, visible_from: Option<u32>) {
        if self.bind(name, local, BindingSite::Block, visible_from) {
            self.checker
                .record(name.span, FactKind::Name(Symbol::Local(local)));
        }
    }

    /// Binds `name` as `local` in a block or the enclosing parameter list.
    /// On success `local` is visible from
    /// `visible_from` (`Variable::visible_from`). It may shadow a name of an
    /// outer scope until the scope ends. A name the scope already declares is
    /// reported and keeps its first meaning. A type's name, built-in or
    /// declared, is reported and stays the type's: a value never hides a
    /// type.
    fn bind(
        &mut self,
        name: Ident,
        local: Local,
        site: BindingSite,
        visible_from: Option<u32>,
    ) -> bool {
        let text = name.text(&self.checker.module().ast.file);
        if text.is_empty() {
            return false; // missing after a syntax error
        }
        if let Some(&position) = self.innermost.get(text)
            && position >= self.block_start
        {
            let first = self.body.declared_at(self.names[position].local);
            let place = match site {
                BindingSite::Parameter => "parameter list",
                BindingSite::Block => "block",
            };
            let diagnostic = Diagnostic::redeclared(
                self.checker.current_declaration(),
                text,
                place,
                name.span,
                first,
            );
            self.checker.report(diagnostic);
            return false;
        }
        // No local holds a type's name, so only top-level names can clash.
        let symbol = self.checker.resolve_global(text);
        if self
            .checker
            .report_type_name_taken(name.span, symbol, "a value")
        {
            return false;
        }
        let hides = self.innermost.insert(text, self.names.len());
        self.names.push(builder::Declared {
            name: text,
            local,
            site,
            hides,
        });
        match local {
            Local::Variable(variable) => {
                self.body.variables[variable].visible_from = visible_from;
            }
            Local::Constant(constant) => {
                self.body.constants[constant].visible_from = visible_from;
            }
        }
        true
    }

    /// What the name written at `span` stands for: a name of the current
    /// block or an outer one, else a top-level name (`Checker::resolve_global`),
    /// recorded (`Checker::record`). `None` after reporting that nothing
    /// declares it.
    pub(crate) fn resolve(&mut self, span: Span) -> Option<Symbol> {
        let name = self.checker.module().ast.file.slice(span);
        if let Some(&position) = self.innermost.get(name) {
            let declared = &self.names[position];
            let symbol = Symbol::Local(declared.local);
            let fact = match declared.site {
                BindingSite::Parameter => FactKind::BoundParameter(declared.local),
                BindingSite::Block => FactKind::Name(symbol),
            };
            self.checker.record(span, fact);
            return Some(symbol);
        }
        let Some(symbol) = self.checker.resolve_global(name) else {
            let locals = self.names.iter().map(|declared| declared.name);
            self.checker.report_unknown_name(name, span, locals);
            return None;
        };
        self.checker.record(span, FactKind::Name(symbol));
        Some(symbol)
    }

    /// The THIR of `statement`; `None` for a `const`, which only declares a
    /// name, and for a statement with an error. A destructuring `let` is a
    /// `let` for each name it gives: those before the last are added to
    /// `checked`, the current block's statements.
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
                    let value = self.check_const_statement(declaration);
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
                    let constant = self.body.constants.push(constant, name.span);
                    self.declare(name, Local::Constant(constant), visible_after(written));
                    return None;
                }
                ast::Stmt::Expression(value) => {
                    let checked = self.check_may_leave(value, None);
                    Stmt::Expression(self.body.add(checked, tree.exprs.span(value)))
                }
                // `let .{ a, b } = value;`: a `let` for each name, in this
                // block, so the names stay visible after it.
                ast::Stmt::Destructure { pattern, value } => {
                    let value = self.add_expr(value, None);
                    let subject = crate::destructure::subject(self, value, checked);
                    let place = subject.place(self, span);
                    let binds = crate::destructure::Binds {
                        lends: subject.lends,
                        visible_from: span.end,
                    };
                    let bindings = crate::destructure::destructure(self, place, pattern, binds)?;
                    let bindings = crate::destructure::with_whole_moved(self, subject, bindings);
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
                    let types = &self.checker.tables.types;
                    let ty = self.body.exprs[iterable].ty;
                    let walked = if let Type::Reference { target, .. } = types[ty] {
                        target
                    } else {
                        ty
                    };
                    // What walking a type each copy decides means, each copy
                    // decides; the own check, never lowered, checks the body
                    // as a range's.
                    if matches!(types[ty], Type::Range { .. })
                        || types[walked].is_decided_per_copy()
                    {
                        self.check_for_range(index, Some(value), iterable, body?)
                    } else {
                        self.check_for_array(index, value, iterable, body?)?
                    }
                }
            };
            Some(self.body.add(checked_statement, span))
        })
    }
}

#[cfg(test)]
mod tests;
