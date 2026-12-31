//! The builder that checks one piece of code into THIR, which the
//! statement and expression checks are methods of.

use std::cell::RefCell;
use std::collections::hash_map::Entry;

use crate::observe::FactKind;
use arena::Id;
use diagnostics::Diagnostic;
use mir::constant;
use model::semantic_types::{Type, TypeId};
use model::thir::{BindingSite, Block, Body, Expr, ExprKind, Local, Variable};
use rustc_hash::FxHashMap;
use source::Span;
use tree::ast::Ident;

use super::constants::DeferredCall;
use super::expression::expected::PartialType;
use crate::Checker;

/// A failed conversion rules out one type. Only the caller knows whether others fit.
pub(crate) trait Literal {
    fn value_at(self, target: &Type) -> Option<constant::Value>;
}

/// Only a declaration that accepts `mut` can offer it as a fix.
pub(crate) enum Binding {
    Declared { mutable: bool },
    ReadOnly(&'static str),
}

/// A name declared in a block, and what it stands for.
#[derive(Clone)]
pub(crate) struct Declared {
    pub(crate) local: Local,
    pub(crate) site: BindingSite,
    /// Set for variables that cannot take `mut`, such as a loop index.
    pub(crate) read_only_kind: Option<&'static str>,
    /// Where in `names` the declaration it hides is, which `innermost` names
    /// again when this one's block ends.
    hides: Option<usize>,
}

/// What a `return`, `break` or `continue` can leave: the code being
/// checked is in each, the innermost last.
pub(crate) enum LeaveTarget {
    /// A function's body: `return` leaves it, giving a `result`.
    Function { result: TypeId },
    /// A loop's body: `break` and `continue` leave it.
    Loop,
    /// A value run at compile time as a body of its own, which nothing
    /// leaves: no `return`, `break` or `continue` reaches past it.
    ConstantValue,
}

pub(crate) enum Evaluation {
    Runtime,
    Constant,
    /// The operand's type decides whether its value is needed at compile time.
    Pending(Vec<DeferredCall>),
}

/// Building the THIR of one piece of code: a function's body, or a
/// constant's value. It checks the code as it builds it.
pub(crate) struct ThirBuilder<'a, 'c, 'p> {
    /// The checker, borrowed for the build: its module, tables and
    /// diagnostics.
    pub checker: &'a mut Checker<'c, 'p>,
    pub body: &'a mut Body,
    /// The names declared in the enclosing blocks so far, innermost last.
    pub(crate) names: Vec<Declared>,
    /// Where in `names` each name's innermost declaration is, so a lookup
    /// costs the same however many names a long body declares.
    innermost: FxHashMap<&'p str, usize>,
    /// Where in `names` the current block's names start.
    pub(crate) block_start: usize,
    /// The current block, for the variables it declares.
    pub(crate) block: Id<Block>,
    pub(crate) leave_targets: Vec<LeaveTarget>,
    /// Whether the code being checked is in an `unsafe` statement.
    pub(crate) in_unsafe: bool,
    pub(crate) evaluation: Evaluation,
    /// Reuse the literal constraints of `1 + 2` in `1 + 2 + 3` even when the expected type changes.
    pub(crate) leading_numbers: RefCell<FxHashMap<usize, Option<PartialType>>>,
}

impl<'a, 'c, 'p> ThirBuilder<'a, 'c, 'p> {
    /// Start a function, constant or constraint list with its own root block.
    pub(crate) fn new(
        checker: &'a mut Checker<'c, 'p>,
        body: &'a mut Body,
        outermost: LeaveTarget,
        span: Span,
    ) -> ThirBuilder<'a, 'c, 'p> {
        let block = body.add_empty_block(None, span);
        ThirBuilder {
            checker,
            body,
            names: Vec::new(),
            innermost: FxHashMap::default(),
            block_start: 0,
            block,
            leave_targets: vec![outermost],
            in_unsafe: false,
            evaluation: Evaluation::Runtime,
            leading_numbers: RefCell::default(),
        }
    }

    /// In `let n: u8 = 300`, the token has a type even though its value does not fit.
    pub(crate) fn literal(&mut self, token: Span, ty: TypeId, source: impl Literal) -> Expr {
        self.checker.record(token, FactKind::Literal(ty));
        let Some(value) = source.value_at(&self.checker.tables.types[ty]) else {
            return Expr::INVALID;
        };
        Expr {
            ty,
            kind: ExprKind::Constant(value),
        }
    }

    fn new_variable(&self, ty: TypeId, mutable: bool) -> Variable {
        Variable {
            ty,
            mutable,
            initialized: true,
            scope: self.block,
            kept_by: None,
            visible_from: None,
            name: None,
        }
    }

    pub(crate) fn add_hidden_variable(
        &mut self,
        ty: TypeId,
        mutable: bool,
        span: Span,
    ) -> Id<Variable> {
        self.body.add(self.new_variable(ty, mutable), span)
    }

    pub(crate) fn add_named_variable(
        &mut self,
        name: Ident,
        ty: TypeId,
        mutable: bool,
        initialized: bool,
    ) -> Id<Variable> {
        let variable = Variable {
            initialized,
            name: Some(name.text(&self.checker.module().ast.file).into()),
            ..self.new_variable(ty, mutable)
        };
        self.body.add(variable, name.span)
    }

    pub(crate) fn local_binding(&self, name: &str) -> Option<&Declared> {
        self.innermost.get(name).map(|&index| &self.names[index])
    }

    /// Bind `local` and return the outer local it hides, if any. A duplicate
    /// in the same scope or a clash with a type leaves the first meaning intact.
    pub(crate) fn bind(
        &mut self,
        local: Local,
        site: BindingSite,
        visible_from: Option<u32>,
        read_only_kind: Option<&'static str>,
    ) -> Option<Local> {
        let span = self.body.declared_at(local);
        let text = self.checker.module().ast.file.slice(span);
        if text.is_empty() {
            return None; // missing after a syntax error
        }
        let entry = self.innermost.entry(text);
        let hides = match &entry {
            Entry::Occupied(previous) => Some(*previous.get()),
            Entry::Vacant(_) => None,
        };
        if let Some(position) = hides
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
            return None;
        }
        // No local holds a type's name, so only top-level names can clash.
        let symbol = self.checker.resolve_global(text);
        if self.checker.report_type_name_taken(span, symbol, "a value") {
            return None;
        }
        entry.insert_entry(self.names.len());
        self.names.push(Declared {
            local,
            site,
            read_only_kind,
            hides,
        });
        match local {
            Local::Variable(id) => self.body.variables[id].visible_from = visible_from,
            Local::Constant(id) => self.body.constants[id].visible_from = visible_from,
        }
        self.checker.record(span, FactKind::Binding { local, site });
        hides.map(|index| self.names[index].local)
    }

    /// A deferred expression needs its names back without redeclaring them or recording facts twice.
    pub(crate) fn restore_names(&mut self, names: &[Declared]) {
        let file = &self.checker.module().ast.file;
        for declared in names {
            let name = file.slice(self.body.declared_at(declared.local));
            let hides = self.innermost.insert(name, self.names.len());
            self.names.push(Declared { hides, ..*declared });
        }
    }

    pub(crate) fn pop_names(&mut self, start: usize) {
        let file = &self.checker.module().ast.file;
        for declared in self.names.drain(start..).rev() {
            let name = file.slice(self.body.declared_at(declared.local));
            match declared.hides {
                Some(outer) => self.innermost.insert(name, outer),
                None => self.innermost.remove(name),
            };
        }
    }
}
