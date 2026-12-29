//! The builder that checks one piece of code into THIR, which the
//! statement and expression checks are methods of.

use std::cell::RefCell;

use arena::Id;
use model::semantic_types::TypeId;
use model::thir::Block;
use model::thir::Body;
use model::thir::Local;
use model::thir::Variable;
use rustc_hash::FxHashMap;
use source::Span;
use tree::ast::Ident;

use crate::Checker;
use crate::constants::DeferredCall;
use crate::expression::expected::PartialType;

/// Only a declaration that accepts `mut` can offer it as a fix.
pub(crate) enum Binding {
    Declared { mutable: bool },
    ReadOnly(&'static str),
}

#[derive(Clone, Copy)]
pub(crate) enum BindingSite {
    Parameter,
    Block,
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
    pub(crate) hides: Option<usize>,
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
    pub(crate) innermost: FxHashMap<&'p str, usize>,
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
}
