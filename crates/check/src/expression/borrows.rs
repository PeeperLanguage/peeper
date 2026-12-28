//! Checking what lends a place: `&` and `&mut`, `@`, a reference lent
//! again, and whether a place can be lent or written.

use arena::Id;
use diagnostics::Diagnostic;
use mir::constant;
use model::semantic_types::Type;
use model::semantic_types::TypeId;
use model::thir::Expr;
use model::thir::ExprKind;
use model::thir::Local;
use model::thir::Variable;
use source::Span;
use tree::ast;

use crate::builder;

/// Assignment needs storage for the whole value. A mutable borrow only
/// needs permission to change the value it reaches.
pub(crate) enum PlaceUse {
    Assign,
    BorrowMutably,
    TakeAddress,
}

/// An immutable binding can hold a mutable pointer. Only one of them
/// decides whether a particular place can be written.
#[derive(Clone, Copy)]
pub(crate) enum Storage {
    Binding(Id<Variable>),
    Through(Id<Expr>),
}

impl builder::ThirBuilder<'_, '_, '_> {
    /// A `&place` or `&mut place` reference to the checked place `place`.
    /// `&mut` needs a place that can be written.
    pub(crate) fn check_borrow(&mut self, mutable: bool, place: Id<Expr>) -> Expr {
        if self.reports_no_value(place, "borrow") {
            return Expr::INVALID;
        }
        let target = self.body.exprs[place].ty;
        let ty = self.checker.reference_type(mutable, target);
        if ty == TypeId::INVALID {
            return Expr::INVALID;
        }
        self.borrow_as(ty, place)
    }

    /// A borrow of the checked place `place` as `ty`, a reference or slice
    /// (`check_lending`).
    pub(crate) fn borrow_as(&mut self, ty: TypeId, place: Id<Expr>) -> Expr {
        self.check_lending(ty, place);
        Expr {
            ty,
            kind: ExprKind::Borrow(place),
        }
    }

    /// Makes the checked place `place` one that can be lent as `ty`, a
    /// reference or slice (`make_place`). A `&mut` or `&mut []` needs a place
    /// that can be written, else that is reported but the place is still
    /// lent, so checking goes on; a slice place lent again as a slice
    /// (`lends_slice_elements`) is decided by its own type, never the
    /// variable holding it, unless it is behind a shared reference, through
    /// which nothing is written.
    pub(crate) fn check_lending(&mut self, ty: TypeId, place: Id<Expr>) {
        if self.checker.tables.types[ty].borrows() != Some(true) {
            self.make_place(place);
            return;
        }
        let (start, storage) = self.place_root(place);
        // Each `&mut` of a constant gets a copy to change.
        let variable = self.place_variable(start);
        let mut storage = storage.unwrap_or(Storage::Binding(variable));
        if self
            .checker
            .tables
            .types
            .lends_slice_elements(self.body.exprs[place].ty, ty)
        {
            if matches!(storage, Storage::Through(_))
                && !self.check_writable(place, storage, PlaceUse::BorrowMutably)
            {
                return;
            }
            storage = Storage::Through(place);
        }
        self.check_writable(place, storage, PlaceUse::BorrowMutably);
    }

    /// `@place`, written at `span`: the address of the place
    /// `place`, which must be a place that can be written and not in a
    /// temporary's own storage.
    pub(super) fn check_address(&mut self, place: Id<ast::Expr>, span: Span) -> Expr {
        let place = self.add_expr(place, None);
        let target = self.body.exprs[place].ty;
        let Some(target) = self.checker.reached_through_pointer(target, span) else {
            return Expr::INVALID;
        };
        let ty = self.checker.tables.types.intern(Type::RawPointer {
            target: Some(target),
        });
        let Some(storage) = self.existing_storage(place) else {
            // No loan follows a raw pointer past the temporary's statement.
            let message = "cannot take address of a temporary value";
            self.checker
                .error(diagnostics::INVALID_OPERATION, message, span);
            return Expr::INVALID;
        };
        self.check_writable(place, storage, PlaceUse::TakeAddress);
        Expr {
            ty,
            kind: ExprKind::Address { place, span },
        }
    }

    /// Stores the value that the checked place `place` starts from in a
    /// temporary when it is in no variable (a call's result, a literal) and
    /// is no constant's: only a place can be read in part, indexed or gone
    /// through.
    pub(crate) fn make_place(&mut self, place: Id<Expr>) {
        let (start, _) = self.place_root(place);
        if !self.is_kept_constant(start) {
            self.place_variable(start);
        }
    }

    /// Whether `start`, where a place starts (`place_root`), is a constant
    /// whose value is kept for the whole run, so it is a place as it is: one
    /// with parts, or a reference. No literal is either, so it was named.
    fn is_kept_constant(&self, start: Id<Expr>) -> bool {
        matches!(
            self.body.exprs[start].kind,
            ExprKind::Constant(constant::Value::Aggregate(_) | constant::Value::Reference(_))
        )
    }

    /// The variable at an already resolved place root, making a temporary if needed.
    fn place_variable(&mut self, start: Id<Expr>) -> Id<Variable> {
        if let Some(variable) = self.start_variable(start) {
            return variable;
        }
        // The value moves to a new id and its own becomes the temporary, so
        // each expression holding it now holds the temporary.
        let moved = self.body.exprs[start].clone();
        let (ty, span) = (moved.ty, self.body.exprs.span(start));
        let value = self.body.add(moved, span);
        let variable = self.add_hidden_variable(ty, true, span);
        self.body.exprs[start] = Expr {
            ty,
            kind: ExprKind::Temporary { variable, value },
        };
        variable
    }

    /// The variable that `start`, where a place starts (`place_root`), is
    /// in: its own or a temporary's; `None` for a value in neither.
    pub(crate) fn start_variable(&self, start: Id<Expr>) -> Option<Id<Variable>> {
        match self.body.exprs[start].kind {
            ExprKind::Variable(variable) | ExprKind::Temporary { variable, .. } => Some(variable),
            _ => None,
        }
    }

    /// The root and the storage reached from it. A temporary has no storage
    /// of its own for assignment or `@`, but can hold a pointer to storage.
    /// A shared reference or slice blocks writes up to the nearest raw pointer.
    pub(crate) fn place_root(&self, place: Id<Expr>) -> (Id<Expr>, Option<Storage>) {
        let pointer =
            |reference: Id<Expr>| &self.checker.tables.types[self.body.exprs[reference].ty];
        let shared = |reference| pointer(reference).borrows() == Some(false);
        let mut root = place;
        let mut deciding = None;
        // Behind a raw pointer, which can always be written, what holds the
        // pointer decides nothing.
        let mut behind_raw = false;
        loop {
            let holder = match self.body.exprs[root].kind {
                ExprKind::Index { array: slice, .. }
                    if matches!(pointer(slice), Type::Slice { .. }) =>
                {
                    slice
                }
                ExprKind::Dereference(reference) => reference,
                ExprKind::Field { value, .. }
                | ExprKind::Part { value, .. }
                | ExprKind::Index { array: value, .. } => {
                    root = value;
                    continue;
                }
                ExprKind::Variable(variable) if deciding.is_none() => {
                    return (root, Some(Storage::Binding(variable)));
                }
                _ => return (root, deciding.map(Storage::Through)),
            };
            if !behind_raw && deciding.is_none_or(|kept| !shared(kept) && shared(holder)) {
                deciding = Some(holder);
            }
            behind_raw |= matches!(pointer(holder), Type::RawPointer { .. });
            root = holder;
        }
    }

    pub(crate) fn existing_storage(&mut self, place: Id<Expr>) -> Option<Storage> {
        let (start, storage) = self.place_root(place);
        if let Some(Storage::Through(_)) = storage {
            self.place_variable(start);
        }
        storage
    }

    /// Why `expr`, when it reads a field that is no place, an array's or a
    /// slice's `len` (`check_field`), cannot be written.
    pub(crate) fn fixed_length(&self, expr: Id<Expr>) -> Option<&'static str> {
        match self.body.exprs[expr].kind {
            ExprKind::Length(value)
                if matches!(
                    self.checker.tables.types[self.body.exprs[value].ty],
                    Type::Slice { .. }
                ) =>
            {
                Some("a slice's `len` cannot be set")
            }
            ExprKind::Constant(_) | ExprKind::Length(_) => Some("an array's `len` cannot be set"),
            _ => None,
        }
    }

    /// Whether a value of this type allows writes through it.
    pub(crate) fn writes_through(&self, ty: TypeId) -> bool {
        let ty = &self.checker.tables.types[ty];
        ty.borrows() == Some(true) || matches!(ty, Type::RawPointer { .. })
    }

    pub(crate) fn can_write(&self, storage: Storage) -> bool {
        match storage {
            Storage::Binding(variable) => self.body.variables[variable].mutable,
            Storage::Through(pointer) => self.writes_through(self.body.exprs[pointer].ty),
        }
    }

    /// Checks write access and reports what prevents it.
    pub(crate) fn check_writable(
        &mut self,
        place: Id<Expr>,
        storage: Storage,
        action: PlaceUse,
    ) -> bool {
        let place_span = self.body.exprs.span(place);
        // An interface reference points at the concrete payload. The
        // owner's two words may not fit there.
        let types = &self.checker.tables.types;
        let replaces_interface = matches!(action, PlaceUse::Assign)
            && matches!(self.body.exprs[place].kind, ExprKind::Dereference(reference)
                if matches!(types[self.body.exprs[reference].ty], Type::InterfaceReference { .. }));
        if self.can_write(storage) {
            if replaces_interface {
                self.checker.error(
                    diagnostics::INVALID_ASSIGNMENT,
                    "cannot replace the whole value through an interface reference",
                    place_span,
                );
            }
            return !replaces_interface;
        }
        let file = &self.checker.module().ast.file;
        let place_text = file.slice(place_span);
        let owner = self.checker.current_declaration();
        let cannot_write = |written: String| {
            let verb = match action {
                PlaceUse::Assign => "assign to",
                PlaceUse::BorrowMutably => "mutably borrow",
                PlaceUse::TakeAddress => "take the address of",
            };
            let message = format!("cannot {verb} {written}");
            Diagnostic::new(diagnostics::INVALID_ASSIGNMENT, message).label(owner, place_span, "")
        };
        let diagnostic = match storage {
            Storage::Through(decider) => {
                let ty = self.body.exprs[decider].ty;
                let holder = file.slice(self.body.exprs.span(decider));
                let (kind, writable) = match types[ty] {
                    Type::Slice { .. } => ("slice", "`&mut []` slice"),
                    _ => ("reference", "`&mut` reference"),
                };
                // Only a slice lends itself again.
                let written = if decider == place {
                    format!("the elements of shared slice `{holder}`")
                } else {
                    format!("`{place_text}` through shared {kind} `{holder}`")
                };
                let help = if replaces_interface {
                    "assign directly to the variable, field or element that owns the interface"
                        .to_string()
                } else {
                    format!("make `{holder}` a {writable}")
                };
                // Only a variable is declared; another holder (a temporary, a
                // pointer's target) is named in the message, inside the place.
                let mut error = cannot_write(written);
                if let ExprKind::Variable(variable) = self.body.exprs[decider].kind {
                    error = error.label(
                        owner,
                        self.body.variables.span(variable),
                        format!("declared as a shared {kind} here"),
                    );
                }
                error.help(help, Vec::new())
            }
            Storage::Binding(variable) => {
                let declared = self.body.variables.span(variable);
                let holder = file.slice(declared);
                let written = match self.body.exprs[place].kind {
                    ExprKind::Variable(_) => format!("immutable `{holder}`"),
                    _ => format!("`{place_text}` of immutable `{holder}`"),
                };
                let error = cannot_write(written);
                match self.local_binding(holder) {
                    Some(binding) if binding.local == Local::Variable(variable) => {
                        error.immutable_binding(owner, declared, holder, binding.read_only_kind)
                    }
                    _ => error,
                }
            }
        };
        self.checker.report(diagnostic);
        false
    }

    /// Whether `expr` reads its value out of a place, which a use that only
    /// needs it for a while borrows instead of moving it out.
    pub(crate) fn reads_a_place(&self, expr: Id<Expr>) -> bool {
        matches!(
            self.body.exprs[expr].kind,
            ExprKind::Variable(_)
                | ExprKind::Field { .. }
                | ExprKind::Index { .. }
                | ExprKind::Dereference(_)
        )
    }

    /// Makes `expr`, when it is a `&mut` or `&mut []` read out of a place
    /// (`reads_a_place`), lend it again, so it is not moved: it stays usable
    /// after the call or loop that takes `expr`.
    pub(crate) fn reborrow_in_place(&mut self, expr: Id<Expr>) {
        let ty = self.body.exprs[expr].ty;
        if self.reads_a_place(expr) && self.checker.tables.types[ty].borrows() == Some(true) {
            let span = self.body.exprs.span(expr);
            let reference = self.body.exprs[expr].clone();
            self.body.exprs[expr] = self.reborrow(reference, span, ty);
        }
    }

    /// `reference`, a reference or slice checked at `span`, lent again as
    /// `to` (`Conversion::Reborrow`, or its own type), so a `&mut` or
    /// `&mut []` itself is not moved. A written `&place` or `&a[i..j]`,
    /// already checked, borrows its place itself as `to`; a slice lends its
    /// own elements.
    pub(crate) fn reborrow(&mut self, reference: Expr, span: Span, to: TypeId) -> Expr {
        let place = match (&reference.kind, &self.checker.tables.types[reference.ty]) {
            (ExprKind::Borrow(_) | ExprKind::Slice { .. }, _) => {
                return Expr {
                    ty: to,
                    ..reference
                };
            }
            (_, Type::Slice { .. }) => self.body.add(reference, span),
            (_, Type::Reference { .. } | Type::InterfaceReference { .. }) => {
                let held = self.body.add(reference, span);
                self.through_pointer(held, span)
            }
            _ => unreachable!("only a reference or slice is lent again"),
        };
        self.borrow_as(to, place)
    }
}
