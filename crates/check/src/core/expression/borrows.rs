//! Checking what lends a place: `&` and `&mut`, `@`, a reference lent
//! again, and whether a place can be lent or written.

use arena::Id;
use diagnostics::Diagnostic;
use mir::constant;
use model::semantic_types::{Type, TypeId, Types};
use model::thir::{Expr, ExprKind, Local, Variable};
use source::Span;
use tree::ast;

use crate::Receiver;
use crate::core::builder;

/// Assignment needs storage for the whole value. A mutable borrow only
/// needs permission to change the value it reaches.
enum PlaceUse {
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

impl Receiver {
    /// `type V &I` can pass itself to its own methods, but only lend `I`.
    pub(in crate::core) fn permits(self, types: &Types, target: TypeId, parameter: TypeId) -> bool {
        let through_pointer = target != self.ty;
        match types.identity(parameter).borrows() {
            Some(true) if through_pointer => {
                types[self.ty].writes_through() && (!self.indirect || self.writable)
            }
            Some(true) => self.writable,
            Some(false) => true,
            None => !(self.indirect || through_pointer) || types.is_copy(target),
        }
    }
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

    /// An explicit borrow or a parameter fixes the requested permission.
    /// Report a conflict but keep checking with the requested type.
    pub(crate) fn check_lending(&mut self, ty: TypeId, place: Id<Expr>) {
        if self.checker.tables.types[ty].borrows() != Some(true) {
            self.make_place(place);
            return;
        }
        let storage = self.lending_storage(place, ty);
        self.check_write_access(place, storage, PlaceUse::BorrowMutably);
    }

    /// A slice lends its elements even from an immutable variable, but
    /// reaching it through a shared reference still prevents writes.
    fn lending_storage(&mut self, place: Id<Expr>, ty: TypeId) -> Storage {
        let (start, storage) = self.place_root(place);
        // Each `&mut` of a constant gets a copy to change.
        let variable = self.place_variable(start);
        let storage = storage.unwrap_or(Storage::Binding(variable));
        let types = &self.checker.tables.types;
        if !types.lends_slice_elements(self.body.exprs[place].ty, ty) {
            return storage;
        }
        match storage {
            Storage::Through(_) if !self.can_write(storage) => storage,
            _ => Storage::Through(place),
        }
    }

    /// `@place`, written at `span`: the address of the place
    /// `place`, which must be a place that can be written and not in a
    /// temporary's own storage.
    pub(super) fn check_address(&mut self, place: Id<ast::Expr>, span: Span) -> Expr {
        let place = self.add_expr(place, None);
        let target = self.body.exprs[place].ty;
        if let Some(loan) = self.checker.pointer_loan(target) {
            self.checker.pointer_error(loan, span);
            return Expr::INVALID;
        }
        let Some(target) = self.checker.element_type(target) else {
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
        self.check_write_access(place, storage, PlaceUse::TakeAddress);
        Expr {
            ty,
            kind: ExprKind::Address { place, span },
        }
    }

    /// Indexing and dereferencing already prepared their inputs. Fields
    /// share their base's storage, so `&make().row[0]` still needs to keep
    /// the result of `make()` when checking the index.
    pub(crate) fn make_place(&mut self, place: Id<Expr>) {
        let base = self.field_base(place);
        if self.reads_a_place(base) {
            return;
        }
        // Named aggregates and references live for the whole run.
        if !matches!(
            self.body.exprs[base].kind,
            ExprKind::Constant(constant::Value::Aggregate(_) | constant::Value::Reference(_))
        ) {
            self.place_variable(base);
        }
    }

    pub(crate) fn field_base(&self, mut place: Id<Expr>) -> Id<Expr> {
        while let ExprKind::Field { value, .. } | ExprKind::Part { value, .. } =
            self.body.exprs[place].kind
        {
            place = value;
        }
        place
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

    /// A recovered type can supply member names. Only the checked place supplies permissions.
    pub(super) fn receiver(
        &self,
        value: Id<Expr>,
        ty: TypeId,
        field_owner: TypeId,
        method_owner: TypeId,
    ) -> Receiver {
        let actual = self.body.exprs[value].ty;
        let storage = if method_owner != actual
            && matches!(self.checker.tables.types[actual], Type::RawPointer { .. })
        {
            Some(Storage::Through(value))
        } else {
            self.place_root(value).1
        };
        Receiver {
            ty,
            field_owner,
            method_owner,
            writable: storage.is_none_or(|s| self.can_write(s)),
            indirect: matches!(storage, Some(Storage::Through(_))),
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
            root = self.field_base(root);
            let holder = match self.body.exprs[root].kind {
                ExprKind::Index { array: slice, .. }
                    if matches!(pointer(slice), Type::Slice { .. }) =>
                {
                    slice
                }
                ExprKind::Dereference(reference) => reference,
                ExprKind::Index { array, .. } => {
                    root = array;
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

    pub(crate) fn can_write(&self, storage: Storage) -> bool {
        match storage {
            Storage::Binding(variable) => self.body.variables[variable].mutable,
            Storage::Through(pointer) => {
                self.checker.tables.types[self.body.exprs[pointer].ty].writes_through()
            }
        }
    }

    /// A declaration without an initializer may be written once. MIR checks how often.
    pub(crate) fn writable_target(
        &mut self,
        place: Id<Expr>,
        storage: Storage,
    ) -> Option<Id<Expr>> {
        let initializing = matches!(self.body.exprs[place].kind,
            ExprKind::Variable(variable) if !self.body.variables[variable].initialized);
        (initializing || self.check_write_access(place, storage, PlaceUse::Assign)).then_some(place)
    }

    /// Checks write access and reports what prevents it.
    fn check_write_access(&mut self, place: Id<Expr>, storage: Storage, action: PlaceUse) -> bool {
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
                error.help(help)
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

    fn needs_reborrow(&self, expr: Id<Expr>) -> bool {
        self.reads_a_place(expr)
            && self.checker.tables.types[self.body.exprs[expr].ty].borrows() == Some(true)
    }

    /// A loop infers its loan from the elements it can reach. For example,
    /// `s: &mut &[]T` lets us replace the slice, but only read its elements.
    pub(crate) fn lend_elements(&mut self, source: Id<Expr>) -> Id<Expr> {
        if !self.needs_reborrow(source) {
            return source;
        }
        let span = self.body.exprs.span(source);
        let place = self.through_pointer(source, span);
        let target = self.body.exprs[place].ty;
        let storage = self.lending_storage(place, target);
        let source_type = self.body.exprs[source].ty;
        let ty = if self.can_write(storage) {
            source_type
        } else if let Type::Slice { element, .. } = self.checker.tables.types[source_type] {
            self.checker.tables.types.intern(Type::Slice {
                mutable: false,
                element,
            })
        } else {
            self.checker.reference_type(false, target)
        };
        let borrow = Expr {
            ty,
            kind: ExprKind::Borrow(place),
        };
        self.body.add(borrow, span)
    }

    /// Lend a mutable reference or slice again at its required type.
    pub(crate) fn reborrow_in_place(&mut self, expr: Id<Expr>) {
        if self.needs_reborrow(expr) {
            let span = self.body.exprs.span(expr);
            let reference = self.body.exprs[expr].clone();
            let ty = reference.ty;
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
