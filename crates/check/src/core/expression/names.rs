//! Resolving names, paths and the members a value can supply.

use super::places::Pointee;
use arena::Id;
use model::semantic_types::{CheckedConstant, Fields, Type, TypeId};
use model::thir;
use source::Span;
use tree::ast;
use tree::ast::Ident;

use crate::Receiver;
use crate::core::builder;
use crate::core::concepts::arrays;
use crate::core::concepts::tuples;

impl builder::ThirBuilder<'_, '_, '_> {
    /// `point.x` and `pair.0` select a field through a reference or typed
    /// pointer. Arrays, slices and strings handle `len` directly.
    pub(super) fn check_field(&mut self, written: Id<ast::Expr>, field: Ident) -> thir::Expr {
        let value = self.add_expr(written, None);
        let ty = self.body.exprs[value].ty;
        // For `type Link *Link`, the pointer and its target have the same type.
        let pointer = self.checker.tables.types[ty].pointee();
        let declared = pointer.unwrap_or(ty);
        let checked = self.resolve_named_target(value, pointer);
        let viewed = checked.unwrap_or(declared);
        let fields = resolve::fields(self.checker.modules, &self.checker.tables.types[viewed]);
        let valid = !matches!(fields, Fields::Length) || arrays::check_length(self, viewed, field);
        // Even a misspelt field needs the available members for completion.
        let direct = self.direct_field(value, viewed, &fields);
        let access = (declared, direct.is_some());
        let known = direct.filter(|_| valid).cloned();
        let target = pointer
            .filter(|_| valid && known.is_none())
            .map(|target| match checked {
                Some(resolved) => self.pointee(ty, resolved),
                None => self.check_pointee(value, target),
            });
        self.record_receiver(field.span, value, target, Some(access));
        if !valid {
            return thir::Expr::INVALID;
        }
        if let Some(constant) = known {
            return super::constant_expr(Some(constant));
        }
        if self.checker.tables.types[viewed].is_decided_per_copy() {
            return thir::Expr::UNDECIDED;
        }
        if viewed == TypeId::INVALID {
            return self.body.failed_expr(TypeId::INVALID, &[value.into()]);
        }
        let place = self.place_at(value, target, self.body.exprs.span(value));
        let owner = self.body.exprs[place].ty;
        let selected = match fields {
            // Even an invalid pointer read leaves `.len` with a known type.
            Fields::Length => return arrays::read_length(self, place),
            _ if owner == TypeId::INVALID => return thir::Expr::INVALID,
            Fields::Numbered(_) => tuples::resolve_tuple_part(self.checker, owner, field)
                .inspect(|&(index, _)| self.checker.part_at(owner, index, field.span)),
            Fields::Named(_) => self.checker.resolve_field(owner, field, None, &|_| false),
            Fields::None => {
                let message = format!("`{}` has no fields", self.checker.type_text(owner));
                self.checker
                    .error(diagnostics::INVALID_OPERATION, message, field.span);
                return thir::Expr::INVALID;
            }
        };
        let Some((index, ty)) = selected else {
            return thir::Expr::INVALID;
        };
        thir::Expr {
            ty,
            kind: thir::ExprKind::Field {
                value: place,
                index: index as u64,
            },
        }
    }

    /// A pointer can name `Box<Row>` before we know it has Row's fields.
    /// Other targets can wait until a read is actually needed.
    fn resolve_named_target(
        &mut self,
        value: Id<thir::Expr>,
        pointer: Option<TypeId>,
    ) -> Option<TypeId> {
        let target = pointer?;
        if !matches!(self.checker.tables.types[target], Type::Named { .. }) {
            return None;
        }
        Some(
            self.checker
                .value_type_at(target, self.body.exprs.span(value)),
        )
    }

    /// A field known without reading the place is available even across a raw pointer.
    #[inline(always)]
    fn direct_field(
        &self,
        value: Id<thir::Expr>,
        viewed: TypeId,
        fields: &Fields,
    ) -> Option<&CheckedConstant> {
        match fields {
            Fields::Length => self.foldable_array_length(value, viewed),
            Fields::Numbered(_) | Fields::Named(_) | Fields::None => None,
        }
    }

    /// `type P *S` retains P's own methods even when reading S would be illegal.
    /// A field expression already knows its owner and whether it needs a read.
    pub(crate) fn member_receiver(
        &mut self,
        value: Id<thir::Expr>,
        ty: TypeId,
        checked: Option<Pointee>,
        selected: Option<(TypeId, bool)>,
    ) -> Receiver {
        let (field, target) = if let Some((field, _)) = selected {
            (field, checked.unwrap_or_else(|| self.pointee(ty, field)))
        } else if let Some(target) = checked {
            (self.checker.tables.types.field_owner(ty), target)
        } else {
            let pointer = self.checker.tables.types[ty].pointee();
            let field = pointer.unwrap_or(ty);
            let viewed = self.resolve_named_target(value, pointer).unwrap_or(field);
            (field, self.pointee(ty, viewed))
        };
        if !target.denied() {
            let method = self.checker.tables.types.method_target(ty).unwrap_or(ty);
            return self.receiver(value, ty, field, method);
        }
        let direct = if let Some((_, direct)) = selected {
            direct
        } else {
            let fields =
                resolve::fields(self.checker.modules, &self.checker.tables.types[target.ty]);
            self.direct_field(value, target.ty, &fields).is_some()
        };
        self.receiver(value, ty, if direct { field } else { ty }, ty)
    }

    /// In `x |> (p).name` the call is missing. Keep the local use without
    /// resolving a global, evaluating a call or diagnosing the member.
    pub(in crate::core) fn recover_selector(&mut self, target: Id<ast::Expr>) {
        let tree = &self.checker.module().ast;
        let ast::Expr::Selector { value, field } = tree.exprs[target] else {
            return;
        };
        let local = tree.unparenthesized(value);
        let ast::Expr::Name { .. } = tree.exprs[local] else {
            return;
        };
        let span = tree.exprs.span(local);
        if let Some(symbol) = self.local_at(tree.file.slice(span), span) {
            let receiver = self.check_symbol_value(Some(symbol), span);
            let checked = self.body.add(receiver, tree.exprs.span(value));
            self.record_receiver(field.span, checked, None, None);
        }
    }

    /// The name or path written at `span`, which stands for `symbol`, as a
    /// value. `None` when finding the symbol reported an error.
    pub(crate) fn check_symbol_value(
        &mut self,
        symbol: Option<thir::Symbol>,
        span: Span,
    ) -> thir::Expr {
        let what = match symbol {
            None => return thir::Expr::INVALID, // finding it reported the error
            Some(thir::Symbol::Local(thir::Local::Variable(variable))) => {
                return thir::Expr {
                    ty: self.body.variables[variable].ty,
                    kind: thir::ExprKind::Variable(variable),
                };
            }
            Some(thir::Symbol::Local(thir::Local::Constant(constant))) => {
                return super::constant_expr(self.body.constants[constant].value.clone());
            }
            Some(thir::Symbol::Constant(constant)) => {
                let constant = self.checker.constant(constant, span);
                return super::constant_expr(constant.map(CheckedConstant::Known));
            }
            Some(thir::Symbol::Function(_)) => {
                self.checker.not_supported(span, "functions as values");
                return thir::Expr::INVALID;
            }
            Some(
                thir::Symbol::Type(_)
                | thir::Symbol::Builtin(_)
                | thir::Symbol::TypeArgument { .. },
            ) => "a type",
            Some(thir::Symbol::Module(_)) => "a module",
            Some(thir::Symbol::Case { .. }) => {
                unreachable!("a case is named by a path, which checks it")
            }
        };
        let text = self.checker.module().ast.file.slice(span);
        let message = format!("`{text}` is {what}, not a value");
        self.checker
            .error(diagnostics::INVALID_OPERATION, message, span);
        thir::Expr::INVALID
    }
}
