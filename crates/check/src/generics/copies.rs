//! Copies of a declaration with type or `const` parameters, a function's
//! (`fn Max<T>`) or a type's (`struct Box<T>`): each list of arguments
//! makes its own copy, checked once, with what its parameters are given.
//! What a copy is, each kind of declaration checks itself: a function its
//! signature, then its body (`next_copy`); a type its declaration.

use std::collections::hash_map::Entry;
use std::ops::Range;

use arena::Id;
use arena::List;
use diagnostics::Diagnostic;
use ids::ConstArguments;
use ids::DeclarationCopy;
use ids::DefId;
use ids::ModuleId;
use model::entries;
use model::semantic_types;
use rustc_hash::FxHashMap;
use rustc_hash::FxHashSet;
use source::Span;
use tree::ast;

use super::uses::GenericUse;
use crate::Checker;
use crate::Checking;
use crate::constants::DeferredCall;
use crate::constants::FunctionUse;
use crate::reporting;
use crate::stack::Frame;

/// A copy of a declaration with type or `const` parameters (`Tables::copies`).
/// How it was reached, its nesting, holds only for a copy made in this
/// compile: a copy reused from a compile before is not made again.
pub(crate) struct Copied {
    /// The copies it is made inside, each in the one before, counting
    /// itself: 1 for one a declaration given nothing makes.
    depth: u32,
    /// The enclosing copy in the expansion that needs this one.
    parent: Option<DeclarationCopy>,
    /// The copy at depth 1 it grew from: itself, or the root of the one
    /// it is made inside.
    root: DeclarationCopy,
    /// The module that keeps the copy's results and diagnostics.
    pub(crate) kept_in: ModuleId,
    /// Each `where` constraint false for what it is given, in its
    /// declaration's text: an error of each use (`use_copy`).
    pub(crate) false_constraints: Vec<Span>,
}

/// A later module can still need a body blocked in an earlier one.
#[derive(Default)]
pub(crate) struct GenericExpansions {
    pending: Vec<DeclarationCopy>,
    /// Pending bodies without callers and the copies that could revive them.
    unused: FxHashSet<DeclarationCopy>,
    recheck_callers: bool,
    /// New requests can come and go above these blocked bodies.
    blocked: Range<usize>,
    /// Maps each stopped expansion root to the start of the branch that
    /// hit the limit (e.g. `Down(64)` to `Grow(64)`). If another caller
    /// needs that branch, it can stay stopped while the other branches resume.
    stopped_roots: FxHashMap<DeclarationCopy, DeclarationCopy>,
    /// A resumed copy can still carry errors from the interrupted check.
    resumed: FxHashSet<DeclarationCopy>,
}

impl GenericExpansions {
    /// A new or restored use can reach a previously withdrawn request.
    pub(crate) fn request(&mut self, used: &GenericUse) {
        if self.unused.contains(&used.copy) {
            self.recheck_callers = true;
        }
    }
}

/// A declaration that keeps making new copies of itself, even indirectly,
/// is cut off after this many copies on one branch.
const RECURSIVE_COPY_LIMIT: u32 = 64;
/// Bound nesting even when no one declaration repeats enough to hit the
/// recursive limit. Hitting this bound does not imply recursion.
const COPY_NESTING_LIMIT: u32 = 256;

/// What the caller needs before a function copy can be made.
#[derive(Clone, Copy)]
pub(crate) enum SignatureCheck {
    Project(semantic_types::TypeId),
    Constant(usize),
    /// The call must get the same label when its body later needs this copy.
    Deferred(ConstArguments),
}

impl Checker<'_, '_> {
    /// The signature a call or interface method uses for `copy`, whose
    /// declaration's own is `own` (`declared_type`). Open arguments and
    /// incomplete signatures can only project the known types.
    /// Only concrete uses check constraints and schedule the body.
    pub(crate) fn function_type_given(
        &mut self,
        copy: DeclarationCopy,
        own: semantic_types::TypeId,
        used_at: Span,
        mut usage: FunctionUse<'_>,
        written: ConstArguments,
    ) -> semantic_types::TypeId {
        if copy.arguments == ConstArguments::NONE || own == semantic_types::TypeId::INVALID {
            return own;
        }
        if self.tables.types.arguments_open(copy.arguments)
            || self.tables.types.signature_failed(own)
        {
            if !self.tables.types.is_open(own) {
                return own;
            }
            return self.in_call_signature(copy, used_at, SignatureCheck::Project(own));
        }
        if let Some(ty) = self.request_function(copy, used_at, &mut usage, written) {
            return ty;
        }
        // A method can convert `self` to its own interface from inside its body.
        // Its signature is already known even though the body is still active.
        if let Some(ty) = self.tables.checked_copy_type(copy)
            && !self.tables.types.signature_failed(ty)
        {
            self.read_copy_type(copy, ty);
            return ty;
        }
        if let Some(&ty) = self.tables.deferred_signatures.get(&copy) {
            // What its types reach, which working it out read, for this
            // caller too.
            self.read_types(Some(ty));
            return ty;
        }
        // A failed copy cannot tell us whether its signature alone matches.
        if let Some(start) = self
            .tables
            .stack
            .iter()
            .position(|frame| frame.source == copy)
        {
            self.report_cycle(start, used_at);
            return semantic_types::TypeId::INVALID;
        }
        let ty = source::grow_stack(|| {
            self.in_call_signature(copy, used_at, SignatureCheck::Deferred(written))
        });
        // Only a signature worked out whole is kept: one with an invalid
        // part reads no copy that failed, so the next caller checks again
        // and reads it.
        if !self.tables.types.signature_failed(ty) {
            self.tables.deferred_signatures.insert(copy, ty);
        }
        ty
    }

    /// A closed function use. Only a concrete request supplies a checked copy now.
    pub(crate) fn request_function(
        &mut self,
        copy: DeclarationCopy,
        used_at: Span,
        usage: &mut FunctionUse<'_>,
        written: ConstArguments,
    ) -> Option<semantic_types::TypeId> {
        match usage {
            FunctionUse::Concrete => return Some(self.copy_type(copy, used_at, written)),
            FunctionUse::SignatureOnly => {}
            FunctionUse::Pending { calls, start } => calls.push(DeferredCall {
                copy,
                span: used_at,
                written,
                requires_previous: calls.len() > *start,
            }),
        }
        None
    }

    /// Only dependent slots need another check. The call can still be open
    /// when a slot or one of its parts already needs a checked, current layout.
    /// Keep the own signature's origins until a closed call checks them.
    fn project_signature(
        &mut self,
        copy: DeclarationCopy,
        own: semantic_types::TypeId,
    ) -> semantic_types::TypeId {
        let mut signature = self.tables.types[own].clone();
        let semantic_types::Type::Function {
            parameters, result, ..
        } = &mut signature
        else {
            unreachable!("a function's type is a function type")
        };
        let tree = &self.module().ast;
        let written = self.function_declaration(copy.definition).signature;
        let slots = (tree.children.lists.items(written.parameters))
            .map(|parameter| tree.children.params[parameter])
            .filter(|&parameter| !tree.is_type_parameter(parameter))
            .map(|parameter| parameter.ty)
            .chain(written.result);
        for (ty, slot) in parameters.iter_mut().chain([result]).zip(slots) {
            if !self.tables.types.is_open(*ty) {
                continue;
            }
            *ty = if let Some(given) = self.tables.types.bound_type(copy, *ty) {
                self.value_type_at(given, tree.types.span(slot))
            } else {
                self.resolve_value_type(slot)
            };
        }
        self.tables.types.intern(signature)
    }

    /// Preparing a body reads its signature. The source use that requested
    /// a copy already checked its constraints and owns its call site.
    pub(crate) fn body_signature(
        &mut self,
        copy: DeclarationCopy,
        used_at: Span,
    ) -> semantic_types::TypeId {
        let own = self.declared_type(copy.definition, used_at);
        if copy.arguments == ConstArguments::NONE {
            return own;
        }
        let signature = self.copy_result(copy, used_at);
        self.read_copy_type(copy, signature);
        signature
    }

    /// A source use of a closed copy with a valid declaration. Only a
    /// complete signature queues a body. A copy limit reports at `used_at`.
    pub(crate) fn copy_type(
        &mut self,
        copy: DeclarationCopy,
        used_at: Span,
        written: ConstArguments,
    ) -> semantic_types::TypeId {
        if self.tables.copies.contains_key(&copy) {
            let ty = self.copy_result(copy, used_at);
            if self.tables.blocked_by_limit(copy)
                && let Some(by) = self.tables.building()
                && !self.tables.blocked_by_limit(by.copy())
            {
                self.tables.resume_shared_copies(vec![(by.copy(), copy)]);
            }
            self.use_copy(copy, ty, used_at, written);
            return ty;
        }
        let has_body = matches!(
            model::program::entry(self.modules, copy.definition).kind,
            entries::EntryKind::Function(_)
        );
        // A signature read belongs to the caller's expansion, even if
        // another call already made a copy of that signature.
        let (depth, parent, root) = self
            .tables
            .expansion(copy, self.tables.building().map(Checking::copy));
        if depth > RECURSIVE_COPY_LIMIT {
            let recursive = self.recursive_origin(copy.definition, parent, root, depth);
            if recursive.is_some() || depth > COPY_NESTING_LIMIT {
                // Report once at the use that exceeded a limit, then stop this root.
                if !self.tables.stop_expansion(root, recursive.unwrap_or(root)) {
                    return semantic_types::TypeId::INVALID;
                }
                let name = model::program::declared_path(self.modules, copy.definition);
                let message = if recursive.is_some() {
                    format!(
                        "generic expansion exceeds the compiler limit of {RECURSIVE_COPY_LIMIT} copies of `{name}` on one branch"
                    )
                } else {
                    format!(
                        "generic copy nesting exceeds the compiler limit of {COPY_NESTING_LIMIT} while making a copy of `{name}`"
                    )
                };
                return self.error(diagnostics::NOT_SUPPORTED, message, used_at);
            }
        }
        let kept_in = self.tables.compiling;
        self.tables.copies.insert(
            copy,
            Copied {
                depth,
                parent,
                root,
                kept_in,
                false_constraints: Vec::new(),
            },
        );
        let ty = self.check_copy(copy, used_at, kept_in);
        self.use_copy(copy, ty, used_at, written);
        if has_body && !self.tables.types.signature_failed(ty) {
            self.tables.deferred_signatures.remove(&copy);
            self.tables.expansions.pending.push(copy);
        }
        ty
    }

    /// A copy keeps its place in the expansion when a rejected constant
    /// invalidates its constraints. Only the first reader rechecks it.
    pub(crate) fn copy_result(
        &mut self,
        copy: DeclarationCopy,
        used_at: Span,
    ) -> semantic_types::TypeId {
        if let Some(ty) = self.tables.checked_copy_type(copy) {
            return ty;
        }
        if let Some(start) = self
            .tables
            .stack
            .iter()
            .position(|frame| frame.source == copy)
        {
            self.tables.read_result(Checking::Declaration(copy));
            self.report_cycle(start, used_at);
            return semantic_types::TypeId::INVALID;
        }
        self.check_copy(copy, used_at, self.tables.copies[&copy].kept_in)
    }

    fn check_copy(
        &mut self,
        copy: DeclarationCopy,
        used_at: Span,
        kept_in: ModuleId,
    ) -> semantic_types::TypeId {
        // Its own check is a result of its own, which a later compile may
        // reuse whole (docs/reuse-per-declaration.md, 3.3).
        // What it is given is part of it: each argument's type, a value's
        // too, and what that type reaches.
        let given: Vec<semantic_types::TypeId> = (self
            .tables
            .types
            .arguments(copy.arguments)
            .iter())
        .map(|argument| match argument {
            semantic_types::ConstArgument::Type(ty)
            | semantic_types::ConstArgument::Value(semantic_types::CheckedConstant::PerCopy(ty))
            | semantic_types::ConstArgument::Value(semantic_types::CheckedConstant::Known(
                semantic_types::Constant { ty, .. },
            )) => *ty,
        })
        .collect();
        // A type's copies are checked inside each other's fields.
        let ty = source::grow_stack(|| {
            self.in_result(Checking::Declaration(copy), used_at, |checker| {
                for ty in given {
                    checker.read_types(Some(ty));
                }
                match model::program::entry(checker.modules, copy.definition).kind {
                    entries::EntryKind::Function(_) => checker.check_function_copy(copy),
                    _ => checker.check_type_declaration(copy.definition),
                }
            })
        });
        // Keep a failed copy too so its first live use can show the error.
        (self.tables.module_checks[kept_in.index()].copies).insert(copy, ty);
        ty
    }

    /// A caller may have matched the signature already. The copy still owns its `where`.
    fn check_function_copy(&mut self, copy: DeclarationCopy) -> semantic_types::TypeId {
        let Some(&ty) = self.tables.deferred_signatures.get(&copy) else {
            return self.check_function(copy.definition).call_type();
        };
        // Rebinding an import can change the declaration even if the old types still exist.
        let original = DeclarationCopy {
            arguments: ConstArguments::NONE,
            ..copy
        };
        self.read_copy_type(original, ty);
        let signature = self.function_declaration(copy.definition).signature;
        if signature.constraints.is_empty() {
            return ty;
        }
        let semantic_types::Type::Function { parameters, .. } = &self.tables.types[ty] else {
            unreachable!("only complete function signatures are deferred")
        };
        if self.constraints_hold(signature, &parameters.clone()) {
            ty
        } else {
            semantic_types::TypeId::INVALID
        }
    }

    /// The first of `RECURSIVE_COPY_LIMIT` copies of `definition` on this
    /// branch. Cached uses do not add links, only new copies do.
    fn recursive_origin(
        &self,
        definition: DefId,
        mut parent: Option<DeclarationCopy>,
        root: DeclarationCopy,
        depth: u32,
    ) -> Option<DeclarationCopy> {
        let mut repeated = 0;
        for ancestor_depth in (1..depth).rev() {
            let Some(ancestor) = parent else { break };
            // A failed signature may have removed an ancestor. Don't follow
            // a copy remade at a different place in the expansion.
            let Some(copied) = self.tables.copies.get(&ancestor) else {
                break;
            };
            if copied.depth != ancestor_depth || copied.root != root {
                break;
            }
            if ancestor.definition == definition {
                repeated += 1;
                if repeated == RECURSIVE_COPY_LIMIT {
                    return Some(ancestor);
                }
            }
            parent = copied.parent;
        }
        None
    }

    /// `named`, the type declaration with the open arguments `given`
    /// (`Types::is_open`), held by value at `span`. No copy is made: its
    /// size and checks need what each copy gives. Its own check is, and
    /// what its parts hold (`part_types_given`), so a
    /// type that holds itself through them, as `Two` holds `Box<Two<[2]T>>`,
    /// is found once, in its own check, whatever `T` is. Invalid when either
    /// has an error, reported.
    pub(crate) fn open_type(
        &mut self,
        named: semantic_types::TypeId,
        given: DeclarationCopy,
        span: Span,
    ) -> semantic_types::TypeId {
        let own = self.declared_type(given.definition, span);
        if own == semantic_types::TypeId::INVALID {
            return own;
        }
        let parts = self.part_types_given(given, span);
        if parts.contains(&Some(semantic_types::TypeId::INVALID)) {
            self.tables.read_result(Checking::Declaration(given));
            return semantic_types::TypeId::INVALID;
        }
        named
    }

    /// Check the parts of an open type once with its arguments. Each reader
    /// depends on that result, including a reader that finds it already checked.
    pub(crate) fn part_types_given(
        &mut self,
        given: DeclarationCopy,
        span: Span,
    ) -> &[Option<semantic_types::TypeId>] {
        if !self.tables.open_part_types.contains_key(&given) {
            self.check_open_parts(given, span);
        }
        // Skip empty projections. Every reader still inherits their dependencies.
        let result = Checking::Declaration(given);
        let checks = &self.tables.module_checks[self.tables.result_module(result).index()];
        if checks.generic_uses.contains_key(&result)
            || checks.diagnostics.for_check(result).next().is_some()
        {
            self.record_use(given, span, given.arguments);
        }
        self.tables.read_open_parts(given)
    }

    /// Give diagnostics their own identity until gathering. Only callers
    /// keep the dependencies between compiles, including on cache hits.
    fn check_open_parts(&mut self, given: DeclarationCopy, span: Span) {
        let parts = self.in_result(Checking::Declaration(given), span, |checker| {
            let tree = &checker.module().ast;
            match *checker.declaration(given.definition) {
                ast::Decl::Type(written) => (tree.part_types(written.ty).into_iter())
                    .map(|part| part.map(|part| checker.resolve_value_type(part)))
                    .collect(),
                ast::Decl::Distinct(written) => {
                    let named = checker.declared_name(given.definition);
                    let target = checker.resolve_distinct_target(named, written.ty);
                    Box::<[_]>::from([Some(target)])
                }
                _ => unreachable!("only a type declaration is given type arguments"),
            }
        });
        self.tables.finish_open_parts(given, parts);
    }

    /// What the declaration `definition` is checked with outside any copy
    /// (`Entry::copy_parameters`): each parameter that stands for a
    /// type, `<T>`, is itself (`Type::Parameter`), so
    /// what depends on it each copy decides. A `const` value's place holds
    /// no value yet. Its type belongs to the checked signature.
    pub(crate) fn own_arguments(&mut self, definition: DefId) -> ConstArguments {
        let parameters = &model::program::entry(self.modules, definition).copy_parameters;
        if parameters.is_empty() {
            return ConstArguments::NONE;
        }
        let given: Vec<semantic_types::ConstArgument> = (parameters.iter().zip(0..))
            .map(|(parameter, place)| {
                let ty = match parameter {
                    Some(_) => (self.tables.types)
                        .intern(semantic_types::Type::Parameter { definition, place }),
                    None => semantic_types::TypeId::INVALID,
                };
                semantic_types::ConstArgument::Type(ty)
            })
            .collect();
        self.tables.types.const_arguments(&given)
    }

    /// The types `written` at `span` after `name`, the type declaration
    /// `definition`: `Box<i32>`, or none, as a bare `Box` is written. `None`
    /// after reporting that their count is not its type parameters' count
    /// (`Entry::copy_parameters`).
    pub(crate) fn written_type_arguments(
        &mut self,
        definition: DefId,
        name: &str,
        written: List<ast::Type>,
        span: Span,
    ) -> Option<Vec<Id<ast::Type>>> {
        let count = model::program::entry(self.modules, definition)
            .copy_parameters
            .len();
        let written: Vec<Id<ast::Type>> = self.module().ast.children.lists.items(written).collect();
        if written.len() == count {
            return Some(written);
        }
        self.report_type_argument_count(name, count, written.len(), span);
        None
    }

    /// Reports the type `name`, which takes `count` type arguments, given
    /// `given` at `span`.
    pub(crate) fn report_type_argument_count(
        &mut self,
        name: &str,
        count: usize,
        given: usize,
        span: Span,
    ) {
        let message = if count == 0 {
            format!("`{name}` takes no type arguments")
        } else {
            reporting::argument_count_message(name, "type argument", count, false, given)
        };
        self.error(diagnostics::WRONG_ARGUMENT_COUNT, message, span);
    }

    /// Read the callee's text with the call's arguments, but keep reads and
    /// diagnostics in the caller's result. The signature already owns its facts.
    pub(super) fn in_call_signature(
        &mut self,
        copy: DeclarationCopy,
        used_at: Span,
        check: SignatureCheck,
    ) -> semantic_types::TypeId {
        let frame = Frame {
            result: self.frame().result,
            used_at,
            source: copy,
            call: Some(check),
        };
        self.in_frame(frame, |checker| match check {
            SignatureCheck::Project(own) => checker.project_signature(copy, own),
            SignatureCheck::Deferred(_) => checker.check_function(copy.definition).call_type(),
            SignatureCheck::Constant(place) => {
                let tree = &checker.module().ast;
                let signature = checker.function_declaration(copy.definition).signature;
                let parameter = tree.children.lists.get(signature.parameters, place);
                checker.resolve_value_type(tree.children.params[parameter].ty)
            }
        })
    }

    /// A shared error gets one live use label. A false `where` constraint
    /// belongs to each call and is reported at that call.
    fn use_copy(
        &mut self,
        copy: DeclarationCopy,
        ty: semantic_types::TypeId,
        used_at: Span,
        written: ConstArguments,
    ) {
        self.read_copy_type(copy, ty);
        self.record_use(copy, used_at, written);
        let false_constraints = self.tables.copies[&copy].false_constraints.clone();
        if false_constraints.is_empty() || self.tables.building().is_none() {
            return;
        }
        let user = self.current_declaration();
        let file = &self.modules[copy.definition.module.index()].ast.file;
        let named = DeclarationCopy {
            arguments: written,
            ..copy
        };
        let name = model::program::copy_name(self.modules, &self.tables.types, named);
        for span in false_constraints {
            let message = format!("`{}` is false for `{name}`", file.slice(span));
            let diagnostic = Diagnostic::new(diagnostics::INVALID_OPERATION, message)
                .label(user, used_at, "")
                .label(copy.definition, span, "");
            self.report(diagnostic);
        }
    }
}

impl crate::Tables {
    fn expansion(
        &self,
        copy: DeclarationCopy,
        by: Option<DeclarationCopy>,
    ) -> (u32, Option<DeclarationCopy>, DeclarationCopy) {
        if let Some(parent) = by
            && let Some(inside) = self.copies.get(&parent)
        {
            (inside.depth + 1, Some(parent), inside.root)
        } else {
            (1, None, copy)
        }
    }

    fn stop_expansion(&mut self, root: DeclarationCopy, branch: DeclarationCopy) -> bool {
        let Entry::Vacant(entry) = self.expansions.stopped_roots.entry(root) else {
            return false;
        };
        entry.insert(branch);
        self.resume_shared_copies(self.outside_requests(root).collect());
        true
    }

    /// An earlier caller outside the cutoff still needs the body.
    fn outside_requests(
        &self,
        root: DeclarationCopy,
    ) -> impl Iterator<Item = (DeclarationCopy, DeclarationCopy)> {
        self.module_checks
            .iter()
            .flat_map(|module| &module.generic_uses)
            .flat_map(|(by, uses)| uses.iter().map(|used| (by.copy(), used.copy)))
            .filter(move |(_, copy)| self.copies.get(copy).is_some_and(|made| made.root == root))
            .filter(|(by, _)| !self.blocked_by_limit(*by))
    }

    /// A shared copy can already have a checked body whose own calls
    /// were skipped. Follow its uses even when it produced no MIR.
    fn resume_shared_copies(&mut self, mut pending: Vec<(DeclarationCopy, DeclarationCopy)>) {
        let mut transfers = Vec::new();
        loop {
            let Some((by, copy)) = pending.pop() else {
                // Move the cutoff only after its descendants have moved.
                // The former caller may still need one of those children.
                let Some((root, branch)) = transfers.pop() else {
                    break;
                };
                self.expansions.stopped_roots.remove(&root);
                self.expansions.stopped_roots.insert(branch, branch);
                self.expansions.resumed.insert(root);
                pending.extend(self.outside_requests(branch));
                continue;
            };
            if !self.blocked_by_limit(copy) || self.expansions.stopped_roots.contains_key(&copy) {
                continue;
            }
            // A separate request for the failing branch gives it its own
            // cutoff. Its former caller can then finish the other branches.
            let root = self.copies[&copy].root;
            let expansion = if self.expansions.stopped_roots[&root] == copy {
                transfers.push((root, copy));
                self.expansion(copy, None)
            } else {
                self.expansion(copy, Some(by))
            };
            let copied = self.copies.get_mut(&copy).expect("a stopped copy was made");
            (copied.depth, copied.parent, copied.root) = expansion;
            self.expansions.resumed.insert(copy);
            self.expansions.blocked = 0..0;
            let checks = &self.module_checks[copied.kept_in.index()];
            for result in [Checking::Declaration(copy), Checking::Body(copy)] {
                if let Some(uses) = checks.generic_uses.get(&result) {
                    pending.extend(uses.iter().map(|used| (copy, used.copy)));
                }
            }
        }
    }

    pub(crate) fn withdraw_calls(&mut self, by: Checking) {
        let module = self.result_module(by).index();
        if self.module_checks[module]
            .generic_uses
            .remove(&by)
            .is_some()
        {
            self.expansions.recheck_callers = !self.expansions.pending.is_empty();
        }
    }

    /// Failed copies keep their diagnostics for this compile only. A function
    /// can also keep its usable parameter and result types.
    pub(crate) fn copy_failed(&self, ty: semantic_types::TypeId) -> bool {
        ty == semantic_types::TypeId::INVALID
            || matches!(self.types[ty], semantic_types::Type::Function { .. })
                && self.types.signature_failed(ty)
    }

    /// Take the newest ready body. Leave blocked siblings in their original
    /// order and skip them on the next search.
    pub fn next_copy(&mut self) -> Option<DeclarationCopy> {
        if self.expansions.recheck_callers {
            let unused = &mut self.expansions.unused;
            unused.clear();
            unused.extend(&self.expansions.pending);
            let nested = super::uses::visit_live(self.module_checks.iter(), |_, uses| {
                for used in uses {
                    unused.remove(&used.copy);
                }
            });
            if !unused.is_empty() {
                // A later caller can reach a pending body through a cached signature.
                unused.extend(nested.into_keys().map(Checking::copy));
            }
            self.expansions.recheck_callers = false;
            self.expansions.blocked = 0..0;
        }
        let ready = |&copy| !self.expansions.unused.contains(&copy) && !self.blocked_by_limit(copy);
        let pending = &self.expansions.pending;
        if ready(pending.last()?) {
            return self.expansions.pending.pop();
        }
        let blocked = &self.expansions.blocked;
        let end = if pending.len() == blocked.end {
            blocked.start
        } else {
            pending.len() - 1
        };
        let index = pending[..end].iter().rposition(ready);
        let next = index.map(|i| self.expansions.pending.remove(i));
        self.expansions.blocked = index.unwrap_or(0)..self.expansions.pending.len();
        next
    }

    /// Puts `copy`, kept by `module` from a compile before, in this
    /// compile's copy table. It is not made again, so it starts a chain of
    /// its own; its body is reused with its results.
    pub(crate) fn reuse_copy(&mut self, copy: DeclarationCopy, module: ModuleId) {
        let copied = Copied {
            depth: 1,
            parent: None,
            root: copy,
            kept_in: module,
            false_constraints: Vec::new(),
        };
        self.copies.insert(copy, copied);
    }

    /// An independent caller can still need a body under a different root.
    pub fn blocked_by_limit(&self, copy: DeclarationCopy) -> bool {
        !self.expansions.stopped_roots.is_empty()
            && self
                .copies
                .get(&copy)
                .is_some_and(|copied| self.expansions.stopped_roots.contains_key(&copied.root))
    }

    /// A resumed copy changed roots, but its earlier check still belongs
    /// to an interrupted expansion.
    pub(crate) fn affected_by_limit(&self, copy: DeclarationCopy) -> bool {
        self.blocked_by_limit(copy) || self.expansions.resumed.contains(&copy)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::with_functions;
    use model::thir;

    #[test]
    fn a_later_use_of_a_checked_copy_revives_its_pending_calls() {
        let ((), diagnostics) = with_functions(
            "fn Leaf<T>(x: T) {}
             fn Wrap<T>(x: T) { Leaf(x); }
             fn First() { Wrap(1); }
             fn Other() { Leaf(true); }
             fn Last() { Wrap(1); }",
            |checker, functions| {
                let [leaf, wrap, first, other, last] = functions else {
                    panic!("expected five functions");
                };
                let check = |checker: &mut Checker, copy, span| {
                    checker
                        .check_body(copy, span, &mut thir::Body::default())
                        .unwrap();
                };
                let own = |definition| DeclarationCopy {
                    definition,
                    arguments: ConstArguments::NONE,
                };
                check(checker, own(first.0), first.1);
                let parent = checker.tables.next_copy().unwrap();
                assert_eq!(parent.definition, wrap.0);
                check(checker, parent, wrap.1);
                checker.tables.withdraw_calls(Checking::Body(own(first.0)));
                assert_eq!(checker.tables.next_copy(), None);
                check(checker, own(other.0), other.1);
                assert!(!checker.tables.expansions.recheck_callers);
                let unrelated = checker.tables.next_copy().unwrap();
                assert_eq!(unrelated.definition, leaf.0);
                assert_eq!(checker.tables.next_copy(), None);
                check(checker, own(last.0), last.1);
                let revived = checker.tables.next_copy().unwrap();
                assert_eq!(revived.definition, leaf.0);
                assert_ne!(revived, unrelated);
                assert_eq!(checker.tables.next_copy(), None);
            },
        );
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
    }
}
