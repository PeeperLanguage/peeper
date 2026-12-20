//! Copies of a declaration with type or `const` parameters, a function's
//! (`fn Max<T>`) or a type's (`struct Box<T>`): each list of arguments
//! makes its own copy, checked once, with what its parameters are given.
//! What a copy is, each kind of declaration checks itself: a function its
//! signature, then its body (`next_copy`); a type its declaration.

use arena::Id;
use arena::List;
use diagnostics::Diagnostic;
use ids::ConstArguments;
use ids::DeclarationCopy;
use ids::DefId;
use ids::ModuleId;
use model::editor_facts;
use model::entries;
use model::semantic_types;
use model::thir;
use source::Origin;
use source::Owner;
use source::Span;
use tree::ast;

use super::uses::Use;
use crate::Checker;
use crate::Checking;
use crate::Context;
use crate::Frame;

/// A copy of a declaration with type or `const` parameters (`Tables::copies`).
/// How it was reached, its nesting, holds only for a copy made in this
/// compile: a copy reused from a compile before is not made again.
pub(crate) struct Copied {
    /// The copies it is made inside, each in the one before, counting
    /// itself: 1 for one a declaration given nothing makes.
    depth: u32,
    /// The enclosing copy when this one was first requested, if any.
    parent: Option<DeclarationCopy>,
    /// The copy at depth 1 it grew from: itself, or the root of the one
    /// it is made inside.
    root: DeclarationCopy,
    /// The module whose compile made it: its results and findings are
    /// kept with that module's (`Tables::result_module`).
    pub(crate) kept_in: ModuleId,
    /// Each `where` constraint false for what it is given, in its
    /// declaration's text: an error of each use (`use_copy`).
    pub(crate) false_constraints: Vec<Span>,
}

/// A declaration that keeps making new copies of itself, even indirectly,
/// is cut off after this many copies on one branch.
const RECURSIVE_COPY_LIMIT: u32 = 64;
/// Bound nesting even when no one declaration repeats enough to hit the
/// recursive limit. Hitting this bound does not imply recursion.
const COPY_NESTING_LIMIT: u32 = 256;

/// What the caller needs before a function copy can be made.
pub(super) enum SignatureCheck {
    Project(semantic_types::TypeId),
    Constant(usize),
    Deferred,
}

impl Checker<'_, '_> {
    /// The signature a call or interface method uses for `copy`, whose
    /// declaration's own is `own` (`function_type`). Only open arguments
    /// need a projected signature. For closed runtime uses in a generic own
    /// check, check the exact signature but not its `where`. Other closed
    /// uses check the constraints and schedule the body.
    pub(crate) fn function_type_given(
        &mut self,
        copy: DeclarationCopy,
        own: semantic_types::TypeId,
        used_at: Span,
        defer_copies: bool,
    ) -> semantic_types::TypeId {
        if copy.arguments == ConstArguments::NONE || own == semantic_types::TypeId::INVALID {
            return own;
        }
        if self.tables.types.arguments_open(copy.arguments) {
            if !self.tables.types.is_open(own) {
                return own;
            }
            return self.in_call_signature(copy, used_at, SignatureCheck::Project(own));
        }
        if !defer_copies {
            return self.copy_type_from_own(copy, own, used_at);
        }
        if let Some(&ty) = self.tables.deferred_signatures.get(&copy) {
            // What its types reach, which working it out read, for this
            // caller too.
            self.read_types(Some(ty));
            return ty;
        }
        // A copy made already is not this use's: its `where` and its
        // labels belong to the calls that make it, whatever the order.
        if let Some(start) = self
            .tables
            .stack
            .iter()
            .position(|frame| frame.copy() == copy)
        {
            self.report_cycle(start, used_at);
            return semantic_types::TypeId::INVALID;
        }
        let ty =
            source::grow_stack(|| self.in_call_signature(copy, used_at, SignatureCheck::Deferred));
        // Only a signature worked out whole is kept: one with an invalid
        // part reads no copy that failed, so the next caller checks again
        // and reads it.
        if !self.tables.types.signature_failed(ty) {
            self.tables.deferred_signatures.insert(copy, ty);
        }
        ty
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
            .filter(|parameter| !parameter.constant)
            .map(|parameter| parameter.ty)
            .chain(written.result);
        for (ty, slot) in parameters.iter_mut().chain([result]).zip(slots) {
            if !self.tables.types.is_open(*ty) {
                continue;
            }
            *ty = if let semantic_types::Type::Parameter { definition, place } =
                self.tables.types[*ty]
                && definition == copy.definition
            {
                let semantic_types::ConstArgument::Type(given) =
                    self.tables.types.arguments(copy.arguments)[place as usize]
                else {
                    unreachable!("a type parameter is given a type")
                };
                self.value_type_at(given, tree.types.span(slot))
            } else {
                self.resolve_value_type(slot)
            };
        }
        self.tables.types.intern(signature)
    }

    /// The type of `copy`, asked for at `used_at`: given nothing, its
    /// declaration's own (`function_type`, `declared_type`); else the type
    /// of its copy for what it is given, made the first time it is asked
    /// for, and for a function kept for the compile to build its body
    /// (`next_copy`). Invalid when the declaration's own check, or the
    /// copy's, has an error, or when a copy limit is reached, reported at
    /// `used_at`. Open arguments need no copy (`open_type`, `function_type_given`).
    pub fn copy_type(&mut self, copy: DeclarationCopy, used_at: Span) -> semantic_types::TypeId {
        let own = match model::program::entry(self.modules, copy.definition).kind {
            entries::EntryKind::Function(_) => self.function_type(copy.definition, used_at),
            _ => self.declared_type(copy.definition, used_at),
        };
        self.copy_type_from_own(copy, own, used_at)
    }

    /// `copy_type` for a caller that has the declaration's own type, `own`.
    fn copy_type_from_own(
        &mut self,
        copy: DeclarationCopy,
        own: semantic_types::TypeId,
        used_at: Span,
    ) -> semantic_types::TypeId {
        if copy.arguments == ConstArguments::NONE || own == semantic_types::TypeId::INVALID {
            return own;
        }
        if self.tables.copies.contains_key(&copy) {
            // No type yet: asked for again inside its own check, as a
            // `where` or a field can.
            let Some(ty) = self.tables.checked_copy_type(copy) else {
                let mut frames = self.tables.stack.iter();
                let start = (frames.position(|frame| frame.copy() == copy))
                    .expect("a copy without a type is being checked");
                self.report_cycle(start, used_at);
                return semantic_types::TypeId::INVALID;
            };
            self.use_copy(copy, ty, used_at);
            return ty;
        }
        let has_body = matches!(
            model::program::entry(self.modules, copy.definition).kind,
            entries::EntryKind::Function(_)
        );
        let check: fn(&mut Self, DefId) -> semantic_types::TypeId = if has_body {
            |checker, definition| checker.check_function(definition, true)
        } else {
            Checker::check_type_declaration
        };
        // Made outside any copy, as when a compile settles a kept one, it
        // starts a chain of its own.
        let made_inside = self.tables.stack.last().map(Frame::copy);
        let inside = made_inside.and_then(|made_inside| self.tables.copies.get(&made_inside));
        let (depth, parent, root) = match inside {
            Some(inside) => (inside.depth + 1, made_inside, inside.root),
            None => (1, None, copy),
        };
        if depth > RECURSIVE_COPY_LIMIT {
            let recursive = self.repeats_copy_definition(copy.definition, parent, root, depth);
            if recursive || depth > COPY_NESTING_LIMIT {
                // Report once at the use that exceeded a limit, then stop this root.
                if !self.tables.roots_too_deep.insert(root) {
                    return semantic_types::TypeId::INVALID;
                }
                let name = model::program::declared_path(self.modules, copy.definition);
                let message = if recursive {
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
        // Its own check is a result of its own, which a later compile may
        // reuse whole (docs/reuse-per-declaration.md, 3.3).
        self.tables.begin_result(Checking::Declaration(copy));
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
        for ty in given {
            self.read_types(Some(ty));
        }
        let frame = Frame {
            definition: copy.definition,
            arguments: copy.arguments,
            used_at,
            context: Context::Declaration,
        };
        // A type's copies are checked inside each other's fields.
        let ty =
            source::grow_stack(|| self.in_frame(frame, |checker| check(checker, copy.definition)));
        self.tables.end_result();
        // One with an error is kept too: its findings are shown once, at its
        // first use, and another use is not checked again.
        (self.tables.module_checks[kept_in.index()].copies).insert(copy, ty);
        self.use_copy(copy, ty, used_at);
        if ty == semantic_types::TypeId::INVALID {
            return ty;
        }
        if has_body {
            self.tables.deferred_signatures.remove(&copy);
            self.tables.work[kept_in.index()].copies_to_build.push(copy);
        }
        ty
    }

    /// Tests whether this branch already has `RECURSIVE_COPY_LIMIT` copies
    /// of `definition`. Cached uses do not add links, only new copies do.
    fn repeats_copy_definition(
        &self,
        definition: DefId,
        mut parent: Option<DeclarationCopy>,
        root: DeclarationCopy,
        depth: u32,
    ) -> bool {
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
                    return true;
                }
            }
            parent = copied.parent;
        }
        false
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
            self.tables.read_copy(given);
            self.record_use(given, span);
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
        self.tables.read_open_parts(given)
    }

    /// Give findings their own identity until gathering. Only callers
    /// keep the dependencies between compiles, including on cache hits.
    fn check_open_parts(&mut self, given: DeclarationCopy, span: Span) {
        self.tables.begin_result(Checking::Declaration(given));
        let DeclarationCopy {
            definition,
            arguments,
        } = given;
        let frame = Frame {
            definition,
            arguments,
            used_at: span,
            context: Context::Reread,
        };
        let parts = self.in_frame(frame, |checker| {
            let tree = &checker.module().ast;
            let &ast::Decl::Type(written) = checker.declaration(definition) else {
                unreachable!("only a type declaration is given type arguments");
            };
            (tree.part_types(written.ty).into_iter())
                .map(|part| part.map(|part| checker.resolve_value_type(part)))
                .collect()
        });
        self.tables.finish_open_parts(given, parts);
    }

    /// What the declaration `definition` is checked with outside any copy
    /// (`Entry::copy_parameters`): each parameter that stands for a
    /// type, `<T>` or `const T: type`, is itself (`Type::Parameter`), so
    /// what depends on it each copy decides; a `const` value's place holds
    /// no value: `declare_parameters` gives it its type.
    /// Not the type here: this runs before the signature is checked, and only
    /// that check (`signature_type`) may report the type; it is read again
    /// only once that check passed, silently. Nothing when it has none.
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
            crate::base::reporting::argument_count_message(
                name,
                "type argument",
                count,
                false,
                given,
            )
        };
        self.error(diagnostics::WRONG_ARGUMENT_COUNT, message, span);
    }

    /// Read the callee's text with the call's arguments, but keep reads and
    /// findings in the caller's result. The signature already owns its facts.
    pub(super) fn in_call_signature(
        &mut self,
        copy: DeclarationCopy,
        used_at: Span,
        check: SignatureCheck,
    ) -> semantic_types::TypeId {
        // Completion reads the function's own patterns without a caller.
        let caller = self.tables.building().map(|by| {
            let module = self.tables.result_module(by).index();
            (by, module, self.tables.module_checks[module].findings.len())
        });
        let frame = Frame {
            definition: copy.definition,
            arguments: copy.arguments,
            used_at,
            context: match caller {
                Some(_) => Context::Call {
                    caller: self.current_declaration(),
                },
                None => Context::Reread,
            },
        };
        let ty = self.in_frame(frame, |checker| match check {
            SignatureCheck::Project(own) => checker.project_signature(copy, own),
            SignatureCheck::Deferred => checker.check_function(copy.definition, false),
            SignatureCheck::Constant(place) => {
                let tree = &checker.module().ast;
                let signature = checker.function_declaration(copy.definition).signature;
                let parameter = tree
                    .children
                    .lists
                    .items(signature.parameters)
                    .nth(place)
                    .expect("the function has a parameter at `place`");
                checker.resolve_value_type(tree.children.params[parameter].ty)
            }
        });
        if let Some((by, module, mark)) = caller
            && self.tables.module_checks[module].findings.len() != mark
        {
            let usage = Use {
                by,
                copy,
                at: Origin {
                    owner: Owner::Declaration(self.current_declaration()),
                    span: used_at,
                },
                call: match check {
                    SignatureCheck::Deferred => None,
                    SignatureCheck::Project(_) | SignatureCheck::Constant(_) => {
                        Some(copy.definition)
                    }
                },
            };
            self.label_since(mark, usage);
        }
        ty
    }

    /// Records that the result being built uses `copy`, whose checked type
    /// is `ty`, at `used_at` in the text of the declaration being checked: it
    /// reads the copy's face, and the use may be the one gathering labels
    /// the copy's findings at. A `where` constraint false for the copy is
    /// this use's error, at the use.
    fn use_copy(&mut self, copy: DeclarationCopy, ty: semantic_types::TypeId, used_at: Span) {
        self.tables.read_copy(copy);
        // A struct's or enum's face holds its parts and layout; a function's
        // or interface's holds only the types its signatures name, as a
        // returned enum the caller lays out, so it reads what they reach.
        if !matches!(
            self.tables.types[ty],
            semantic_types::Type::Struct { .. } | semantic_types::Type::Enum { .. }
        ) {
            self.read_types(Some(ty));
        }
        self.record_use(copy, used_at);
        let false_constraints = self.tables.copies[&copy].false_constraints.clone();
        if false_constraints.is_empty() || self.tables.building().is_none() {
            return;
        }
        let user = self.current_declaration();
        let file = &self.modules[copy.definition.module.index()].ast.file;
        let name = model::program::copy_name(self.modules, &self.tables.types, copy);
        for span in false_constraints {
            let message = format!("`{}` is false for `{name}`", file.slice(span));
            let diagnostic = Diagnostic::new(diagnostics::INVALID_OPERATION, message)
                .label(user, used_at, "")
                .label(copy.definition, span, "");
            self.report(diagnostic);
        }
    }

    /// Makes the fact that the name ending at `name_end` is a function
    /// (`record`) the fact that its call there made `copy`, of the type
    /// `ty`. Only a body checked once has it: a copy has no facts, and a
    /// function's own body (`check_body`) makes no copy, so it would have
    /// only those that other calls happened to make.
    pub(crate) fn record_copy(
        &mut self,
        name_end: u32,
        copy: DeclarationCopy,
        ty: semantic_types::TypeId,
    ) {
        let frame = self
            .tables
            .stack
            .last()
            .expect("a declaration is being checked");
        if frame.arguments != ConstArguments::NONE {
            return;
        }
        let names_it = |kind| matches!(kind, editor_facts::FactKind::Name(thir::Symbol::Function(named)) if named == copy.definition);
        let by = self.tables.building();
        let facts = self.tables.facts.as_mut();
        let Some(facts) = facts.zip(by).and_then(|(facts, by)| facts.get_mut(&by)) else {
            return; // none are recorded
        };
        let mut facts = facts.iter_mut().rev();
        // The facts of the call's arguments were recorded after its name's.
        if let Some(fact) = facts.find(|fact| fact.span.end == name_end && names_it(fact.kind)) {
            fact.kind = editor_facts::FactKind::Copy { function: copy, ty };
        }
    }
}

impl crate::Tables {
    /// A copy of a function whose body the compile has not built, the
    /// newest first; building one may make more. One grown from a root that
    /// hit a copy limit is skipped.
    pub fn next_copy(&mut self) -> Option<DeclarationCopy> {
        while let Some(copy) = self.current_work_mut().copies_to_build.pop() {
            if !self.grew_too_deep(copy) {
                return Some(copy);
            }
        }
        None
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

    /// Whether `copy` grew from a root that already hit a copy limit:
    /// its body is not built.
    pub fn grew_too_deep(&self, copy: DeclarationCopy) -> bool {
        (self.copies.get(&copy)).is_some_and(|copied| self.roots_too_deep.contains(&copied.root))
    }
}
