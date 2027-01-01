//! Active checks. Each frame identifies both the result being built and
//! the source being read. A call can read another module's signature while
//! keeping its diagnostics and dependencies with the caller.

use diagnostics::Diagnostic;
use ids::{ConstArguments, DeclarationCopy, DefId, ModuleId};
use model::entries;
use source::Span;
use tree::ast;

use super::generics::copies::SignatureCheck;
use crate::{Checker, Checking, Tables};

#[derive(Clone, Copy)]
pub(crate) struct Frame {
    /// The stable key that owns diagnostics and dependencies.
    pub(crate) result: Checking,
    /// The text and substitutions in use, including a generic's own parameters.
    pub(crate) source: DeclarationCopy,
    pub(crate) used_at: Span,
    /// A signature read for the preceding frame belongs to that caller.
    pub(crate) call: Option<SignatureCheck>,
}

impl Frame {
    /// Only the declaration's own signature and body describe its source text.
    pub(crate) fn is_original(&self) -> bool {
        self.call.is_none() && self.result.copy().arguments == ConstArguments::NONE
    }

    /// Generic declarations bind their own parameters until a caller supplies arguments.
    pub(crate) fn is_generic_declaration(&self) -> bool {
        self.is_original() && self.source.arguments != ConstArguments::NONE
    }
}

impl Tables {
    /// The result that owns work requested by the current check.
    pub fn building(&self) -> Option<Checking> {
        self.stack.last().map(|frame| frame.result)
    }

    /// Between requests a new copy belongs to the module being compiled.
    pub(crate) fn checking(&self) -> ModuleId {
        self.building()
            .map_or(self.compiling, |result| result.definition().module)
    }

    /// A constant that calls an active function would depend on itself.
    pub fn is_checking(&self, copy: DeclarationCopy) -> bool {
        self.stack.iter().any(|frame| frame.source == copy)
    }
}

impl<'p> Checker<'_, 'p> {
    /// Start one result. Reading a signature at a call uses `in_frame`
    /// directly because that work still belongs to the caller.
    pub(crate) fn in_result<T>(
        &mut self,
        result: Checking,
        used_at: Span,
        check: impl FnOnce(&mut Self) -> T,
    ) -> T {
        #[cfg(feature = "incremental")]
        if let Some(reads) = self.services.dependencies() {
            reads.begin(self.tables, result);
        }
        let mut source = result.copy();
        if source.arguments == ConstArguments::NONE {
            source.arguments = self.own_arguments(source.definition);
        }
        self.in_frame(
            Frame {
                result,
                source,
                used_at,
                call: None,
            },
            check,
        )
    }

    /// What `check` finds with `frame` on top of the stack.
    pub(crate) fn in_frame<T>(&mut self, frame: Frame, check: impl FnOnce(&mut Self) -> T) -> T {
        self.tables.stack.push(frame);
        let result = check(self);
        self.tables.stack.pop();
        result
    }

    pub(crate) fn frame(&self) -> &Frame {
        self.tables
            .stack
            .last()
            .expect("a declaration is being checked")
    }

    /// Reports the cycle that the declaration checked last closes by asking,
    /// at `closing`, for `stack[start]`: one place for each step, where a
    /// declaration names the next.
    pub(crate) fn report_cycle(&mut self, start: usize, closing: Span) {
        let modules = self.modules;
        let cycle = &self.tables.stack[start..];
        let first = cycle[0].source.definition;
        let (first_name, _) = model::program::declared_name(modules, first);
        let kind = |definition| &model::program::entry(modules, definition).kind;
        let only_aliases = (cycle.iter())
            .all(|asker| matches!(kind(asker.source.definition), entries::EntryKind::Alias));
        let what = match kind(first) {
            entries::EntryKind::Alias if only_aliases => "is an alias of itself",
            entries::EntryKind::Constant | entries::EntryKind::Function(_) => "depends on itself",
            entries::EntryKind::Struct { .. }
            | entries::EntryKind::Interface { .. }
            | entries::EntryKind::Enum { .. }
            | entries::EntryKind::Distinct
            | entries::EntryKind::Alias => "holds itself",
        };
        let first_text = model::program::declared_path(modules, first);
        let mut diagnostic = Diagnostic::new(
            diagnostics::CIRCULAR_DEPENDENCY,
            format!("`{first_text}` {what}"),
        )
        .label(
            first,
            first_name.span,
            format!("`{first_text}` is defined here"),
        );
        // Each declaration of the cycle asks for the next, the last for the
        // first again.
        let asked = (cycle[1..].iter())
            .map(|asked| (asked.source.definition, asked.used_at))
            .chain([(first, closing)]);
        for (step, (asker, (asked, span))) in cycle.iter().zip(asked).enumerate() {
            let asker = asker.source.definition;
            let verb = match kind(asker) {
                entries::EntryKind::Alias => "is an alias of",
                entries::EntryKind::Distinct => "is defined from",
                entries::EntryKind::Constant | entries::EntryKind::Function(_) => "uses",
                entries::EntryKind::Struct { .. }
                | entries::EntryKind::Interface { .. }
                | entries::EntryKind::Enum { .. } => "holds",
            };
            let asker_text = model::program::declared_path(modules, asker);
            let asked_text = model::program::declared_path(modules, asked);
            let closes = if step + 1 == cycle.len() {
                ", closing the cycle"
            } else {
                ""
            };
            let message = format!("`{asker_text}` {verb} `{asked_text}`{closes}");
            diagnostic = diagnostic.label(asker, span, message);
        }
        // `A + A` closes the same cycle twice: only the closing place differs.
        let same_path = |earlier: &Diagnostic| {
            earlier.code == diagnostics::CIRCULAR_DEPENDENCY
                && earlier
                    .label_sites()
                    .rev()
                    .skip(1)
                    .eq(diagnostic.label_sites().rev().skip(1))
        };
        // The first frame owns the cycle, even if it was reading a callee.
        let by = cycle[0].result;
        let module = self.tables.result_module(by).index();
        if !self.tables.module_checks[module]
            .emitted_diagnostics()
            .iter()
            .any(same_path)
        {
            self.report_at(start, diagnostic);
        }
    }

    /// The declaration being checked: the innermost one on the stack. A place
    /// the checker finds in its text is labeled with it
    /// (`Owner::Declaration`), not with the file, so what is kept of the
    /// declaration moves with it when lines are added above it
    /// (docs/reuse-per-declaration.md, 3.1).
    pub(crate) fn current_declaration(&self) -> DefId {
        self.frame().source.definition
    }

    /// The module being checked: the innermost declaration's.
    pub(crate) fn current_module(&self) -> ModuleId {
        self.current_declaration().module
    }

    /// The declaration `definition` as written. A module's tree is read
    /// only by work running in that module's context (`in_frame`): what
    /// others read of a declaration is its entry (`model::program::entry`).
    pub(crate) fn declaration(&self, definition: DefId) -> &'p ast::Decl {
        assert_eq!(
            definition.module,
            self.current_module(),
            "another module's declaration is read through its entry"
        );
        model::program::declaration(self.modules, definition)
    }

    /// The function `definition` as written (`declaration`).
    pub(crate) fn function_declaration(&self, definition: DefId) -> &'p ast::Function {
        match self.declaration(definition) {
            ast::Decl::Function(function) => function,
            _ => unreachable!("`{definition:?}` is a function"),
        }
    }

    /// The module being checked.
    pub(crate) fn module(&self) -> &'p model::program::Module {
        &self.modules[self.current_module().index()]
    }
}
