//! Record the original checks' names across a program or details at a cursor.

use check::Checking;
use check::observe::{FactKind, IncompleteType, Observer};
use ids::ConstArguments;
use ids::DeclarationCopy;
use ids::DefId;
use ids::ModuleId;
use model::program::Module;
use model::semantic_types::TypeId;
use model::thir::BindingSite;
use model::thir::Body;
use model::thir::Local;
use model::thir::Symbol;
use resolve::Scope;
use rustc_hash::{FxHashMap, FxHashSet};
use source::Span;

#[derive(Clone, Copy, Debug)]
pub struct Fact {
    pub span: Span,
    pub kind: FactKind,
}

impl Fact {
    /// In `pair.0`, `pair` is a name. Hover on `0` needs the first part's type.
    pub fn is_name(&self) -> bool {
        match self.kind {
            FactKind::Name(_)
            | FactKind::Copy { .. }
            | FactKind::Member { .. }
            | FactKind::Parameter { .. }
            | FactKind::Binding { .. }
            | FactKind::BoundParameter(_) => true,
            FactKind::Literal(_)
            | FactKind::PathType(_)
            | FactKind::Part { .. }
            | FactKind::MemberOf(_)
            | FactKind::Receiver(_)
            | FactKind::SpreadArgument { .. }
            | FactKind::SpreadEntry { .. }
            | FactKind::Matched(_) => false,
        }
    }
}

/// Group facts by the check that can replace them, including after an edit.
pub struct Index {
    modules: Box<[FxHashMap<Checking, Vec<Fact>>]>,
    request: Request,
}

/// A bad field in `P<T>` fails for all copies. One that fails in
/// `P<&i32>` alone must still be offered on `P<i32>`.
#[derive(Default)]
pub struct RejectedMembers {
    slots: FxHashSet<(DeclarationCopy, u32)>,
}

impl RejectedMembers {
    pub fn contains(&self, definition: DefId, arguments: ConstArguments, place: u32) -> bool {
        let rejected = |arguments| {
            let owner = DeclarationCopy {
                definition,
                arguments,
            };
            self.slots.contains(&(owner, place))
        };
        rejected(arguments) || arguments != ConstArguments::NONE && rejected(ConstArguments::NONE)
    }
}

enum Request {
    /// The previous index supplies facts only when the compiler approves reuse.
    Program(Box<[FxHashMap<Checking, Vec<Fact>>]>),
    /// Only a query inside a constant initializer or `where` needs its locals.
    Query {
        offset: u32,
        keep_body_of: Option<DefId>,
        body: Option<Box<Body>>,
        incomplete: FxHashMap<(Checking, Span), IncompleteType>,
        rejected: RejectedMembers,
    },
}

impl Default for Index {
    fn default() -> Self {
        Index {
            modules: Box::default(),
            request: Request::Program(Box::default()),
        }
    }
}

impl Index {
    pub fn query(keep_body_of: Option<DefId>, offset: u32) -> Self {
        Index {
            modules: Box::default(),
            request: Request::Query {
                offset,
                keep_body_of,
                body: None,
                incomplete: FxHashMap::default(),
                rejected: RejectedMembers::default(),
            },
        }
    }

    /// A module's facts in their original results, or all reached modules.
    pub fn facts(&self, only: Option<ModuleId>) -> impl Iterator<Item = (Checking, &Fact)> {
        let modules = match only {
            Some(id) => self
                .modules
                .get(id.index()..=id.index())
                .unwrap_or_default(),
            None => &self.modules,
        };
        modules
            .iter()
            .flatten()
            .flat_map(|(&by, facts)| facts.iter().map(move |fact| (by, fact)))
    }

    /// A constant or constraint can own different locals from the function body.
    pub fn into_module(
        mut self,
        module: ModuleId,
    ) -> (
        FxHashMap<Checking, Vec<Fact>>,
        Option<Box<Body>>,
        RejectedMembers,
    ) {
        let (body, rejected) = match self.request {
            Request::Query { body, rejected, .. } => (body, rejected),
            Request::Program(_) => (None, RejectedMembers::default()),
        };
        (
            std::mem::take(&mut self.modules[module.index()]),
            body,
            rejected,
        )
    }
}

impl Observer for Index {
    fn wants_receiver(&self, value_end: u32, field: Span) -> bool {
        // An unfinished `x.  ` has an empty name immediately after the dot.
        matches!(self.request, Request::Query { offset, .. }
            if value_end <= offset && (offset <= field.end || field.start == field.end))
    }

    fn begin(&mut self, modules: usize) {
        match &mut self.request {
            Request::Program(previous) => *previous = std::mem::take(&mut self.modules),
            Request::Query {
                incomplete,
                rejected,
                ..
            } => {
                incomplete.clear();
                rejected.slots.clear();
            }
        }
        self.modules = (0..modules).map(|_| FxHashMap::default()).collect();
    }

    fn record(&mut self, by: Checking, span: Span, kind: FactKind) {
        let fact = Fact { span, kind };
        let query = matches!(self.request, Request::Query { .. });
        if !query && !fact.is_name() {
            return;
        }
        // The body owns parameter bindings. Cursor queries already have
        // ordinary parameters from the signature.
        if let FactKind::Binding {
            local,
            site: BindingSite::Parameter,
        } = kind
            && (!matches!(by, Checking::Body(_)) || query && matches!(local, Local::Variable(_)))
        {
            return;
        }
        self.modules[by.definition().module.index()]
            .entry(by)
            .or_default()
            .push(fact);
    }

    fn reject_member(&mut self, owner: DeclarationCopy, place: u32) {
        if let Request::Query { rejected, .. } = &mut self.request {
            rejected.slots.insert((owner, place));
        }
    }

    fn record_incomplete_type(&mut self, by: Checking, span: Span, ty: IncompleteType) {
        if let Request::Query { incomplete, .. } = &mut self.request {
            incomplete.insert((by, span), ty);
        }
    }

    fn incomplete_type(&self, by: Checking, span: Span) -> Option<IncompleteType> {
        let Request::Query { incomplete, .. } = &self.request else {
            return None;
        };
        // Parameters are declared in the signature and used in the body.
        incomplete
            .get(&(by, span))
            .or_else(|| match by {
                Checking::Body(copy) => incomplete.get(&(Checking::Declaration(copy), span)),
                Checking::Declaration(_) => None,
            })
            .copied()
    }

    fn record_copy(
        &mut self,
        by: Checking,
        name_end: u32,
        copy: DeclarationCopy,
        signature: &mut dyn FnMut() -> Option<TypeId>,
    ) {
        if !matches!(self.request, Request::Query { .. }) {
            return;
        }
        let Some(facts) = self.modules[by.definition().module.index()].get_mut(&by) else {
            return;
        };
        // The arguments' facts follow the name, even for nested calls to the same function.
        if let Some(fact) = facts.iter_mut().rfind(|fact| {
            fact.span.end == name_end
                && matches!(fact.kind, FactKind::Name(Symbol::Function(id)) if id == copy.definition)
        }) && let Some(ty) = signature()
        {
            fact.kind = FactKind::Copy { function: copy, ty };
        }
    }

    fn declaration_body(&mut self, definition: DefId, body: Body) {
        if let Request::Query {
            keep_body_of: Some(keep),
            body: kept,
            ..
        } = &mut self.request
            && definition == *keep
        {
            *kept = Some(Box::new(body));
        }
    }

    /// A retry must replace both the facts and any body they refer to.
    fn discard(&mut self, by: Checking) {
        self.modules[by.definition().module.index()].remove(&by);
        let Request::Query {
            incomplete,
            rejected,
            keep_body_of,
            body,
            ..
        } = &mut self.request
        else {
            return;
        };
        incomplete.retain(|&(owner, _), _| owner != by);
        if let Checking::Declaration(copy) = by {
            rejected.slots.retain(|&(owner, _)| owner != copy);
            if Some(copy.definition) == *keep_body_of && copy.arguments == ConstArguments::NONE {
                *body = None;
            }
        }
    }

    fn restore(&mut self, modules: &[Module], by: Checking, relocate: &dyn Fn(&mut Span)) {
        let Request::Program(previous) = &mut self.request else {
            return;
        };
        let module = by.definition().module.index();
        let Some(mut facts) = previous[module].remove(&by) else {
            return;
        };
        for fact in &mut facts {
            relocate(&mut fact.span);
            match &mut fact.kind {
                FactKind::Name(Symbol::TypeArgument { declared, .. }) => relocate(declared),
                FactKind::Name(Symbol::Module(import)) => {
                    // Reuse checked the target, but the alias can move to another slot.
                    let name = modules[module].ast.file.slice(fact.span);
                    let imports = &modules[import.importer.index()].imports;
                    if imports
                        .get(import.index as usize)
                        .and_then(|slot| slot.name())
                        == Some(name)
                    {
                        continue;
                    }
                    let Some(Symbol::Module(current)) =
                        resolve::untracked(modules).lookup(Scope::Module(import.importer), name)
                    else {
                        unreachable!("a reused import still resolves to the same module")
                    };
                    *import = current;
                }
                _ => {}
            }
        }
        self.modules[module].insert(by, facts);
    }

    /// Release changed declarations as soon as this module has settled.
    fn finish_module(&mut self, module: ModuleId) {
        if let Request::Program(previous) = &mut self.request
            && let Some(old) = previous.get_mut(module.index())
        {
            *old = FxHashMap::default();
        }
    }

    /// Release the old module slots, including those no longer reachable.
    fn finish(&mut self) {
        if let Request::Program(previous) = &mut self.request {
            *previous = Box::default();
        }
    }
}
