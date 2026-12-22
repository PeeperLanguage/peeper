//! Generic call queries used by editor completion.

use ids::DefId;
use model::semantic_types;
use source::Span;

use super::fixed_values;
use crate::Checker;

impl Checker<'_, '_> {
    /// Whether the owner and callable each need an explicit list, assuming
    /// the argument slots are filled with matching values.
    pub fn needs_type_arguments(
        &mut self,
        definition: DefId,
        owner_type: Option<semantic_types::TypeId>,
        first: usize,
        span: Span,
    ) -> Option<[bool; 2]> {
        let function = model::program::entry(self.modules, definition).function();
        let owner_count = function.owner_parameters;
        let mut found = vec![None; owner_count + function.type_positions.len()];
        self.find_owner_arguments(owner_type, &mut found[..owner_count]);
        let owner_supplied = found[..owner_count].iter().all(Option::is_some);
        if owner_supplied && function.angle_parameters().next().is_none() {
            return Some([false, false]);
        }
        let parameters = &function.parameters[first..];
        if !parameters.is_empty() {
            let signature = self.declared_type(definition, span);
            if self.tables.types.signature_failed(signature) {
                return None;
            }
            let semantic_types::Type::Function { parameters, .. } = &self.tables.types[signature]
            else {
                unreachable!("a checked signature is a function type")
            };
            for (_, _, pattern) in fixed_values(function, parameters, first) {
                self.tables
                    .types
                    .find_parameters(pattern, pattern, definition, &mut found);
                if found.iter().all(Option::is_some) {
                    return Some([false, false]);
                }
            }
        }
        let (owner, callable) = found.split_at(owner_count);
        let callable = function.angle_parameters().any(|i| callable[i].is_none());
        // Writing the callable's list disables inference for the owner too.
        Some([
            !owner_supplied && (callable || owner.iter().any(Option::is_none)),
            callable,
        ])
    }
}
