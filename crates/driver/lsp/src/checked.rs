//! What the last check of a program found, kept for the next one and for
//! requests.

use std::collections::HashMap;
use std::path::PathBuf;

use lsp_types::CodeAction;
use source_index::Index;

/// What the server keeps of a program between checks.
pub(crate) struct Checked {
    pub(crate) results: compile::Results<Index>, // last compile, kept across failed loads for reuse
    pub(crate) published: HashMap<PathBuf, Published>,
    /// Latest load, even if uncheckable. Requests use this graph, and the
    /// next load keeps its trees where the text is unchanged.
    pub(crate) program: Option<model::program::Program>,
}

/// Actions for one file in the latest diagnostic publication.
pub(crate) struct Published {
    /// Each diagnostic with fixes has one ID for all its alternatives.
    pub(crate) quick_fixes: HashMap<u64, Box<[CodeAction]>>,
    pub(crate) fix_all: Option<CodeAction>,
}

impl Default for Checked {
    /// Nothing checked yet; each check's results are kept for the next.
    fn default() -> Checked {
        Checked {
            results: compile::Results::reusable().observe::<Index>(),
            published: HashMap::new(),
            program: None,
        }
    }
}
