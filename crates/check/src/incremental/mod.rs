//! Optional reuse across compiles. A check collects reads in `Tracking`.
//! Only its module's `Snapshot` survives. On the next edit `Reuse` validates
//! and restores results together with their dependencies.

mod fingerprint;
mod reuse;
mod snapshot;
mod tracking;

use std::path::PathBuf;

use ids::{DeclarationCopy, DefId};
use model::program::Module;
use model::semantic_types::TypeId;
use resolve::Scope;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::observe::Observer;
use crate::{Checking, Tables};

/// Retained inputs belong to the driver that requested reuse. They live
/// across nested checker requests, but only snapshots survive a compile.
pub struct Tracking {
    modules: Box<[Dependencies]>,
    projections: FxHashMap<DeclarationCopy, FxHashSet<Read>>,
    resumed: FxHashSet<DeclarationCopy>,
}

/// Reads collected until the module finishes and can fingerprint each result.
#[derive(Default)]
struct Dependencies {
    snapshot: Snapshot,
    reads: FxHashMap<Checking, FxHashSet<Read>>,
    /// Each result walks a type's reachable declarations only once.
    read_types: FxHashSet<(Checking, TypeId)>,
}

/// Inputs needed to validate one module on the next edit. Pending
/// reads belong to this compile and never enter the snapshot.
#[derive(Default)]
pub struct Snapshot {
    resolution: Option<ModuleResolution>,
    results: FxHashMap<Checking, Kept>,
    /// A generic name stays the same when a field, payload or distinct target changes.
    open_part_fingerprints: FxHashMap<u32, u64>,
}

/// What one result read, kept between compiles.
struct Kept {
    /// Its source and the signatures containing its other source positions.
    text: u64,
    /// Start of each declaration containing a diagnostic, generic use or
    /// editor fact. Reuse shifts those positions when a declaration moves.
    places: Vec<(DefId, u32)>,
    /// Bodies need their own reuse check. Failed copies cannot be reused.
    /// Only comparable reads have a fingerprint.
    reads: Box<[(Read, Option<u64>)]>,
    /// Taken from a compile before, not checked in this one.
    reused: bool,
}

/// Stable identities of a module and the files its imports resolved to.
struct ModuleResolution {
    path: String,
    imports: Box<[PathBuf]>,
}

/// What a result reads, by a key that outlives a compile.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum Read {
    /// A declaration's type, signature or value, or a body needed at compile time.
    Result(Checking),
    /// Restore the definition of `Number<T>` alongside its declaration or
    /// the reader that supplied its open arguments.
    Projection(DeclarationCopy),
    /// The declaration's own name still finds it in this scope.
    Found(Scope, DefId),
    /// A miss, import or enum case needs the spelling to look it up again.
    Name(Scope, Box<str>),
    /// Suggestions and alias selection depend on the full set of names.
    Names(Scope),
}

/// The driver can validate and restore results only when it owns a
/// dependency collection. No evaluation or new checks happen here.
pub struct Reuse<'a, 'obs> {
    pub modules: &'a [Module],
    pub tables: &'a mut Tables,
    pub tracking: &'a mut Tracking,
    pub observer: Option<&'a mut (dyn Observer + 'obs)>,
}
