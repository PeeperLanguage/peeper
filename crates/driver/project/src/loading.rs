//! Loading one module: reading and parsing its file on a worker thread, and
//! resolving its imports to the modules they name.

use std::borrow::Cow;
use std::collections::HashMap;
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::{Duration, SystemTime};

use diagnostics::Diagnostic;
use diagnostics::fix::Confidence;
use diagnostics::fix::Fix;
use diagnostics::suggest::nearest_name;
use ids::ModuleId;
use model::entries;
use model::program::{FileStamp, Import, ImportKind, Module};
use source::{Origin, Owner, SourceFile, Span};
use tree::ast::Tree;

use crate::PRELUDE_PATH;
use crate::entries::module_entries;
use crate::names;
use crate::packages;
use crate::packages::InvalidImport;
use source::path_text;

/// A module being loaded: its imports are known by path until every module
/// has its place in the program's order.
pub(crate) struct Loaded {
    pub(crate) path: String,
    pub(crate) ast: Arc<Tree>,
    pub(crate) declarations: Arc<entries::Declarations>, // of `ast`
    pub(crate) names: Arc<entries::Names>,               // of `ast`
    pub(crate) imports: Vec<(ImportKind, String)>,       // with the imported module's path
    pub(crate) imports_complete: bool, // every written import names a module it brings in
    /// Invalid module paths and where they were imported, or None for the file itself.
    pub(crate) bad_names: Vec<(String, Option<Span>)>,
    pub(crate) diagnostics: Vec<Diagnostic>,
    pub(crate) stamp: Option<FileStamp>,
}

pub(crate) struct Job<'m> {
    pub(crate) path: String,
    pub(crate) file: PathBuf,
    pub(crate) standalone: bool, // a file in no package, checked on its own: it cannot import
    /// Taken before the file is read, so a write after it gives the next
    /// load another stamp; `None` for an editor's text.
    stamp: Option<FileStamp>,
    /// The module the load before read from the file: its declarations'
    /// slots are kept, and its tree is taken while the text is the same if
    /// `may_keep`.
    previous: Option<&'m Module>,
    /// Whether the previous module's tree may be taken: it was complete and
    /// gave no diagnostic, which a parse would give again.
    may_keep: bool,
}

impl<'m> Job<'m> {
    /// The job of loading `file`, with the module of `previous` (by file)
    /// read from it before, and whether its tree may be taken.
    pub(crate) fn new(
        path: String,
        file: PathBuf,
        standalone: bool,
        open_files: &HashMap<PathBuf, impl AsRef<str>>,
        previous: &HashMap<&Path, (&'m Module, bool)>,
    ) -> Job<'m> {
        let stamp = if open_files.contains_key(&file) {
            None
        } else {
            stamp_of(&file)
        };
        let (previous, may_keep) = match previous.get(file.as_path()) {
            Some(&(module, may_keep)) => (Some(module), may_keep),
            None => (None, false),
        };
        Job {
            path,
            file,
            standalone,
            stamp,
            previous,
            may_keep,
        }
    }

    /// The previous module, when its tree may be taken.
    fn kept(&self) -> Option<&'m Module> {
        self.previous.filter(|_| self.may_keep)
    }

    /// The kept module when its stamp matches and the load trusts stamps.
    pub(crate) fn same_on_disk(&self, verify_disk: bool) -> Option<&'m Module> {
        if verify_disk || self.stamp.is_none() {
            return None;
        }
        self.kept().filter(|module| module.stamp == self.stamp)
    }
}

/// How old a file's modified time must be before its stamp is trusted: a
/// filesystem may keep the time to the second only, so a write within the
/// same second could leave it as it was.
const SETTLED: Duration = Duration::from_secs(2);

/// Reads, parses and resolves the imports of one module, taking
/// its text from `open_files` when it is open there. A file whose text is
/// that of the job's kept module takes its tree, its declarations and its
/// names, and is not parsed again; a matching stamp skips the read unless
/// this load verifies disk text. A file that cannot be read, or is not UTF-8, gets an
/// empty tree and one error.
pub(crate) fn load_module(
    packages: &HashMap<String, PathBuf>,
    open_files: &HashMap<PathBuf, impl AsRef<str>>,
    job: Job,
    with_prelude: bool,
    verify_disk: bool,
) -> Loaded {
    let same_on_disk = job.same_on_disk(verify_disk);
    let text = same_on_disk.is_none().then(|| -> std::io::Result<_> {
        if let Some(text) = open_files.get(&job.file).map(AsRef::as_ref) {
            check_size(text.len())?;
            return Ok(Ok(Cow::Borrowed(text)));
        }
        let bytes = std::fs::read(&job.file)?;
        check_size(bytes.len())?;
        Ok(String::from_utf8(bytes).map(Cow::Owned))
    });
    let keep = |module: &Module| {
        let (ast, declarations) = (module.ast.clone(), module.declarations.clone());
        (ast, declarations, module.names.clone(), Vec::new())
    };
    // A tree that is not parsed has no declarations.
    let (ast, declarations, names, diagnostics) = match text {
        None => keep(same_on_disk.expect("a file is not read only when it is as it was")),
        Some(Ok(Ok(text)))
            if let Some(module) = job.kept()
                && module.ast.file.text == text =>
        {
            keep(module)
        }
        Some(Ok(Ok(text))) => parse(SourceFile::new(&job.file, text), job.previous),
        Some(Ok(Err(error))) => {
            // The text up to the bad byte is kept as is, so the error points at it.
            let at = error.utf8_error().valid_up_to();
            let text = String::from_utf8_lossy(error.as_bytes()).into_owned();
            let file = Arc::new(SourceFile::new(&job.file, text));
            let bad = Span::new(at, at + char::REPLACEMENT_CHARACTER.len_utf8());
            let error =
                Diagnostic::new(diagnostics::UNEXPECTED_CHARACTER, "file is not valid UTF-8")
                    .label(&file, bad, "this byte is not UTF-8")
                    .note("Peeper source files must be UTF-8 text");
            let tree = Arc::new(Tree::new(file));
            (tree, Arc::default(), Arc::default(), vec![error])
        }
        Some(Err(error)) => {
            let file = Arc::new(SourceFile::new(&job.file, ""));
            let message = format!("read module: {}: {error}", path_text(file.disk_path()));
            let error = Diagnostic::new(diagnostics::MODULE_NOT_FOUND, message);
            let tree = Arc::new(Tree::new(file));
            (tree, Arc::default(), Arc::default(), vec![error])
        }
    };
    let mut loaded = Loaded {
        path: job.path,
        ast,
        declarations,
        names,
        imports: Vec::new(),
        imports_complete: true,
        bad_names: Vec::new(),
        diagnostics,
        stamp: job.stamp,
    };
    if packages::dotted_name(&loaded.path) && crate::is_source_file(&job.file) {
        loaded.bad_names.push((loaded.path.clone(), None));
    }
    loaded.resolve_imports(packages, open_files, job.standalone, with_prelude);
    loaded
}

fn check_size(len: usize) -> std::io::Result<()> {
    if len > source::MAX_FILE_BYTES {
        Err(std::io::Error::other("a source file holds at most 4 GiB"))
    } else {
        Ok(())
    }
}

fn parse(
    file: SourceFile,
    previous: Option<&Module>,
) -> (
    Arc<Tree>,
    Arc<entries::Declarations>,
    Arc<entries::Names>,
    Vec<Diagnostic>,
) {
    let (tree, mut errors) = parser::parse(&Arc::new(file));
    let entries = module_entries(&tree);
    let previous = previous.map(|module| (&*module.declarations, &*module.ast.file));
    let declarations = entries::Declarations::new(entries, &tree.file, previous);
    let (names, name_errors) = names::module_names(&tree, &declarations);
    errors.extend(name_errors);
    (
        Arc::new(tree),
        Arc::new(declarations),
        Arc::new(names),
        errors,
    )
}

/// Try expression edits on the open text without reloading dependencies.
pub fn with_edits(module: &Module, text: String) -> Option<Module> {
    check_size(text.len()).ok()?;
    let file = SourceFile::new(module.ast.file.disk_path(), text);
    let (ast, declarations, names, errors) = parse(file, Some(module));
    fn imports(tree: &Tree) -> impl Iterator<Item = &str> {
        tree.imports
            .iter()
            .map(|import| tree.file.slice(import.span))
    }
    if !ast.complete
        || errors.iter().any(Diagnostic::is_error)
        || !imports(&ast).eq(imports(&module.ast))
    {
        return None;
    }
    Some(Module {
        ast,
        declarations,
        names,
        stamp: None,
        ..module.clone()
    })
}

impl Loaded {
    /// The module, its imports resolved to the places in `ids`.
    pub(crate) fn into_module(self, ids: &HashMap<String, ModuleId>) -> Module {
        let imports = self.imports.into_iter();
        let imports = imports.map(|(kind, path)| Import {
            kind,
            module: ids[&path], // every imported module is loaded
        });
        Module {
            path: self.path,
            ast: self.ast,
            imports: imports.collect(),
            declarations: self.declarations,
            names: self.names,
            stamp: self.stamp,
        }
    }

    pub(crate) fn resolve_imports(
        &mut self,
        packages: &HashMap<String, PathBuf>,
        open_files: &HashMap<PathBuf, impl AsRef<str>>,
        standalone: bool,
        with_prelude: bool,
    ) {
        let file = self.ast.file.clone();
        let mut aliases = HashMap::new(); // alias -> import path
        for (index, import) in (0..).zip(&self.ast.imports) {
            let error = |code, message: String| {
                Diagnostic::new(code, message).label(&file, import.span, "")
            };
            // A guess that the import meant the path `meant`, if any.
            let guess = |diagnostic: Diagnostic, meant: Option<String>| match meant {
                // Written back as a literal only when it needs no escape.
                Some(meant)
                    if !meant.contains(['"', '\\']) && !meant.contains(char::is_control) =>
                {
                    let literal = format!("\"{meant}\"");
                    let message = format!("did you mean {literal}?");
                    let fix = Fix {
                        at: Origin {
                            owner: Owner::File(file.clone()),
                            span: import.path,
                        },
                        new_text: literal,
                    };
                    diagnostic.fix(message, vec![fix], Confidence::Manual)
                }
                _ => diagnostic,
            };
            if standalone {
                let message = "a single file cannot import; check its project folder instead";
                self.diagnostics
                    .push(error(diagnostics::INVALID_IMPORT_PATH, message.to_string()));
                self.imports_complete = false;
                continue;
            }
            let bytes = literal::value(file.slice(import.path));
            let Ok(written) = str::from_utf8(&bytes) else {
                let message = "import path must be valid UTF-8";
                self.diagnostics
                    .push(error(diagnostics::INVALID_IMPORT_PATH, message.to_string()));
                self.imports_complete = false;
                continue;
            };
            let (path, imported_file) = match packages::resolve(packages, written) {
                Ok(resolved) => resolved,
                Err(reason) => {
                    match reason {
                        InvalidImport::FileName(path) => {
                            self.bad_names.push((path, Some(import.span)));
                        }
                        InvalidImport::Path(message, meant) => {
                            let diagnostic = error(diagnostics::INVALID_IMPORT_PATH, message);
                            self.diagnostics.push(guess(diagnostic, meant));
                        }
                    }
                    self.imports_complete = false;
                    continue;
                }
            };
            if !imported_file.is_file() && !open_files.contains_key(&imported_file) {
                let message = format!("module not found: {}", path_text(&imported_file));
                let diagnostic = error(diagnostics::MODULE_NOT_FOUND, message);
                let meant = nearest_module(&imported_file, &path, &self.path, open_files);
                self.diagnostics.push(guess(diagnostic, meant));
                self.imports_complete = false;
                continue;
            }
            let alias = match import.alias {
                Some(alias) => alias.text(&file),
                None => packages::module_name(&path),
            };
            if let Some(previous) = aliases.get(alias) {
                if *previous != path {
                    let message = "import alias already in use".to_string();
                    self.diagnostics
                        .push(error(diagnostics::ALIAS_IN_USE, message));
                    self.imports_complete = false;
                }
                continue;
            }
            aliases.insert(alias.to_string(), path.clone());
            // The import keeps the name; a declaration of it is the error.
            if let Some(&declared) = self.names.declarations.get(alias) {
                let again = self.declarations.entry(declared).name.span;
                let diagnostic = Diagnostic::redeclared(&file, alias, "module", again, import.span);
                self.diagnostics.push(diagnostic);
            }
            if path == PRELUDE_PATH {
                self.diagnostics.push(
                    Diagnostic::new(
                        diagnostics::REDUNDANT_PRELUDE_IMPORT,
                        format!("`{written}` is imported automatically"),
                    )
                    .label(&file, import.span, "remove this import")
                    .note("global symbols are always in scope without an import"),
                );
            }
            let name = alias.into();
            self.imports
                .push((ImportKind::Declared { index, name }, path));
        }
        // Even next to a written import of it, so every module but the
        // prelude finds its prelude among its imports.
        if with_prelude && self.path != PRELUDE_PATH {
            self.imports
                .push((ImportKind::Prelude, PRELUDE_PATH.to_string()));
        }
    }
}
/// The stamp of `file` on disk, or `None` while its modified time is less
/// than `SETTLED` old.
fn stamp_of(file: &Path) -> Option<FileStamp> {
    let metadata = std::fs::metadata(file).ok()?;
    let modified = metadata.modified().ok()?;
    let age = SystemTime::now().duration_since(modified).ok()?;
    (age >= SETTLED).then_some(FileStamp {
        modified,
        size: metadata.len(),
    })
}

/// The import path of the module nearest to the missing `imported_file`,
/// imported as `path` from the module `importer`: a module in the same
/// folder, on disk or open in an editor, other than `importer`, which would
/// import itself.
fn nearest_module(
    imported_file: &Path,
    path: &str,
    importer: &str,
    open_files: &HashMap<PathBuf, impl AsRef<str>>,
) -> Option<String> {
    let folder = imported_file.parent()?;
    let written_name = imported_file.file_stem()?.to_str()?;
    let folder_path = &path[..path.rfind(['/', ':'])? + 1];
    let on_disk = std::fs::read_dir(folder).into_iter().flatten().flatten();
    let open = open_files
        .keys()
        .filter(|open| open.parent() == Some(folder));
    let mut names: Vec<String> = on_disk
        .map(|entry| entry.file_name())
        .chain(open.filter_map(|open| open.file_name()).map(OsString::from))
        .filter_map(|name| {
            #[cfg(windows)]
            if crate::reserved_device(&name) {
                return None;
            }
            let name = name.into_string().ok()?;
            let stem = name.strip_suffix(packages::SOURCE_EXTENSION)?;
            (!packages::dotted_name(stem)).then(|| stem.to_string())
        })
        .filter(|name| format!("{folder_path}{name}") != importer)
        .collect();
    names.sort();
    names.dedup(); // an open file is on disk too
    let candidates = names.iter().map(|name| (name.as_str(), 0));
    let nearest = nearest_name(written_name, candidates)?;
    Some(format!("{folder_path}{nearest}"))
}
