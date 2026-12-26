//! Packages: names mapped to the folders holding their source files, and the
//! import paths of the files in them.

use std::collections::HashMap;
use std::path::Path;
use std::path::PathBuf;

use diagnostics::Diagnostic;
use diagnostics::suggest::nearest_name;

pub(crate) const SOURCE_EXTENSION: &str = ".peep";

/// Whether `file` is a Peeper source file, by its name.
pub(crate) fn is_source_file(file: &Path) -> bool {
    file.to_string_lossy().ends_with(SOURCE_EXTENSION)
}

/// The default name of `app:utils/file` is `file`.
pub(crate) fn module_name(path: &str) -> &str {
    &path[path.rfind(['/', ':']).map_or(0, |i| i + 1)..]
}

pub(crate) fn dotted_name(path: &str) -> bool {
    module_name(path).contains('.')
}

pub(crate) fn file_name_error(path: &str) -> Diagnostic {
    let stem = module_name(path);
    let file = format!("{stem}{SOURCE_EXTENSION}");
    let message = format!("file name `{file}` cannot contain dots before `{SOURCE_EXTENSION}`");
    let name = stem.replace('.', "_");
    let help = format!("use `_` instead, for example `{name}{SOURCE_EXTENSION}`");
    Diagnostic::new(diagnostics::INVALID_IMPORT_PATH, message).help(help, Vec::new())
}

/// The import path of the source file at `file`: its package and its path in
/// that package's folder, without the extension. A file in no package's folder
/// has only its file name for a path, and the second value is false.
pub(crate) fn import_path_of(packages: &HashMap<String, PathBuf>, file: &Path) -> (String, bool) {
    for (name, dir) in packages {
        if let Ok(relative) = file.strip_prefix(dir) {
            let parts: Vec<_> = relative
                .components()
                .map(|part| part.as_os_str().to_string_lossy())
                .collect();
            let path = parts.join("/");
            let path = path.strip_suffix(SOURCE_EXTENSION).unwrap_or(&path);
            return (format!("{name}:{path}"), true);
        }
    }
    let base = file.file_name().unwrap_or_default().to_string_lossy();
    let base = base.strip_suffix(SOURCE_EXTENSION).unwrap_or(&base);
    (base.to_string(), false)
}

#[derive(Debug)]
pub(crate) enum InvalidImport {
    FileName(String),             // module path, shared with the file when it is open
    Path(String, Option<String>), // message and possible correction
}

/// Checks an import path as written, "package:path/in/package", and returns
/// its canonical form and the file it names. The file is not checked to exist.
pub(crate) fn resolve(
    packages: &HashMap<String, PathBuf>,
    path: &str,
) -> Result<(String, PathBuf), InvalidImport> {
    let Some((name, written)) = path.split_once(':') else {
        let message = "import path needs a package, such as `myapp:utils/file`";
        return Err(InvalidImport::Path(message.to_string(), None));
    };
    let rest = if let Some(stem) = written.strip_suffix(SOURCE_EXTENSION) {
        if dotted_name(stem) {
            return Err(InvalidImport::FileName(format!("{name}:{stem}")));
        }
        stem
    } else {
        let last = module_name(written);
        if let Some(dot) = last.rfind('.') {
            let message = format!("invalid import extension {:?}", &last[dot..]);
            return Err(InvalidImport::Path(message, None));
        }
        written
    };
    // `\` and `:` would let Windows read a part as a folder or a drive of its
    // own, outside the package's folder.
    if rest
        .split('/')
        .any(|part| part.is_empty() || part == "." || part == ".." || part.contains(['\\', ':']))
    {
        let message = "import path parts cannot be empty, `.` or `..`, or hold `\\` or `:`";
        return Err(InvalidImport::Path(message.to_string(), None));
    }
    if !packages.contains_key(name) {
        let known = packages.keys().map(|known| (known.as_str(), 0));
        let meant = nearest_name(name, known).map(|known| format!("{known}:{written}"));
        let message = format!("unknown package `{name}`");
        return Err(InvalidImport::Path(message, meant));
    }
    let path = format!("{name}:{rest}");
    let file = file_of(packages, &path).expect("the package is known");
    Ok((path, file))
}

/// The file of the module at `path`, a canonical import path as `resolve`
/// gives it; none when its package is unknown.
pub(crate) fn file_of(packages: &HashMap<String, PathBuf>, path: &str) -> Option<PathBuf> {
    let (name, rest) = path.split_once(':')?;
    let folder = packages.get(name)?;
    Some(folder.join(format!("{rest}{SOURCE_EXTENSION}")))
}
