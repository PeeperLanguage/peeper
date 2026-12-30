//! Applying the fixes that diagnostics suggest without asking the programmer:
//! which of them can go in together, and writing them into the files.

use source::{Origin, Owner, SourceMap, Span};
use std::collections::BTreeMap;
use std::io::Write;
use std::path::Path;

use crate::{Diagnostic, NoteKind};

/// Confidence belongs to a whole correction, even when it changes several spans.
#[derive(Clone, Copy, Debug)]
pub enum Confidence {
    /// Use when the intended edit is clear, like adding a missing `;`.
    /// `peeper fix` and the editor's Fix All can apply it without asking.
    Automatic,
    Manual,
    /// Only a successful check of the edited body can make this automatic.
    Verify,
}

/// Replaces a place in the source with new text: an empty span inserts,
/// empty text removes.
#[derive(Clone, Debug)]
pub struct Fix {
    pub at: Origin,
    pub new_text: String,
}

impl Fix {
    pub fn insert(owner: impl Into<Owner>, offset: u32, text: impl Into<String>) -> Fix {
        Fix {
            at: Origin {
                owner: owner.into(),
                span: Span::at(offset as usize),
            },
            new_text: text.into(),
        }
    }
}

/// The fixes to apply for `all`. Only the first edit of each help line
/// carries its text, so it can be reported once after sorting the edits.
/// Take a diagnostic's first help line with fixes when it is sure. Leave
/// guesses and alternatives to the programmer. Skip the whole line if any
/// edit lies outside `root` or overlaps a fix taken before it.
pub fn chosen<'d>(
    all: impl IntoIterator<Item = &'d Diagnostic>,
    root: &Path,
    map: &SourceMap,
) -> Vec<(&'d Fix, Option<&'d str>)> {
    let mut chosen = Vec::new();
    let mut take = selection(root, map);
    for diagnostic in all {
        let Some(index) = first_edit(diagnostic) else {
            continue;
        };
        let help = &diagnostic.notes[index];
        if help.has_sure_fix() && take(help.fixes()) {
            let mut text = Some(help.text.as_str());
            for fix in help.fixes() {
                chosen.push((fix, text.take()));
            }
        }
    }
    chosen
}

/// Check compatible candidates together. Only promote the report's copies,
/// since an edit to a different function can change which borrows are live.
pub fn verify<F: Fn(&Owner) -> bool>(
    all: &mut [Diagnostic],
    root: &Path,
    map: &SourceMap,
    check: impl FnOnce(&[&Fix]) -> F,
) {
    let mut take = selection(root, map);
    let mut pending = Vec::new();
    let mut edits = Vec::new();
    for diagnostic in all {
        let Some(index) = first_edit(diagnostic) else {
            continue;
        };
        let help = &mut diagnostic.notes[index];
        if matches!(help.kind, NoteKind::Fix(Confidence::Verify)) && take(&help.shown_edits) {
            edits.extend(&help.shown_edits);
            pending.push((&mut help.kind, &help.shown_edits));
        }
    }
    if pending.is_empty() {
        return;
    }
    let passed = check(&edits);
    for (kind, fixes) in pending {
        if fixes.iter().all(|fix| passed(&fix.at.owner)) {
            *kind = NoteKind::Fix(Confidence::Automatic);
        }
    }
}

fn first_edit(diagnostic: &Diagnostic) -> Option<usize> {
    diagnostic
        .notes
        .iter()
        .position(|note| !note.fixes().is_empty())
}

fn selection<'a>(root: &'a Path, map: &'a SourceMap) -> impl FnMut(&'a [Fix]) -> bool {
    let mut taken: BTreeMap<&Path, BTreeMap<u32, u32>> = BTreeMap::new();
    move |fixes| {
        let fits = fixes.iter().all(|fix| {
            let (file, span) = map.locate(&fix.at);
            if !file.disk_path().starts_with(root) {
                return false;
            }
            let Some(spans) = taken.get(file.disk_path()) else {
                return true;
            };
            // Taken spans are disjoint, so only the neighbors can overlap.
            let before = spans.range(..span.start).next_back();
            let after = spans.range(span.start..).next();
            before.is_none_or(|(_, &end)| end <= span.start)
                && after.is_none_or(|(&start, _)| start != span.start && span.end <= start)
        });
        if !fits {
            return false;
        }
        for fix in fixes {
            let (file, span) = map.locate(&fix.at);
            taken
                .entry(file.disk_path())
                .or_default()
                .insert(span.start, span.end);
        }
        true
    }
}

/// Apply edits in descending offset order. Even a two-part fix uses original offsets.
pub fn edited<'a>(text: &str, edits: impl Iterator<Item = (Span, &'a str)>) -> String {
    let mut text = text.to_owned();
    for (span, replacement) in edits {
        text.replace_range(span.range(), replacement);
    }
    text
}

/// Applies the chosen edits from the end of each file so earlier spans
/// stay valid. Lists each help line at its first edit in source order.
pub fn write(
    chosen: &[(&Fix, Option<&str>)],
    map: &SourceMap,
    out: &mut impl Write,
) -> std::io::Result<()> {
    let mut fixes: Vec<_> = (chosen.iter())
        .map(|&(fix, help)| {
            let (file, span) = map.locate(&fix.at);
            (file, span, fix, help)
        })
        .collect();
    fixes.sort_by(|(a, a_span, ..), (b, b_span, ..)| {
        let by_file = a.disk_path().cmp(b.disk_path());
        by_file.then(b_span.start.cmp(&a_span.start))
    });
    for in_file in fixes.chunk_by(|(a, ..), (b, ..)| a.disk_path() == b.disk_path()) {
        let file = in_file[0].0;
        let text = edited(
            &file.text,
            in_file
                .iter()
                .map(|&(_, span, fix, _)| (span, fix.new_text.as_str())),
        );
        let path = source::path_text(file.disk_path());
        replace_file(file.disk_path(), &text)
            .map_err(|error| std::io::Error::new(error.kind(), format!("{path}: {error}")))?;
        for (_, span, _, help) in in_file.iter().rev() {
            let Some(help) = help else { continue };
            let (line, column) = file.position(span.start as usize);
            writeln!(out, "fixed {path}:{line}:{column}: {help}")?;
        }
    }
    Ok(())
}

/// Replaces the text of the file `path` (the file a symlink names, not the
/// link) with `text`, keeping its permissions. `text` is written whole to a
/// sibling first, so a failed write leaves the original untouched.
fn replace_file(path: &Path, text: &str) -> std::io::Result<()> {
    let path = std::fs::canonicalize(path)?;
    let mut name = path.file_name().unwrap_or_default().to_os_string();
    name.push(format!(".fix{}", std::process::id()));
    let temporary = path.with_file_name(name);
    // Cleanup must never remove a file that was already there.
    let mut file = std::fs::File::create_new(&temporary)?;
    let written = file
        .write_all(text.as_bytes())
        .and_then(|()| file.set_permissions(std::fs::metadata(&path)?.permissions()));
    drop(file);
    let written = written.and_then(|()| std::fs::rename(&temporary, &path));
    if written.is_err() {
        _ = std::fs::remove_file(&temporary);
    }
    written
}

#[cfg(test)]
mod tests {
    use std::path::Path;
    use std::sync::Arc;

    use source::{Origin, Owner, SourceFile, SourceMap, Span};

    use super::Confidence;
    use super::Fix;
    use crate::Diagnostic;
    use crate::UNDEFINED_NAME;

    /// Only a diagnostic's first help line is applied, and a help line is
    /// dropped whole when it is a guess, overlaps a fix already taken or
    /// reaches outside the project.
    #[test]
    fn chooses_fixes() {
        let file = Arc::new(SourceFile::new("/app/main.peep", "let a = cout"));
        let other = Arc::new(SourceFile::new("/app/other.peep", "let b = cout"));
        let library = Arc::new(SourceFile::new("/libs/core/x.peep", "x"));
        let fix = |file: &Arc<SourceFile>, start: usize, end: usize| Fix {
            at: Origin {
                owner: Owner::File(file.clone()),
                span: Span::new(start, end),
            },
            new_text: String::new(),
        };
        let code = UNDEFINED_NAME;
        let all = [
            Diagnostic::new(code, "")
                .fix("first", vec![fix(&file, 8, 12)], Confidence::Automatic)
                .fix("alternative", vec![fix(&file, 0, 3)], Confidence::Automatic),
            Diagnostic::new(code, "").fix(
                "overlaps",
                vec![fix(&file, 4, 5), fix(&file, 10, 10)],
                Confidence::Automatic,
            ),
            Diagnostic::new(code, "").fix(
                "same start",
                vec![fix(&file, 8, 8)],
                Confidence::Automatic,
            ),
            Diagnostic::new(code, "").fix(
                "library",
                vec![fix(&file, 0, 0), fix(&library, 0, 1)],
                Confidence::Automatic,
            ),
            Diagnostic::new(code, "").fix("a guess", vec![fix(&file, 0, 0)], Confidence::Manual),
            Diagnostic::new(code, "").fix("after", vec![fix(&file, 12, 12)], Confidence::Automatic),
            Diagnostic::new(code, "").fix(
                "same insertion",
                vec![fix(&file, 12, 12)],
                Confidence::Automatic,
            ),
            Diagnostic::new(code, "").fix("before", vec![fix(&file, 0, 4)], Confidence::Automatic),
            Diagnostic::new(code, "").fix(
                "crosses right",
                vec![fix(&file, 6, 9)],
                Confidence::Automatic,
            ),
            Diagnostic::new(code, "").fix(
                "crosses left",
                vec![fix(&file, 3, 5)],
                Confidence::Automatic,
            ),
            // The rejected "overlaps" pair must leave 4..5 free.
            Diagnostic::new(code, "").fix("between", vec![fix(&file, 4, 8)], Confidence::Automatic),
            Diagnostic::new(code, "").fix(
                "other file",
                vec![fix(&other, 8, 12), fix(&other, 4, 8)],
                Confidence::Automatic,
            ),
        ];
        let chosen = super::chosen(&all, Path::new("/app"), &SourceMap::new(Vec::new()));
        let helps: Vec<_> = chosen.iter().map(|&(_, help)| help).collect();
        assert_eq!(
            helps,
            [
                Some("first"),
                Some("after"),
                Some("before"),
                Some("between"),
                Some("other file"),
                None,
            ]
        );
    }

    /// A replaced file keeps its permissions and leaves no sibling behind; a
    /// file that is not there is an error and gets no new file.
    #[test]
    fn replaces_whole_file() {
        let folder = std::env::temp_dir().join(format!("peeper-fix-{}", std::process::id()));
        std::fs::create_dir(&folder).unwrap();
        let file = folder.join("a.peep");
        std::fs::write(&file, "old").unwrap();
        super::replace_file(&file, "new text").unwrap();
        assert_eq!(std::fs::read_to_string(&file).unwrap(), "new text");
        assert_eq!(std::fs::read_dir(&folder).unwrap().count(), 1);
        let sibling = folder.join(format!("a.peep.fix{}", std::process::id()));
        std::fs::write(&sibling, "keep").unwrap();
        let error = super::replace_file(&file, "another edit").unwrap_err();
        assert_eq!(error.kind(), std::io::ErrorKind::AlreadyExists);
        assert_eq!(std::fs::read_to_string(&sibling).unwrap(), "keep");
        assert_eq!(std::fs::read_to_string(&file).unwrap(), "new text");
        std::fs::remove_file(sibling).unwrap();
        let missing = folder.join("b.peep");
        assert!(super::replace_file(&missing, "x").is_err());
        assert_eq!(std::fs::read_dir(&folder).unwrap().count(), 1);
        std::fs::remove_dir_all(&folder).unwrap();
    }
}
