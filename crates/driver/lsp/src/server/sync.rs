//! Keeping the open files current, checking their programs and
//! publishing the diagnostics.

use std::collections::HashMap;
use std::path::Path;
use std::path::PathBuf;
use std::time::Instant;

use compile::Report;
use diagnostics::fix;
use lsp_server::Message;
use lsp_server::Notification;
use lsp_server::Request;
use lsp_server::RequestId;
use lsp_types::CodeAction;
use lsp_types::CodeActionKind;
use lsp_types::DidChangeTextDocumentParams;
use lsp_types::DidCloseTextDocumentParams;
use lsp_types::DidOpenTextDocumentParams;
use lsp_types::DidSaveTextDocumentParams;
use lsp_types::PublishDiagnosticsParams;
use lsp_types::Url;

use crate::BoxError;
use crate::DEBOUNCE;
use crate::HeldText;
use crate::checked::Published;
use crate::convert;
use crate::convert::file_diagnostics;
use crate::server::Server;
use crate::server::file_path;
impl Server {
    /// Keeps the open files' text current and checks the program of the file
    /// the notification is about: at once for an opened, saved or closed file
    /// (a closed file's text is the disk's again), after `DEBOUNCE` for a
    /// changed one. A save verifies the closed files on disk. Other
    /// notifications, and documents that are not local files, are ignored.
    pub(crate) fn apply_notification(
        &mut self,
        notification: Notification,
    ) -> Result<(), BoxError> {
        let Notification { method, params } = notification;
        let (file, verify_disk) = match method.as_str() {
            "textDocument/didOpen" => {
                let params: DidOpenTextDocumentParams = serde_json::from_value(params)?;
                let file = file_path(&params.text_document.uri);
                if let Some(file) = &file {
                    let open = HeldText {
                        text: params.text_document.text,
                        version: Some(params.text_document.version),
                    };
                    self.texts.insert(file.clone(), open);
                }
                (file, false)
            }
            "textDocument/didChange" => {
                let mut params: DidChangeTextDocumentParams = serde_json::from_value(params)?;
                if let Some(file) = file_path(&params.text_document.uri) {
                    // Full sync: each change holds the whole text; the last wins.
                    if let Some(change) = params.content_changes.pop() {
                        let open = HeldText {
                            text: change.text,
                            version: Some(params.text_document.version),
                        };
                        self.texts.insert(file.clone(), open);
                    }
                    self.pending.insert(file);
                    self.deadline = Some(Instant::now() + DEBOUNCE);
                }
                return Ok(());
            }
            "textDocument/didSave" => {
                let params: DidSaveTextDocumentParams = serde_json::from_value(params)?;
                (file_path(&params.text_document.uri), true)
            }
            "textDocument/didClose" => {
                let params: DidCloseTextDocumentParams = serde_json::from_value(params)?;
                let file = file_path(&params.text_document.uri);
                if let Some(file) = &file {
                    self.texts.remove(file);
                }
                (file, false)
            }
            _ => (None, false),
        };
        let Some(file) = file else {
            return Ok(());
        };
        // Other pending files of its programs are still checked once more.
        self.pending.remove(&file);
        let projects = self.projects_holding(&file);
        if projects.is_empty()
            && let Some(gone) = self.checked.remove(&file)
        {
            self.publish(&Report::default(), gone.published, &file, &file);
        }
        for (key, project) in projects {
            self.check(key, project, &file, verify_disk);
        }
        Ok(())
    }

    /// Checks the program of each pending file, once per program, then
    /// tells the editor to ask for semantic tokens again, which waited for
    /// this compile (`answer_semantic_tokens`).
    pub fn check_pending(&mut self) -> Vec<Message> {
        self.deadline = None;
        let mut programs = HashMap::new();
        for file in std::mem::take(&mut self.pending) {
            for (key, project) in self.projects_holding(&file) {
                programs.entry(key).or_insert((project, file.clone()));
            }
        }
        for (key, (project, file)) in programs {
            self.check(key, project, &file, false);
        }
        if self.refreshes_tokens {
            self.sent_requests += 1;
            let method = "workspace/semanticTokens/refresh".to_string();
            let refresh = Request::new(RequestId::from(self.sent_requests), method, ());
            self.outgoing.push(Message::Request(refresh));
        }
        std::mem::take(&mut self.outgoing)
    }

    /// The projects to check after `file` changed: its own (`project_of`)
    /// and each one whose latest load holds it, including through a bundled
    /// library; once each, with its key, or why its project file gives none.
    pub(super) fn projects_holding(
        &self,
        file: &Path,
    ) -> Vec<(PathBuf, Result<project::Project, diagnostics::Diagnostic>)> {
        let holding = (self.checked.iter())
            .filter(|(_, checked)| {
                checked
                    .program
                    .as_ref()
                    .is_some_and(|program| program.module_of(file).is_some())
            })
            .map(|(key, _)| key.as_path());
        let mut projects: Vec<_> = std::iter::once(file)
            .chain(holding)
            .filter_map(|file| self.project_of(file))
            .collect();
        projects.sort_unstable_by(|(key, _), (other, _)| key.cmp(other));
        projects.dedup_by(|(key, _), (other, _)| key == other);
        projects
    }

    /// The project `file` belongs to, with the key its last check is kept
    /// by: the nearest folder above `file` holding peeper.toml, open or on
    /// disk, or else the file alone, while it is open or on disk. An open
    /// peeper.toml is read as typed, as an open source file is. The key
    /// stays when `build` changes, and `file` may be a key. The project is
    /// its project file's diagnostic when that file gives none
    /// (`project::project_in`). `None` when the file is gone.
    fn project_of(
        &self,
        file: &Path,
    ) -> Option<(PathBuf, Result<project::Project, diagnostics::Diagnostic>)> {
        let manifest_of = |folder: &Path| folder.join(project::manifest::FILE_NAME);
        let held = |path: &Path| self.texts.get(path);
        let folder = (file.ancestors()).find(|folder| {
            let manifest = manifest_of(folder);
            held(&manifest).is_some() || manifest.is_file()
        });
        let Some(folder) = folder else {
            if held(file).is_none() && !file.is_file() {
                return None; // a closed file that is gone: there is nothing to check
            }
            let project = project::lone_file(file.to_path_buf(), self.packages.clone());
            return Some((file.to_path_buf(), Ok(project)));
        };
        let manifest = manifest_of(folder);
        let read = match held(&manifest) {
            Some(open) => project::manifest::parse(&open.text, &manifest),
            None => project::manifest::read(folder),
        };
        let project = project::project_in(folder.to_path_buf(), read, self.packages.clone());
        Some((folder.to_path_buf(), project))
    }

    /// Checks the program of `project`, after a change to `file`, and
    /// publishes the diagnostics of its files, and an empty list for each file
    /// that had some last time and has none now. The check is kept by `key`
    /// (`project_of`). When the project file gives no project, that is its
    /// one diagnostic, and there is no current load for editor requests.
    fn check(
        &mut self,
        key: PathBuf,
        project: Result<project::Project, diagnostics::Diagnostic>,
        file: &Path,
        verify_disk: bool,
    ) {
        let mut checked = self.checked.remove(&key).unwrap_or_default();
        let project = match project {
            Ok(project) => project,
            Err(problem) => {
                let mut empty = crate::checked::Checked::default();
                let manifest = key.join(project::manifest::FILE_NAME);
                let report = Report::project_error(problem);
                empty.published = self.publish(&report, checked.published, &manifest, &key);
                self.checked.insert(key, empty);
                return;
            }
        };
        let load = match (&checked.program, verify_disk) {
            (None, _) => project::Load::Fresh,
            (Some(previous), true) => project::Load::VerifyDisk(previous),
            (Some(previous), false) => project::Load::Reuse(previous),
        };
        let program = project::load(&project, &self.texts, load);
        // A program that cannot be checked keeps the last compile for the next.
        if program.checkable {
            let previous = std::mem::take(&mut checked.results);
            // shortcut: the editor checks for the server's target, so a
            // `usize` constant that fits it but not a `-target i686-linux`
            // build is reported only by that build; check for a project's
            // target when a project can name one.
            checked.results = compile::run(&program, self.target, previous, false, None);
        }
        let report = compile::reported(&program, &checked.results);
        checked.published = self.publish(&report, checked.published, file, &project.root);
        checked.program = Some(program);
        self.checked.insert(key, checked);
    }

    /// Publishes the report by file and clears files that had diagnostics
    /// last time but have none now. A diagnostic without a location is
    /// shown at the start of `changed`, the file that changed. Keeps the actions
    /// for each file still showing diagnostics. `source.fixAll` uses the same
    /// selection as `peeper fix` for the project at `root`.
    fn publish(
        &mut self,
        report: &Report,
        published: HashMap<PathBuf, Published>,
        changed: &Path,
        root: &Path,
    ) -> HashMap<PathBuf, Published> {
        let mut by_file: HashMap<PathBuf, Vec<&diagnostics::Diagnostic>> = HashMap::new();
        for diagnostic in &report.diagnostics {
            let place = diagnostic.labels.first().map_or_else(
                || changed.to_path_buf(),
                |label| PathBuf::from(&report.sources.locate(&label.at).0.path),
            );
            by_file.entry(place).or_default().push(diagnostic);
        }
        for file in published.into_keys() {
            by_file.entry(file).or_default();
        }
        let mut shown = HashMap::new();
        for (file, in_file) in by_file {
            let Ok(uri) = Url::from_file_path(&file) else {
                continue; // not an absolute path
            };
            let mut quick_fixes = HashMap::new();
            let entries = in_file.iter().map(|&diagnostic| {
                let fixes = convert::quick_fixes(
                    diagnostic,
                    &report.sources,
                    &self.texts,
                    self.versioned_edits,
                );
                let fix_id = (!fixes.is_empty()).then(|| {
                    self.last_fix_id += 1;
                    quick_fixes.insert(self.last_fix_id, fixes);
                    self.last_fix_id
                });
                (diagnostic, fix_id)
            });
            let diagnostics = file_diagnostics(&uri, &report.sources, entries);
            let params = PublishDiagnosticsParams {
                uri,
                diagnostics,
                version: None,
            };
            let notification =
                Notification::new("textDocument/publishDiagnostics".to_string(), params);
            self.outgoing.push(Message::Notification(notification));
            if in_file.is_empty() {
                continue;
            }
            let chosen = fix::chosen(in_file, root, &report.sources);
            let fixes = chosen.into_iter().map(|(fix, _)| fix);
            let fix_all =
                convert::fix_edits(fixes, &report.sources, &self.texts, self.versioned_edits).map(
                    |edit| CodeAction {
                        title: "Apply all sure fixes".to_string(),
                        kind: Some(CodeActionKind::SOURCE_FIX_ALL),
                        edit: Some(edit),
                        ..CodeAction::default()
                    },
                );
            shown.insert(
                file,
                Published {
                    quick_fixes,
                    fix_all,
                },
            );
        }
        shown
    }
}
