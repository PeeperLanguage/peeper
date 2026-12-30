//! What a `peeper` command does: load the program, check and compile it,
//! apply the fixes asked for, print its diagnostics, write the dumps asked
//! for, and build or run it.

use std::collections::HashMap;
use std::ffi::OsString;
use std::io::Write;
use std::path::{Path, PathBuf};

use compile::Report;
use diagnostics::Diagnostic;
use diagnostics::fix;
use diagnostics::printer;
use eval::interpreter::program::Stream;
use llvm::BuildMode;
use machine::Machine;

use crate::dump::{Dump, Dumps};

/// What a command does with the program it loads.
pub enum Goal {
    /// Write the `dumps`, the LLVM IR one of a build in `mode`; with
    /// `apply_fixes`, write the fixes the diagnostics suggest to the
    /// project's files, list them, and check again to report what is left.
    Check {
        dumps: Vec<Dump>,
        apply_fixes: bool,
        mode: BuildMode,
    },
    /// Link the program, built in `mode`, into `output`: by default the
    /// program's name, in the current folder.
    Build {
        output: Option<PathBuf>,
        mode: BuildMode,
    },
    /// Link it, built in `mode`, to a temporary file and run it with
    /// `arguments`.
    Run {
        arguments: Vec<OsString>,
        mode: BuildMode,
    },
    /// Run it on the interpreter, with no backend or linker.
    Interpret,
}

/// Where a `peeper` command runs: the program it is given, the machine it
/// is built for, the installation it uses and where it prints. What it does
/// there is a `Goal`.
pub struct Command<W: Write> {
    pub path: PathBuf,            // the project folder or file
    pub target: &'static Machine, // what it is checked and built for (`-target`)
    pub installation: PathBuf, // the bundled libraries, runtime and toolchain (`installation_dir`)
    pub out: W,                // where diagnostics and messages are printed
    pub colored: bool,         // whether diagnostics are printed in color
}

impl<W: Write> Command<W> {
    /// Loads the program at `path` and does what `goal` asks. The result is
    /// the exit code: 1 when there are errors, else 0, or the program's own
    /// when it ran. A folder must hold peeper.toml; its program starts at
    /// src/main.peep, and a library, which only `check` takes, is each file
    /// of src. A file is checked on its own, with no project and no imports.
    pub fn execute(&mut self, goal: &Goal) -> u8 {
        // Find the project: a folder's peeper.toml, or a single file.
        let project = match project::find(
            &self.path,
            &self.installation.join(project::LIBRARIES_FOLDER),
        ) {
            Ok(Ok(project)) => project,
            Ok(Err(problem)) => {
                self.print(&Report::project_error(problem));
                return 1;
            }
            Err(error) => {
                _ = writeln!(self.out, "{error}");
                return 1;
            }
        };
        if project.entry.is_none() && !matches!(goal, Goal::Check { .. }) {
            let message = project::manifest::library_has_no_main(&project.name);
            _ = writeln!(self.out, "peeper: {message}");
            return 1;
        }
        // Read and parse every module, following imports. No editor has
        // unsaved text here, so every file is read from disk.
        let program = project::load(
            &project,
            &HashMap::<PathBuf, String>::new(),
            project::Load::Fresh,
        );
        match goal {
            Goal::Check {
                dumps,
                apply_fixes,
                mode,
            } => self.execute_check(&project, &program, dumps, *apply_fixes, *mode),
            Goal::Build { output, mode } => {
                self.execute_build(&project, &program, output.as_deref(), *mode)
            }
            Goal::Run { arguments, mode } => self.execute_run(&program, arguments, *mode),
            Goal::Interpret => self.execute_interpret(&program),
        }
    }

    /// `check`: reports the program's errors and writes the `dumps`, the
    /// LLVM IR one of a build in `mode`. With `apply_fixes`, it writes the
    /// suggested fixes first, then checks again to report only what is left.
    fn execute_check(
        &mut self,
        project: &project::Project,
        program: &model::program::Program,
        dumps: &[Dump],
        apply_fixes: bool,
        mode: BuildMode,
    ) -> u8 {
        let (report, ll, dumped) = compile(program, dumps, mode, self.target, false);
        // Dumps are written only for a program without errors.
        if !report.diagnostics.iter().any(Diagnostic::is_error)
            && let Err(error) =
                dumped.write(&project.root.join("build/debug/dumps"), &ll, &mut self.out)
        {
            _ = writeln!(self.out, "peeper: cannot write a dump: {error}");
            return 1;
        }
        if apply_fixes {
            let fixes = fix::chosen(&report.diagnostics, &project.root, &report.sources);
            if !fixes.is_empty() {
                if let Err(error) = fix::write(&fixes, &report.sources, &mut self.out) {
                    _ = writeln!(self.out, "peeper: cannot write a fix: {error}");
                    return 1;
                }
                let again = Goal::Check {
                    dumps: dumps.to_vec(),
                    apply_fixes: false,
                    mode,
                };
                return self.execute(&again);
            }
        }
        u8::from(!self.print(&report))
    }

    /// `build`: links the program, built in `mode`, into `output`, by default
    /// the program's name in the current folder.
    fn execute_build(
        &mut self,
        project: &project::Project,
        program: &model::program::Program,
        output: Option<&Path>,
        mode: BuildMode,
    ) -> u8 {
        let (report, ll, _) = compile(program, &[], mode, self.target, true);
        if !self.print(&report) {
            return 1;
        }
        let output = output.map_or_else(|| default_output(project, self.target), Path::to_path_buf);
        if let Some(entry) = &project.entry
            && let Ok(destination) = output.canonicalize()
            && entry.canonicalize().is_ok_and(|path| path == destination)
        {
            _ = writeln!(
                self.out,
                "peeper: {} would overwrite the entry file; use -o to choose another output",
                output.display()
            );
            return 1;
        }
        if !self.link(&ll, mode, &output) {
            return 1;
        }
        _ = writeln!(self.out, "Built {}", output.display());
        0
    }

    /// `run`: links the program, built in `mode`, to a temporary file, runs
    /// it with `arguments` and removes it; gives the program's exit code.
    fn execute_run(
        &mut self,
        program: &model::program::Program,
        arguments: &[OsString],
        mode: BuildMode,
    ) -> u8 {
        let (report, ll, _) = compile(program, &[], mode, self.target, true);
        if !self.print(&report) {
            return 1;
        }
        let run_dir = match RunDirectory::create() {
            Ok(dir) => dir,
            Err(error) => {
                let _ = writeln!(
                    self.out,
                    "peeper: cannot create temporary run directory: {error}"
                );
                return 1;
            }
        };
        let output = run_dir
            .path
            .join(format!("peeper-run{}", self.target.executable_suffix()));
        let run_dir = match run_dir.link_or_close(&output, |output| self.link(&ll, mode, output)) {
            Ok(Some(dir)) => dir,
            Ok(None) => return 1,
            Err(error) => {
                _ = writeln!(self.out, "{error}");
                return 1;
            }
        };

        run_dir.run(&output, arguments, &mut self.out)
    }

    /// `run -interpret`: runs the program on the interpreter, then prints what
    /// it wrote; gives the program's exit code.
    fn execute_interpret(&mut self, program: &model::program::Program) -> u8 {
        let (results, ran) = compile::interpret(program, self.target);
        if !self.print(&compile::reported(program, &results)) {
            return 1;
        }
        let ran = ran.expect("a program with no errors starts");
        // shortcut: output comes only when the run ends, as `Outcome` holds it;
        // the interpreter should write as it goes if this mode stays.
        print_interpreted(&ran, &mut std::io::stdout(), &mut self.out)
    }

    /// Prints the report with token colors on a terminal. The command can
    /// continue if printing succeeded and there were no errors.
    fn print(&mut self, report: &Report) -> bool {
        let highlight: Option<printer::HighlightsOf> = if self.colored {
            Some(&lexer::highlights)
        } else {
            None
        };
        if let Err(error) = printer::print(
            &mut self.out,
            &report.diagnostics,
            &report.sources,
            highlight,
        ) {
            eprintln!("peeper: cannot write diagnostics: {error}");
            return false;
        }
        !report.diagnostics.iter().any(Diagnostic::is_error)
    }

    /// Links the modules' LLVM text `ll`, built in `mode`, with the runtime
    /// of the command's target into the program `output`; gives whether it
    /// did, a failure reported.
    fn link(&mut self, ll: &[llvm::Module], mode: BuildMode, output: &Path) -> bool {
        if let Err(error) =
            llvm::link::link_executable(ll, mode, self.target, &self.installation, output)
        {
            _ = writeln!(self.out, "peeper: {error}");
            return false;
        }
        true
    }
}

/// Checks and lowers `program` for `target`, gathering the `dumps` of its
/// functions. With `links`, it also needs the entry file's `main`. Returns
/// the report, each module's LLVM text when linking or a dump needs it,
/// and the dumps to write on success.
fn compile<'p>(
    program: &'p model::program::Program,
    dumps: &'p [Dump],
    mode: BuildMode,
    target: &'static Machine,
    links: bool,
) -> (Report, Vec<llvm::Module<'p>>, Dumps<'p>) {
    let mut dumped = Dumps::new(program, dumps);
    let mut dump = |checked: compile::CheckedFunction| dumped.add(&checked);
    let output = if dumps.contains(&Dump::Thir) {
        Some(compile::Output::WithThir(&mut dump))
    } else if dumps.contains(&Dump::Mir) {
        Some(compile::Output::Mir(&mut dump))
    } else {
        None
    };
    let (ll, results) = if links || dumps.contains(&Dump::Ll) {
        peeper::write_program(program, target, mode, links, output)
    } else {
        let results = compile::run(program, target, compile::Results::default(), false, output);
        (Vec::new(), results)
    };
    (compile::reported(program, &results), ll, dumped)
}

fn default_output(project: &project::Project, target: &Machine) -> PathBuf {
    // Only a standalone file has its containing directory as the project root.
    let mut name = match project.entry.as_deref() {
        Some(file) if file.parent() == Some(&project.root) => {
            file.file_stem().unwrap_or_default().to_os_string()
        }
        _ => OsString::from(&project.name),
    };
    name.push(target.executable_suffix());
    PathBuf::from(name)
}

fn print_interpreted<'a>(
    ran: &compile::Interpreted,
    stdout: &'a mut dyn Write,
    stderr: &'a mut dyn Write,
) -> u8 {
    for written in &ran.output {
        let (name, writer) = match written.stream {
            Stream::Stdout => ("stdout", &mut *stdout),
            Stream::Stderr => ("stderr", &mut *stderr),
        };
        // Both streams may share a terminal. Preserve the program's output order.
        if let Err(error) = writer
            .write_all(&written.text)
            .and_then(|()| writer.flush())
        {
            if error.kind() != std::io::ErrorKind::BrokenPipe {
                _ = writeln!(stderr, "peeper: cannot write {name}: {error}");
            }
            return 1;
        }
    }
    ran.exit_code
}

/// The exit code a program ended with; one a signal stopped is 128 plus the
/// signal's number, as shells report it.
fn exit_code_of(status: std::process::ExitStatus) -> u8 {
    #[cfg(unix)]
    if let Some(signal) = std::os::unix::process::ExitStatusExt::signal(&status) {
        return (128 + signal) as u8;
    }
    status.code().map_or(1, |code| code as u8)
}

/// The installation peeper runs from: the executable is in <root>/bin, the
/// libraries in <root>/libs, the runtime in <root>/runtime and the LLVM
/// toolchain in <root>/toolchains/native.
/// The error is why it cannot be found, as a full message: with no
/// installation, no program finds its libraries.
pub fn installation_dir() -> Result<PathBuf, String> {
    let exe = std::env::current_exe()
        .map_err(|error| format!("cannot find the peeper executable: {error}"))?;
    let exe = std::fs::canonicalize(&exe).map_err(|error| format!("{}: {error}", exe.display()))?;
    let Some(root) = exe
        .parent()
        .filter(|dir| dir.ends_with("bin"))
        .and_then(Path::parent)
    else {
        return Err(format!(
            "{}: not in a bin folder of an installation",
            exe.display()
        ));
    };
    let libraries = root.join(project::LIBRARIES_FOLDER);
    let metadata = libraries.metadata().map_err(|error| {
        format!(
            "{}: cannot read installation libraries: {error}",
            libraries.display()
        )
    })?;
    if !metadata.is_dir() {
        return Err(format!(
            "{}: expected an installation libraries folder",
            libraries.display()
        ));
    }
    Ok(root.to_path_buf())
}

struct RunDirectory {
    path: PathBuf,
    armed: bool,
}

impl RunDirectory {
    fn create() -> std::io::Result<Self> {
        use std::sync::atomic::AtomicU64;
        static NEXT: AtomicU64 = AtomicU64::new(0);
        Self::create_in(&std::env::temp_dir(), &NEXT)
    }
    fn create_in(parent: &Path, next: &std::sync::atomic::AtomicU64) -> std::io::Result<Self> {
        use std::sync::atomic::Ordering;
        for _ in 0..1024 {
            let path = parent.join(format!(
                "peeper-run-{}-{}",
                std::process::id(),
                next.fetch_add(1, Ordering::Relaxed)
            ));
            let builder = std::fs::DirBuilder::new();
            #[cfg(unix)]
            let mut builder = builder;
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                builder.mode(0o700);
            }
            match builder.create(&path) {
                Ok(()) => return Ok(Self { path, armed: true }),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {}
                Err(error) => return Err(error),
            }
        }
        Err(std::io::Error::new(
            std::io::ErrorKind::AlreadyExists,
            "cannot create a unique run directory",
        ))
    }
    fn link_or_close(
        self,
        output: &Path,
        link: impl FnOnce(&Path) -> bool,
    ) -> Result<Option<Self>, String> {
        if link(output) {
            Ok(Some(self))
        } else {
            self.close()?;
            Ok(None)
        }
    }
    fn run(self, output: &Path, arguments: &[OsString], out: &mut impl Write) -> u8 {
        _ = out.flush();
        let code = match std::process::Command::new(output).args(arguments).status() {
            Ok(status) => exit_code_of(status),
            Err(error) => {
                _ = writeln!(out, "peeper: cannot run the program: {error}");
                1
            }
        };
        if let Err(error) = self.close() {
            _ = writeln!(out, "{error}");
            return 1;
        }
        code
    }
    fn close(mut self) -> Result<(), String> {
        self.armed = false;
        std::fs::remove_dir_all(&self.path).map_err(|error| {
            format!(
                "peeper: cannot remove temporary run directory {}: {error}",
                self.path.display()
            )
        })
    }
}

impl Drop for RunDirectory {
    fn drop(&mut self) {
        if self.armed {
            let _ = std::fs::remove_dir_all(&self.path);
        }
    }
}

#[cfg(test)]
mod tests {
    use std::path::{Path, PathBuf};

    use super::{Command, Goal};
    use llvm::BuildMode;
    use machine::Machine;
    use source::path_text;

    #[test]
    fn interpreted_output_errors_override_program_status() {
        use super::print_interpreted;
        use compile::Interpreted;
        use eval::interpreter::program::{Stream, Written};
        use std::io::{self, ErrorKind, Write};

        struct FailedFlush(ErrorKind);
        impl Write for FailedFlush {
            fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
                Ok(bytes.len())
            }
            fn flush(&mut self) -> io::Result<()> {
                Err(self.0.into())
            }
        }

        let ran = Interpreted {
            output: vec![
                Written {
                    stream: Stream::Stdout,
                    text: b"out".to_vec(),
                },
                Written {
                    stream: Stream::Stderr,
                    text: b"err".to_vec(),
                },
            ],
            exit_code: 7,
        };
        let mut stdout = Vec::new();
        let mut stderr = Vec::new();
        assert_eq!(print_interpreted(&ran, &mut stdout, &mut stderr), 7);
        assert_eq!(stdout, b"out");
        assert_eq!(stderr, b"err");

        let mut short = [0; 2];
        stderr.clear();
        assert_eq!(
            print_interpreted(&ran, &mut short.as_mut_slice(), &mut stderr),
            1
        );
        assert_eq!(&short, b"ou");
        assert!(stderr.starts_with(b"peeper: cannot write stdout:"));
        assert_eq!(
            print_interpreted(&ran, &mut stdout, &mut short.as_mut_slice()),
            1
        );
        assert_eq!(&short, b"er");
        for kind in [ErrorKind::BrokenPipe, ErrorKind::Other] {
            stderr.clear();
            assert_eq!(
                print_interpreted(&ran, &mut FailedFlush(kind), &mut stderr),
                1
            );
            assert_eq!(stderr.is_empty(), kind == ErrorKind::BrokenPipe);
        }
    }

    fn temp_dir(test: &str) -> PathBuf {
        let root = std::env::temp_dir().join(format!("peeper-check-{}-{test}", std::process::id()));
        _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).unwrap();
        root
    }

    fn write(root: &Path, files: &[(&str, &[u8])]) {
        for (name, text) in files {
            let file = root.join(name);
            std::fs::create_dir_all(file.parent().unwrap()).unwrap();
            std::fs::write(file, text).unwrap();
        }
    }

    /// Runs `check` or `fix` on `path` with the libraries of `installation`
    /// and gives the exit code and what was printed.
    fn checked(path: &Path, installation: &Path, apply_fixes: bool) -> (u8, String) {
        let mut command = Command {
            path: path.to_path_buf(),
            target: Machine::host().unwrap(),
            installation: installation.to_path_buf(),
            out: Vec::new(),
            colored: false,
        };
        let check = Goal::Check {
            dumps: Vec::new(),
            apply_fixes,
            mode: BuildMode::Debug,
        };
        let code = command.execute(&check);
        (code, String::from_utf8(command.out).unwrap())
    }

    #[cfg(any(unix, windows))]
    #[test]
    fn fixes_use_native_paths_not_display_names() {
        let root = temp_dir("native-fix");
        let native = root.join(crate::non_unicode_name());
        std::fs::create_dir(&native).unwrap();
        for file in [native.with_extension("peep"), native.join("main.peep")] {
            let other = PathBuf::from(file.to_string_lossy().into_owned());
            assert_ne!(file, other);
            std::fs::create_dir_all(other.parent().unwrap()).unwrap();
            std::fs::write(&other, "keep").unwrap();
            std::fs::write(&file, "fn main() { let a = 1\n}\n").unwrap();
            let (code, out) = checked(&file, Path::new(""), true);
            assert_eq!(std::fs::read_to_string(other).unwrap(), "keep", "{out}");
            assert_eq!(
                std::fs::read_to_string(file).unwrap(),
                "fn main() { let a = 1;\n}\n",
                "{out}"
            );
            assert_eq!(code, 0, "{out}");
        }
    }

    /// `peeper fix` writes the suggested fixes, lists them top down, and
    /// reports only the errors left, which have no fix.
    #[test]
    fn fixes_a_file() {
        let root = temp_dir("fix");
        let text = b"fn main() {\n    let count = 1;\n    let a = cout\n    let b = gone;\n}\n";
        write(&root, &[("app.peep", text)]);
        let file = root.join("app.peep");
        let (code, out) = checked(&file, Path::new(""), true);
        let fixed = std::fs::read_to_string(&file).unwrap();
        assert_eq!(
            fixed,
            "fn main() {\n    let count = 1;\n    let a = cout;\n    let b = gone;\n}\n"
        );
        let first = format!("fixed {}:3:17: ", path_text(&file));
        assert!(out.starts_with(&first), "{out}");
        assert!(out.contains("unknown name `gone`"), "{out}");
        assert_eq!(code, 1, "`gone` has no fix");
    }

    #[test]
    fn fixes_only_checked_reads() {
        let file = temp_dir("fix-loans").join("main.peep");
        let text = "fn safe(r: &mut i32) {
    let held = &mut r.*;
    let used = held.*;
    let n: i32 = r;
}
fn conflict(r: &mut i32) {
    let held = &mut r.*;
    let n: i32 = r;
    let used = held.*;
}
fn main() {}
";
        std::fs::write(&file, text).unwrap();
        let (code, out) = checked(&file, Path::new(""), true);
        assert_eq!(
            std::fs::read_to_string(&file).unwrap(),
            text.replacen("= r;", "= r.*;", 1)
        );
        assert_eq!(code, 1, "{out}");
        assert!(out.contains("[T0001]") && !out.contains("[T0037]"), "{out}");
    }

    #[test]
    fn fixes_only_legal_reads_through_references() {
        let root = temp_dir("fix-reference");
        let file = root.join("app.peep");
        let text = "struct Item { n: i32 }
fn valid(p: &i32) { let count: ?i64 = p; }
fn take(p: &i32, item: &Item) {
    let count: ?i64 = p;
    let moved: Item = item;
}
fn main() {}
";
        std::fs::write(&file, text).unwrap();
        let (code, out) = checked(&file, Path::new(""), true);
        assert_eq!(
            std::fs::read_to_string(&file).unwrap(),
            text.replacen("= p;", "= p.*;", 1)
        );
        assert_eq!(code, 1, "{out}");
        assert!(out.contains("help: add `.*`"), "{out}");
        assert!(out.contains("expected `Item`, found `&Item`"), "{out}");
    }

    #[test]
    fn fixes_the_argument_but_preserves_the_constraint_subject() {
        let file = temp_dir("fix-constraint").join("app.peep");
        let text = "const One = 1;
const Ref = &One;
fn same(a: i32, b: i32) -> bool { return a == b; }
fn valid() where One: same(Ref) {}
fn f() where Ref: same(Ref) {}
fn main() {}
";
        std::fs::write(&file, text).unwrap();
        let (code, out) = checked(&file, Path::new(""), true);
        assert_eq!(
            std::fs::read_to_string(&file).unwrap(),
            text.replacen("same(Ref)", "same(Ref.*)", 1)
        );
        assert_eq!(code, 1, "{out}");
        assert!(out.contains("help: add `.*`"), "{out}");
        assert!(out.contains("expected `i32`, found `&i32`"), "{out}");
    }

    #[test]
    fn fixes_only_valid_operator_dereferences() {
        let root = temp_dir("fix-operators");
        let file = root.join("app.peep");
        let text = "struct Counter { value: &mut i32 }
fn valid(p: &i32, mut write: &mut i32, byte: &u8) {
    let sum = p + 1;
    write += 1;
    let small = byte + 1;
    let shift = byte << 7;
}
fn wrong(p: &i32, mut shared: &i32, c: &Counter, byte: &u8) {
    let bad = p + true;
    let zero = p / 0;
    shared += 1;
    c.value += 1;
    let large = byte + 300;
    let trap = byte << 8;
    let wrong = byte << false;
}
fn main() {}
";
        std::fs::write(&file, text).unwrap();
        let (code, out) = checked(&file, Path::new(""), true);
        let expected = text
            .replace("p + 1", "p.* + 1")
            .replace("write +=", "write.* +=")
            .replace("byte + 1", "byte.* + 1")
            .replace("byte << 7", "byte.* << 7");
        assert_eq!(std::fs::read_to_string(&file).unwrap(), expected);
        assert_eq!(code, 1, "{out}");
        assert!(!out.contains("help: add `.*`"), "{out}");
    }

    #[test]
    fn fixes_keep_words_separate() {
        let root = temp_dir("fix-words");
        let text = b"struct S { x: i32 }
fn get(s: S) -> i32 { let .{x=y} = s; return+y; }
fn main() { let mut mut /* keep */ x = 1; get(S::{ x = x }); }
";
        write(&root, &[("app.peep", text)]);
        let file = root.join("app.peep");
        let (code, out) = checked(&file, Path::new(""), true);
        assert_eq!(code, 0, "{out}");
        assert_eq!(
            std::fs::read_to_string(&file).unwrap(),
            "struct S { x: i32 }
fn get(s: S) -> i32 { let .{x as y} = s; return y; }
fn main() { let mut /* keep */ x = 1; get(S::{ x = x }); }
"
        );
    }

    #[test]
    fn lists_each_help_once_at_its_first_edit() {
        let root = temp_dir("fix-help");
        let text = b"fn f() -> i32 { 1 }\nfn g() -> i32 { 2 }\n";
        write(&root, &[("app.peep", text)]);
        let file = root.join("app.peep");
        let (code, out) = checked(&file, Path::new(""), true);
        assert_eq!(code, 0, "{out}");
        assert_eq!(
            std::fs::read_to_string(&file).unwrap(),
            "fn f() -> i32 { return 1; }\nfn g() -> i32 { return 2; }\n"
        );
        let path = path_text(&file);
        let help = "add `return` and a trailing `;`";
        assert_eq!(
            out,
            format!("fixed {path}:1:17: {help}\nfixed {path}:2:17: {help}\n")
        );
    }

    #[cfg(any(unix, windows))]
    #[test]
    fn default_output_preserves_standalone_names() {
        let root = temp_dir("native-output");
        let name = crate::non_unicode_name();
        let file = root.join(&name).with_extension("peep");
        std::fs::write(&file, "fn main() {}").unwrap();
        write(&root, &[("peeper.toml", b"name = \"myapp\"")]);
        let find = |path: &Path| project::find(path, &root.join("libs")).unwrap().unwrap();
        let standalone = find(&file);
        let package = find(&root);
        for target in [
            Machine::host().unwrap(),
            Machine::named("i686-linux").unwrap(),
        ] {
            let mut expected = name.clone();
            expected.push(target.executable_suffix());
            assert_eq!(
                super::default_output(&standalone, target),
                PathBuf::from(expected)
            );
            assert_eq!(
                super::default_output(&package, target),
                PathBuf::from(format!("myapp{}", target.executable_suffix()))
            );
        }
    }

    #[test]
    fn checks_a_project() {
        let root = temp_dir("project");
        write(
            &root,
            &[
                ("app/peeper.toml", b"name = \"myapp\""),
                (
                    "app/src/main.peep",
                    b"import \"myapp:util\";\nimport \"myapp:gone\";\nfn main() {}",
                ),
                ("app/src/util.peep", b"fn Util() {}"),
                ("libs/core/peeper.toml", b"name = \"core\"\nbuild = \"lib\""),
                ("libs/core/src/global.peep", b""),
            ],
        );
        let (code, out) = checked(&root.join("app"), &root, false);
        let gone = root.join("app/src/gone.peep");
        let main = root.join("app/src/main.peep");
        let want = format!(
            "[M0001]: module not found: {}\n  --> {}:2:1\n",
            path_text(&gone),
            path_text(&main)
        );
        assert_eq!(code, 1);
        assert!(
            out.starts_with(&want) && out.ends_with("Compilation failed with 1 error(s)\n"),
            "{out}"
        );

        write(
            &root,
            &[("app/src/main.peep", b"import \"myapp:util\";\nfn main() {}")],
        );
        assert_eq!(checked(&root.join("app"), &root, false), (0, String::new()));
    }

    #[test]
    fn checks_a_single_file() {
        let root = temp_dir("single");
        write(
            &root,
            &[
                ("tool.peep", b"fn main() {}"),
                ("bad.peep", b"fn main() { a $ b; }\n"),
            ],
        );
        assert_eq!(
            checked(&root.join("tool.peep"), Path::new(""), false),
            (0, String::new())
        );
        let (code, out) = checked(&root.join("bad.peep"), Path::new(""), false);
        assert_eq!(code, 1);
        assert!(
            out.starts_with("[L0001]: illegal character \"$\"\n"),
            "{out}"
        );

        write(&root, &[("invalid.peep", b"fn f() {}\n// \xff\n")]);
        let (code, out) = checked(&root.join("invalid.peep"), Path::new(""), false);
        assert_eq!(code, 1);
        assert!(
            out.starts_with("[L0001]: file is not valid UTF-8\n") && out.contains(":2:4\n"),
            "{out}"
        );
        assert_eq!(
            checked(&root.join("missing.peep"), Path::new(""), false).0,
            1
        );
    }

    #[test]
    fn folder_errors() {
        let root = temp_dir("folders");
        write(
            &root,
            &[
                ("core/peeper.toml", b"name = \"core\""),
                ("libs/core/peeper.toml", b"name = \"core\"\nbuild = \"lib\""),
                ("libs/core/src/x.peep", b""),
                ("empty/x", b""),
            ],
        );
        for (folder, want) in [
            ("empty", "no peeper.toml in this folder"),
            ("core", "project name `core` is taken by a bundled library"),
        ] {
            let (code, out) = checked(&root.join(folder), &root, false);
            let said = out.strip_prefix("[M0007]: ").unwrap_or_default();
            assert!(code == 1 && said.contains(want), "{folder}: {code} {out}");
        }
    }

    /// `build` and `run` need the entry file's `fn main()` or `fn main() ->
    /// i32`, and report it before linking; `check` does not.
    #[test]
    fn needs_an_entry_point() {
        let root = temp_dir("entry");
        write(
            &root,
            &[
                ("none.peep", b"fn helper() {}\n"),
                ("bodyless.peep", b"#[extern(\"start\")]\nfn main();\n"),
                ("takes.peep", b"fn main(x: i32) {}\n"),
                ("wide.peep", b"fn main() -> i64 { return 0; }\n"),
            ],
        );
        for (file, at) in [
            ("none.peep", ":1:1"),
            ("bodyless.peep", ":1:1"),
            ("takes.peep", ":1:4"),
            ("wide.peep", ":1:4"),
        ] {
            let path = root.join(file);
            let mut command = Command {
                path: path.clone(),
                target: Machine::host().unwrap(),
                installation: PathBuf::new(),
                out: Vec::new(),
                colored: false,
            };
            let code = command.execute(&Goal::Build {
                output: None,
                mode: BuildMode::Debug,
            });
            let out = String::from_utf8(command.out).unwrap();
            assert_eq!(code, 1, "{file}: {out}");
            assert!(
                out.starts_with("[M0006]: program entrypoint must be")
                    && out.contains(&format!("{}{at}\n", path_text(&path))),
                "{file}: {out}"
            );
            assert_eq!(
                checked(&path, Path::new(""), false).0,
                0,
                "{file}: check needs no main"
            );
        }
    }
}

#[cfg(test)]
mod run_directory_tests {
    use super::RunDirectory;

    #[test]
    fn removes_partial_output_on_drop() {
        let dir = RunDirectory::create().unwrap();
        let path = dir.path.clone();
        std::fs::write(path.join("partial"), b"partial").unwrap();
        drop(dir);
        assert!(!path.exists());
    }

    #[test]
    fn launch_failure_is_reported_even_when_cleanup_fails() {
        for removed in [false, true] {
            let dir = RunDirectory::create().unwrap();
            let output = dir.path.join("missing");
            if removed {
                std::fs::remove_dir(&dir.path).unwrap();
            }
            let mut errors = Vec::new();
            assert_eq!(dir.run(&output, &[], &mut errors), 1);
            let errors = String::from_utf8(errors).unwrap();
            assert!(
                errors.starts_with("peeper: cannot run the program:"),
                "{errors}"
            );
            assert_eq!(
                errors.contains("cannot remove temporary run directory"),
                removed
            );
            assert!(!output.parent().unwrap().exists());
        }
    }

    #[test]
    fn reports_cleanup_failure() {
        let dir = RunDirectory::create().unwrap();
        std::fs::remove_dir(&dir.path).unwrap();
        assert!(dir.close().is_err());
    }

    #[test]
    fn creates_distinct_directories() {
        let first = RunDirectory::create().unwrap();
        let second = RunDirectory::create().unwrap();
        let first_path = first.path.clone();
        let second_path = second.path.clone();
        assert_ne!(first_path, second_path);
        first.close().unwrap();
        second.close().unwrap();
        assert!(!first_path.exists());
        assert!(!second_path.exists());
    }
    #[test]
    fn skips_preexisting_entries_without_modifying_them() {
        use std::sync::atomic::AtomicU64;
        let parent = RunDirectory::create().unwrap();
        let pid = std::process::id();
        let file = parent.path.join(format!("peeper-run-{pid}-0"));
        let dir = parent.path.join(format!("peeper-run-{pid}-1"));
        std::fs::write(&file, b"keep").unwrap();
        std::fs::create_dir(&dir).unwrap();
        let marker = dir.join("keep");
        std::fs::write(&marker, b"keep").unwrap();
        let next = AtomicU64::new(0);
        let created = RunDirectory::create_in(&parent.path, &next).unwrap();
        assert_eq!(
            created.path,
            parent.path.join(format!("peeper-run-{pid}-2"))
        );
        created.close().unwrap();
        assert_eq!(std::fs::read(&file).unwrap(), b"keep");
        assert_eq!(std::fs::read(&marker).unwrap(), b"keep");
    }

    #[test]
    fn creates_directories_concurrently() {
        use std::sync::{Arc, Barrier};
        let count = 16;
        let barrier = Arc::new(Barrier::new(count));
        let mut threads = Vec::new();
        for _ in 0..count {
            let barrier = Arc::clone(&barrier);
            threads.push(std::thread::spawn(move || {
                barrier.wait();
                RunDirectory::create().unwrap()
            }));
        }
        let dirs: Vec<_> = threads.into_iter().map(|t| t.join().unwrap()).collect();
        let paths: std::collections::HashSet<_> = dirs.iter().map(|d| d.path.clone()).collect();
        assert_eq!(paths.len(), count);
        assert!(paths.iter().all(|p| p.is_dir()));
        drop(dirs);
        assert!(paths.iter().all(|p| !p.exists()));
    }
    #[test]
    fn cleans_partial_output_when_link_fails() {
        let dir = RunDirectory::create().unwrap();
        let path = dir.path.clone();
        let output = path.join("peeper-run");
        let result = dir
            .link_or_close(&output, |output| {
                std::fs::write(output, b"partial").unwrap();
                false
            })
            .unwrap();
        assert!(result.is_none());
        assert!(!path.exists());
    }

    #[test]
    fn keeps_output_after_successful_link() {
        let dir = RunDirectory::create().unwrap();
        let path = dir.path.clone();
        let output = path.join("peeper-run");
        let dir = dir
            .link_or_close(&output, |output| {
                std::fs::write(output, b"built").unwrap();
                true
            })
            .unwrap()
            .unwrap();
        assert_eq!(std::fs::read(&output).unwrap(), b"built");
        dir.close().unwrap();
        assert!(!path.exists());
    }
}
