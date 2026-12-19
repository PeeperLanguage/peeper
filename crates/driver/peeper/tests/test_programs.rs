//! Runs the compiler's test programs (the `test_programs` crate says what
//! each expects): a check, a dump compared with the one beside it, or a run,
//! once in a debug build and once with `-release`, whose stdout, stderr and
//! exit code must be the ones beside it, and which `run -interpret` must
//! match byte for byte. Every diagnostic reported must be marked, and what
//! the compiler prints for them must be the `.stderr` beside it. With
//! `PEEPER_BLESS=1`, the dumps, outputs and `.stderr` files beside each
//! program are rewritten instead. The compiler is `$PEEPER` if set (the
//! bundled build/bin/peeper, which finds its libraries, runtime and
//! toolchain), else the one cargo built, bundled with the libraries and
//! runtime of this checkout and build/toolchains/native.
//!
//! `$PEEPER_PROGRAMS`, when set, names the programs to run, by subject
//! folder (`constants`) or program name, separated by spaces or commas;
//! the checks of the whole set (each bundled library and example, the
//! release link) run only without it. `$PEEPER_JOBS` is how many programs
//! run at once.

use std::path::Path;
use std::process::Command;
use std::process::Output;
use std::sync::atomic::AtomicUsize;
use std::sync::atomic::Ordering;

use llvm::link::TOOLCHAIN_FOLDER;
use machine::Machine;
use project::canonical_path;
use project::path_text;
use test_programs::Mode;
use test_programs::TestProgram;

/// Bundles the compiler cargo built as peeper expects to be installed: in
/// <root>/bin, beside <root>/libs, <root>/runtime and <root>/toolchains/native,
/// the toolchain scripts/setup.sh puts in build/. Returns its path.
fn bundle() -> String {
    let checkout = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join("bundle");
    _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("bin")).expect("the bundle folder is made");
    let compiler = root.join(format!("bin/peeper{}", std::env::consts::EXE_SUFFIX));
    std::fs::copy(env!("CARGO_BIN_EXE_peeper"), &compiler).expect("the compiler is copied");
    link_folder(
        &checkout.join("_builtin_library").canonicalize().unwrap(),
        &root.join(project::LIBRARIES_FOLDER),
    )
    .expect("the libraries are linked");
    let toolchain = checkout.join("build").join(TOOLCHAIN_FOLDER);
    let linked = root.join(TOOLCHAIN_FOLDER);
    let parent = linked
        .parent()
        .expect("the toolchain folder is inside the root");
    std::fs::create_dir_all(parent).expect("the toolchains folder is made");
    link_folder(
        &toolchain
            .canonicalize()
            .expect("scripts/setup.sh fills build/toolchains/native"),
        &linked,
    )
    .expect("the toolchain is linked");
    let host = Machine::host().expect("this machine is a target");
    llvm::runtime::build(&root, host).expect("the runtime builds");
    // Without the 32-bit C library the `//@ target: i686-linux` programs fail,
    // their runtime missing.
    let i686 = Machine::named("i686-linux").expect("i686-linux is a target");
    if runs_i686()
        && let Err(error) = llvm::runtime::build(&root, i686)
    {
        eprintln!("the i686 runtime is not built: {error}");
    }
    compiler.to_string_lossy().into_owned()
}

/// Makes `link` a link to the folder `original`.
fn link_folder(original: &Path, link: &Path) -> std::io::Result<()> {
    #[cfg(unix)]
    let linked = std::os::unix::fs::symlink(original, link);
    // shortcut: a folder symlink needs admin rights or Developer Mode on
    // Windows; make a junction instead once std's `junction_point` is stable.
    #[cfg(windows)]
    let linked = std::os::windows::fs::symlink_dir(original, link);
    linked
}

/// Only x86-64 Linux runs the i686 fixtures, using its 32-bit C library.
fn runs_i686() -> bool {
    Machine::host() == Machine::named("x86_64-linux")
}

/// A release program keeps only what it uses of the runtime, with no symbols
/// or debug info; a debug one keeps its debug info. Either takes `fmod` from
/// the system, so its import table names it. The names are Linux's.
fn assert_release_link(compiler: &str) {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR"));
    let source = folder.join("stripped.peep");
    let build = |text: &str, release: Option<&str>| {
        std::fs::write(&source, text).expect("the program is written");
        let program = folder.join("stripped");
        let built = Command::new(compiler)
            .arg("build")
            .args(release)
            .arg("-o")
            .arg(&program)
            .arg(&source)
            .output()
            .expect("the compiler runs");
        let errors = String::from_utf8_lossy(&built.stderr);
        assert!(built.status.success(), "{errors}");
        std::fs::read(&program).expect("the program reads")
    };
    let holds =
        |program: &[u8], name: &[u8]| program.windows(name.len()).any(|bytes| bytes == name);
    let hello = "fn main() {\n    println(\"hello\");\n}\n";
    assert!(holds(&build(hello, None), b".debug_info"));
    let release = build(hello, Some("-release"));
    assert!(!holds(&release, b".debug_info"));
    assert!(!holds(&release, b".symtab"));
    assert!(release.len() < 16_000, "{} bytes", release.len());
    let remainder = "fn left(a: f64, b: f64) -> f64 {\n    return a % b;\n}\n\
        fn main() {\n    println(left(5.5, 3.0));\n}\n";
    assert!(holds(&build(remainder, Some("-release")), b"fmod"));
}

/// Why `peeper run -interpret` did not do what the compiled program in
/// `output` did, for the project in `folder`, with the flags `target`.
fn interpreter_difference(
    compiler: &str,
    folder: &Path,
    target: Option<[&str; 2]>,
    compiled: &Output,
) -> Option<String> {
    let mut command = Command::new(compiler);
    command.args(target.iter().flatten());
    command.args(["run", "-interpret"]).arg(folder);
    let interpreted = command.output().expect("the compiler runs");
    let parts = |output: &Output| {
        let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
        let (stdout, stderr) = (text(&output.stdout), text(&output.stderr));
        (output.status.code(), stdout, stderr)
    };
    let (compiled, interpreted) = (parts(compiled), parts(&interpreted));
    (compiled != interpreted)
        .then(|| format!("compiled: {compiled:?}\ninterpreted: {interpreted:?}"))
}

/// `==` reads a C string's bytes, not its address: C's `strdup` gives
/// the same bytes at another address, which a fixture cannot show, as the
/// interpreter runs no C function but the memory ones.
fn assert_c_strings_compare_by_content(compiler: &str) {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR"));
    let source = folder.join("c_string_copy.peep");
    let text = "#[extern(\"strdup\")]\n\
        fn copy_text(text: &cstr) -> &cstr;\n\n\
        fn main() {\n    unsafe let copy = copy_text(c\"ab\");\n    \
        println(copy == c\"ab\", copy != c\"ab\", copy == c\"abc\");\n}\n";
    std::fs::write(&source, text).expect("the program is written");
    for release in [None, Some("-release")] {
        let ran = Command::new(compiler)
            .arg("run")
            .args(release)
            .arg(&source)
            .output()
            .expect("the compiler runs");
        let errors = String::from_utf8_lossy(&ran.stderr);
        assert!(ran.status.success(), "{errors}");
        assert_eq!(String::from_utf8_lossy(&ran.stdout), "true false false\n");
    }
}

#[test]
fn test_programs() {
    let compiler = std::env::var("PEEPER").unwrap_or_else(|_| bundle());
    let projects = Path::new(env!("CARGO_TARGET_TMPDIR")).join("test_programs");
    // A panic in a bundled library names its file, which is where this
    // compiler is installed.
    let installed = Path::new(&compiler).parent().and_then(Path::parent);
    let libraries = installed
        .expect("the compiler is in <root>/bin")
        .join(project::LIBRARIES_FOLDER);
    let libraries = [
        path_text(&libraries),
        path_text(&canonical_path(&libraries).expect("the libraries are installed")),
    ];
    let selected = std::env::var("PEEPER_PROGRAMS").ok();
    let wanted: Option<Vec<&str>> = (selected.as_deref()).map(|names| {
        names
            .split([' ', ','])
            .filter(|name| !name.is_empty())
            .collect()
    });
    let all = test_programs::all();
    let selects = |name: &str, program: &TestProgram| {
        let subject = program.path.parent().and_then(Path::file_name);
        name == program.name || subject.is_some_and(|subject| subject == name)
    };
    for &name in wanted.iter().flatten() {
        let known = all.iter().any(|program| selects(name, program));
        assert!(known, "no test program or subject folder is named {name}");
    }
    let programs: Vec<TestProgram> = (all.into_iter())
        .filter(|program| {
            (wanted.as_ref()).is_none_or(|wanted| wanted.iter().any(|name| selects(name, program)))
        })
        .filter(|program| {
            let runs = program.mode != Mode::Run || program.target.is_none() || runs_i686();
            if !runs {
                eprintln!(
                    "skipped {}: only x86-64 Linux runs its target",
                    program.name
                );
            }
            runs
        })
        .collect();
    assert!(!programs.is_empty(), "no test programs");
    // Each compile already runs clang beside it: half the cores by default.
    let cores = std::thread::available_parallelism().map_or(1, |cores| cores.get());
    let jobs = std::env::var("PEEPER_JOBS").ok().map_or(cores / 2, |jobs| {
        jobs.parse().expect("$PEEPER_JOBS is a number")
    });
    // Each program has its own project folder and expected files, so any
    // order runs the same; failures are kept in the programs' order.
    let next = AtomicUsize::new(0);
    let mut found: Vec<Vec<String>> = vec![Vec::new(); programs.len()];
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..jobs.max(1))
            .map(|_| {
                scope.spawn(|| {
                    let mut done = Vec::new();
                    loop {
                        let index = next.fetch_add(1, Ordering::Relaxed);
                        let Some(program) = programs.get(index) else {
                            return done;
                        };
                        let folder = projects.join(&program.name);
                        done.push((
                            index,
                            check_program(&compiler, &libraries, program, &folder),
                        ));
                    }
                })
            })
            .collect();
        for worker in workers {
            for (index, failures) in worker.join().expect("a worker finishes") {
                found[index] = failures;
            }
        }
    });
    let mut failures: Vec<String> = found.into_iter().flatten().collect();
    if wanted.is_none() {
        failures.extend(check_libraries_and_examples(&compiler));
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
    if wanted.is_some() {
        return;
    }
    if cfg!(target_os = "linux") {
        assert_release_link(&compiler);
    }
    if cfg!(unix) {
        assert_c_strings_compare_by_content(&compiler);
    }
}

/// Why each bundled library or example does not check clean on its own:
/// a library is every file of it, with no program around it. Nothing else
/// reads the examples, so a language change would leave them stale.
fn check_libraries_and_examples(compiler: &str) -> Vec<String> {
    let checkout = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let mut failures = Vec::new();
    for name in ["_builtin_library", "examples"] {
        let folder = checkout
            .join(name)
            .canonicalize()
            .expect("the folder exists");
        for entry in std::fs::read_dir(&folder).expect("the folder lists") {
            let path = entry.expect("an entry lists").path();
            // Not what a build leaves beside them, as `examples/build/`.
            let is_project = path.join("peeper.toml").exists();
            if !is_project && path.extension().is_none_or(|extension| extension != "peep") {
                continue;
            }
            let output = (Command::new(compiler).arg("check").arg(&path).output())
                .expect("the compiler runs");
            if !output.status.success() {
                let stderr = String::from_utf8_lossy(&output.stderr);
                failures.push(format!("{}: does not check\n{stderr}", path.display()));
            }
        }
    }
    failures
}

/// Why `program`, written as a project in `folder`, does not do what it
/// expects with `compiler`, whose bundled libraries are at the paths
/// `libraries`.
fn check_program(
    compiler: &str,
    libraries: &[String; 2],
    program: &TestProgram,
    folder: &Path,
) -> Vec<String> {
    let mut failures = Vec::new();
    program.write_project(folder);
    // Spelled as the compiler spells the files in it.
    let folder_text = path_text(&canonical_path(folder).expect("the project exists"));
    let builds: &[Option<&str>] = match program.mode {
        Mode::Run => &[None, Some("-release")],
        _ if program.release => &[Some("-release")],
        _ => &[None],
    };
    let target = (program.target.as_deref()).map(|name| ["-target", name]);
    for &release in builds {
        let mut command = Command::new(compiler);
        command.args(target.iter().flatten());
        match program.mode {
            Mode::Check => command.arg("check").arg(folder),
            Mode::Run => command.arg("run").args(release).arg(folder),
            Mode::Dump(kind) => command.args(["-dump", kind]).args(release).arg(folder),
        };
        let output = command.output().expect("the compiler runs");
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        let name = format!("{}{}", program.name, release.map_or("", |_| " (-release)"));
        let Some(code) = output.status.code() else {
            failures.push(format!("{name}: the compiler crashed\n{stderr}"));
            continue;
        };
        let reported = test_programs::reported(&stderr, folder);
        let marked = program.marks.iter().filter(|mark| !mark.is_hint());
        for problem in test_programs::mismatches(marked, &reported.marks) {
            failures.push(format!("{name}: {problem}"));
        }
        // As a reader sees it: paths from the project's folder or the
        // libraries, and no spaces at line ends, which `git diff --check`
        // refuses.
        let printed: String = (reported.printed.lines())
            .map(|line| {
                let line = line.replace(&format!("{folder_text}/"), "");
                let line =
                    (libraries.iter()).fold(line, |line, path| line.replace(path, "<libraries>"));
                format!("{}\n", line.trim_end())
            })
            .collect();
        failures.extend(program.compare("stderr", &printed));
        let wanted_code = match program.mode {
            Mode::Run if !program.has_errors() => i32::from(program.exit_code),
            _ => i32::from(program.has_errors()),
        };
        if code != wanted_code {
            failures.push(format!(
                "{name}: exit code {code}, not {wanted_code}\n{stderr}"
            ));
        }
        match program.mode {
            Mode::Run => {
                failures.extend(program.compare("out", &stdout));
                let program_stderr = (libraries.iter())
                    .fold(reported.program_stderr.to_string(), |text, path| {
                        text.replace(path, "<libraries>")
                    });
                failures.extend(program.compare("err", &program_stderr));
                if release.is_none()
                    && !program.has_errors()
                    && let Some(difference) =
                        interpreter_difference(compiler, folder, target, &output)
                {
                    failures.push(format!("{name}: the interpreter differs\n{difference}"));
                }
            }
            Mode::Dump(kind) => {
                let dumped = folder.join(format!("build/debug/dumps/{}/main.{kind}", program.name));
                match std::fs::read_to_string(&dumped) {
                    Ok(dump) => {
                        let dump = dump.replace(&folder_text, "<fixture>");
                        failures.extend(program.compare(kind, &dump));
                    }
                    Err(error) => {
                        failures.push(format!("{name}: no dump at {}: {error}", dumped.display()));
                    }
                }
            }
            Mode::Check => {}
        }
    }
    failures
}
