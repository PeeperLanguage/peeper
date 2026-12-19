//! `cargo dev <command>`: this repository's checks, every one as CI runs
//! them (`ci`), or only those a change needs (`changed`). Each check prints
//! one line, and all it wrote when it fails; the rest still run, and the
//! exit code is 1 when any failed.

use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::path::Path;
use std::path::PathBuf;
use std::process::Command;
use std::process::ExitCode;
use std::time::Instant;

use serde_json::Value;

const USAGE: &str = "usage: cargo dev <command>
  ci                          every check, as CI runs them
  changed [--since <rev>]     the checks the changed files need, on debug
                              builds: those not committed, or since <rev>
                              branched off; the release bundle is ci's
  fmt                         the format checks
  lint                        clippy and the source checks
  test [crate]...             the tests of these crates and of every crate
                              that uses them; all tests without a crate
  programs [name]... [--bless]
                              these test programs (a subject folder or a
                              program's name), or all; --bless rewrites
                              their expected files
  bundle                      build/bin/peeper, its libraries and runtime
  browser                     the browser build and its smoke test";

/// Crates whose tests read every test program from disk, which no cargo
/// dependency shows.
const TEST_PROGRAM_READERS: [&str; 4] = ["project", "compile", "lsp", "browser"];

fn main() -> ExitCode {
    let checkout = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
    std::env::set_current_dir(&checkout).expect("the checkout exists");
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let arguments: Vec<&str> = arguments.iter().map(String::as_str).collect();
    let mut checks = Checks { failed: false };
    match arguments.as_slice() {
        ["ci"] => ci(&mut checks),
        ["changed"] => changed(&mut checks, None),
        ["changed", "--since", base] => changed(&mut checks, Some(base)),
        ["fmt"] => fmt(&mut checks),
        ["lint"] => lint(&mut checks),
        ["test", crates @ ..] => {
            let workspace = Workspace::read();
            let used = workspace.users_of(crates.iter().copied().collect());
            checks.run("tests", tests(used));
        }
        ["programs", arguments @ ..] => {
            let bless = arguments.contains(&"--bless");
            let names: Vec<&str> = (arguments.iter().copied())
                .filter(|&name| name != "--bless")
                .collect();
            checks.run("test programs", programs(&names, bless));
        }
        ["bundle"] => checks.run("bundle", bundle()),
        ["browser"] => browser(&mut checks),
        _ => {
            eprintln!("{USAGE}");
            return ExitCode::FAILURE;
        }
    }
    if checks.failed {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

/// Whether any check run so far failed.
struct Checks {
    failed: bool,
}

impl Checks {
    fn run(&mut self, name: &str, mut command: Command) {
        let start = Instant::now();
        let output = command.output();
        let seconds = start.elapsed().as_secs();
        match output {
            Ok(output) if output.status.success() => println!("ok      {seconds:>4} s  {name}"),
            Ok(output) => {
                println!("FAILED  {seconds:>4} s  {name}");
                print!("{}", String::from_utf8_lossy(&output.stdout));
                print!("{}", String::from_utf8_lossy(&output.stderr));
                self.failed = true;
            }
            Err(error) => {
                println!("FAILED  {name}: {error}");
                self.failed = true;
            }
        }
    }
}

/// `program` with `arguments`, and none of the switches of the test
/// programs, which would make a check run less than it says.
fn command(program: &str, arguments: &[&str]) -> Command {
    let mut command = Command::new(program);
    command.args(arguments);
    for switch in ["PEEPER", "PEEPER_PROGRAMS", "PEEPER_BLESS"] {
        command.env_remove(switch);
    }
    // Windows looks for a program in System32 before the PATH, unless the
    // child's PATH is set: there `bash` would be WSL's, not Git's.
    if let Some(path) = std::env::var_os("PATH") {
        command.env("PATH", path);
    }
    command
}

fn ci(checks: &mut Checks) {
    fmt(checks);
    lint(checks);
    checks.run("tests", tests([]));
    checks.run("bundle", bundle());
    let mut on_bundle = programs(&[], false);
    let bundled = format!("build/bin/peeper{}", std::env::consts::EXE_SUFFIX);
    let compiler = std::path::absolute(bundled).expect("the checkout has a path");
    on_bundle.env("PEEPER", compiler);
    checks.run("test programs on the bundle", on_bundle);
    if cfg!(target_os = "linux") {
        // shortcut: run on Linux only, where its `lli` (calling printf from
        // the JIT) was tried; run it everywhere once CI shows it on the others.
        checks.run("llvm parity", llvm_parity());
        browser(checks);
    }
    checks.run("whitespace", command("git", &["diff", "--check", "HEAD"]));
}

fn fmt(checks: &mut Checks) {
    checks.run("format", command("cargo", &["fmt", "--check"]));
    // The runtime is no workspace crate, so cargo does not see it. Its root
    // file, edition and panic flag copy `source` and `flags` in
    // runtime/runtime.toml; change them together.
    let runtime = ["--edition", "2024", "--check", "runtime/peeper_rt.rs"];
    checks.run("runtime format", command("rustfmt", &runtime));
}

fn lint(checks: &mut Checks) {
    let clippy = [
        "clippy",
        "--workspace",
        "--all-targets",
        "--",
        "-D",
        "warnings",
    ];
    checks.run("clippy", command("cargo", &clippy));
    let runtime = [
        "--edition=2024",
        "-Cpanic=abort",
        "--crate-type=staticlib",
        "--emit=metadata",
        "--out-dir",
        "target/runtime-clippy",
        "-D",
        "warnings",
        "runtime/peeper_rt.rs",
    ];
    checks.run("runtime clippy", command("clippy-driver", &runtime));
    let sources = command("bash", &["scripts/lint-sources.sh"]);
    checks.run("source checks", sources);
}

/// The tests of `crates`, or of the whole workspace when there are none.
fn tests<'a>(crates: impl IntoIterator<Item = &'a str>) -> Command {
    let mut command = command("cargo", &["test", "--no-fail-fast"]);
    let mut crates = crates.into_iter().peekable();
    if crates.peek().is_none() {
        command.arg("--workspace");
    }
    for name in crates {
        command.args(["--package", name]);
    }
    command
}

/// The test programs named (all when none), on the compiler cargo builds.
fn programs(names: &[&str], bless: bool) -> Command {
    let mut command = command(
        "cargo",
        &["test", "--package", "peeper", "--test", "test_programs"],
    );
    if !names.is_empty() {
        command.env("PEEPER_PROGRAMS", names.join(" "));
    }
    if bless {
        command.env("PEEPER_BLESS", "1");
    }
    command
}

fn bundle() -> Command {
    command("bash", &["scripts/build.sh"])
}

fn llvm_parity() -> Command {
    let parity = [
        "test",
        "--package",
        "check",
        "--test",
        "llvm_parity",
        "--",
        "--ignored",
    ];
    command("cargo", &parity)
}

fn browser(checks: &mut Checks) {
    let build = [
        "build",
        "--package",
        "browser",
        "--profile",
        "wasm",
        "--target",
        "wasm32-wasip1",
    ];
    checks.run("browser build", command("cargo", &build));
    let smoke = [
        "crates/driver/browser/smoke.mjs",
        "target/wasm32-wasip1/wasm/browser.wasm",
    ];
    checks.run("browser smoke", command("node", &smoke));
}

/// Runs the checks the files changed since `base` need, or those of the
/// files not committed when there is no `base`.
fn changed(checks: &mut Checks, base: Option<&str>) {
    let base = match base {
        Some(base) => git(&["merge-base", base, "HEAD"]).trim().to_string(),
        None => "HEAD".to_string(),
    };
    // A rename is a removal and an addition: both paths need their checks.
    let mut files = git(&["diff", "--name-only", "--no-renames", &base]);
    files += &git(&["ls-files", "--others", "--exclude-standard"]);
    let workspace = Workspace::read();
    let mut edited = BTreeSet::new();
    let mut readers = BTreeSet::new();
    let mut subjects = BTreeSet::new();
    let mut all_programs = false;
    for file in files.lines() {
        if let Some(name) = workspace.crate_of(file) {
            edited.insert(name);
        } else if let Some(program) = file.strip_prefix("test_programs/") {
            let subject = program.split('/').next().expect("a split has a part");
            subjects.insert(subject);
            readers.extend(TEST_PROGRAM_READERS);
        } else if file.starts_with("examples/") {
            // The test programs check each example too.
            all_programs = true;
        } else if !file.ends_with(".md") {
            println!("{file} can change any check: running all of them");
            return ci(checks);
        }
    }
    let used = workspace.users_of(edited);
    if !used.is_empty() || !readers.is_empty() {
        fmt(checks);
        lint(checks);
        checks.run("tests", tests(used.iter().chain(&readers).copied()));
    }
    // `peeper`'s tests run every program.
    if !used.contains("peeper") && (all_programs || !subjects.is_empty()) {
        let subjects: Vec<&str> = if all_programs {
            Vec::new()
        } else {
            subjects.into_iter().collect()
        };
        checks.run("test programs", programs(&subjects, false));
    }
    if cfg!(target_os = "linux") {
        if used.contains("check") {
            checks.run("llvm parity", llvm_parity());
        }
        if used.contains("browser") {
            browser(checks);
        }
    }
    checks.run("whitespace", command("git", &["diff", "--check", &base]));
}

/// What `git arguments` printed; a failure stops `cargo dev`.
fn git(arguments: &[&str]) -> String {
    let output = (command("git", arguments).output()).expect("git runs");
    let printed = String::from_utf8_lossy(&output.stdout).into_owned();
    let errors = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "git {}: {errors}",
        arguments.join(" ")
    );
    printed
}

/// The workspace's crates, from `cargo metadata`.
struct Workspace {
    /// each crate's folder, from the checkout, by its name
    folders: BTreeMap<String, PathBuf>,
    /// the crates that depend on each crate, in any way, by its name
    users: BTreeMap<String, BTreeSet<String>>,
}

impl Workspace {
    fn read() -> Workspace {
        let arguments = ["metadata", "--no-deps", "--format-version", "1"];
        let output = command("cargo", &arguments).output().expect("cargo runs");
        let errors = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "cargo metadata: {errors}");
        let metadata: Value =
            serde_json::from_slice(&output.stdout).expect("cargo metadata is JSON");
        let checkout = std::env::current_dir().expect("the checkout is the folder");
        let text = |value: &Value| value.as_str().expect("a metadata string").to_string();
        let mut folders = BTreeMap::new();
        let mut users: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for package in metadata["packages"].as_array().expect("packages") {
            let name = text(&package["name"]);
            let manifest = PathBuf::from(text(&package["manifest_path"]));
            let folder = manifest.parent().expect("a manifest is in a folder");
            let folder = folder
                .strip_prefix(&checkout)
                .expect("a crate is in the checkout");
            folders.insert(name.clone(), folder.to_path_buf());
            let dependencies = package["dependencies"].as_array().expect("dependencies");
            for dependency in dependencies {
                let used = text(&dependency["name"]);
                users.entry(used).or_default().insert(name.clone());
            }
        }
        Workspace { folders, users }
    }

    /// The crate whose folder holds `file`, a path from the checkout.
    fn crate_of(&self, file: &str) -> Option<&str> {
        let file = Path::new(file);
        // A crate's folder may hold another's: the deepest one owns the file.
        (self.folders.iter())
            .filter(|(_, folder)| file.starts_with(folder))
            .max_by_key(|(_, folder)| folder.components().count())
            .map(|(name, _)| name.as_str())
    }

    /// `crates` and every crate that uses one of them, directly or not.
    fn users_of<'a>(&'a self, crates: BTreeSet<&'a str>) -> BTreeSet<&'a str> {
        let mut found = crates.clone();
        let mut pending: Vec<&str> = crates.into_iter().collect();
        while let Some(name) = pending.pop() {
            for user in self.users.get(name).into_iter().flatten() {
                if found.insert(user) {
                    pending.push(user);
                }
            }
        }
        found
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_change_reaches_the_crates_that_use_its_crate() {
        std::env::set_current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../.."))
            .expect("the checkout exists");
        let workspace = Workspace::read();
        assert_eq!(workspace.crate_of("crates/lower/src/lib.rs"), Some("lower"));
        let test = "crates/driver/peeper/tests/test_programs.rs";
        assert_eq!(workspace.crate_of(test), Some("peeper"));
        assert_eq!(workspace.crate_of("test_programs/constants/a.peep"), None);
        let used = workspace.users_of(BTreeSet::from(["lower"]));
        for user in ["lower", "compile", "peeper", "lsp", "browser"] {
            assert!(used.contains(user), "{user} uses lower");
        }
        for unused in ["lexer", "parser", "dev"] {
            assert!(!used.contains(unused), "{unused} does not use lower");
        }
        // `check` uses `llvm` only in its tests.
        assert!(
            workspace
                .users_of(BTreeSet::from(["llvm"]))
                .contains("check")
        );
    }
}
