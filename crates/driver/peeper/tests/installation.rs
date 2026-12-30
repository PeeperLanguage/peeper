use std::fs;
use std::path::Path;
use std::process::Command;

fn installation(name: &str, folder: &str, test: impl FnOnce(&Path, &Path)) {
    let root =
        Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("{name}-{}", std::process::id()));
    let bin = root.join(folder);
    fs::create_dir_all(&bin).unwrap();
    let compiler = bin.join(format!("peeper{}", std::env::consts::EXE_SUFFIX));
    fs::copy(env!("CARGO_BIN_EXE_peeper"), &compiler).unwrap();
    fs::write(root.join("main.peep"), "fn main() -> i32 { return 0; }\n").unwrap();
    test(&root, &compiler);
    fs::remove_dir_all(root).unwrap();
}

fn run(compiler: &Path, root: &Path, args: &[&str], code: i32) -> String {
    let output = Command::new(compiler)
        .current_dir(root)
        .args(args)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(code), "{args:?}: {output:?}");
    String::from_utf8(output.stderr).unwrap()
}

#[test]
fn relocated_compiler_only_needs_its_installation_after_parsing() {
    installation("relocated", "other", |root, compiler| {
        fs::create_dir(root.join("libs")).unwrap();
        run(compiler, root, &["-help"], 0);
        assert!(run(compiler, root, &["-unknown"], 2).contains("usage: peeper"));
        let error = run(compiler, root, &["check", "main.peep"], 1);
        assert!(error.contains("other") && error.contains("bin"), "{error}");
    });
}

#[test]
fn missing_libraries_prevent_initialization() {
    installation("missing-libs", "bin", |root, compiler| {
        let error = run(compiler, root, &["init", "example"], 1);
        assert!(
            error.contains("libs: cannot read installation libraries"),
            "{error}"
        );
        assert!(!root.join("peeper.toml").exists());
    });
}

#[test]
fn libraries_must_be_a_directory() {
    installation("file-libs", "bin", |root, compiler| {
        fs::write(root.join("libs"), "").unwrap();
        let error = run(compiler, root, &["check", "main.peep"], 1);
        assert!(
            error.contains("libs: expected an installation libraries folder"),
            "{error}"
        );
    });
}

#[test]
fn only_linking_needs_native_resources() {
    installation("no-backend", "bin", |root, compiler| {
        fs::create_dir(root.join("libs")).unwrap();
        run(compiler, root, &["check", "main.peep"], 0);
        run(compiler, root, &["run", "-interpret", "main.peep"], 0);
        let error = run(compiler, root, &["build", "main.peep"], 1);
        assert!(error.contains("runtime library is missing"), "{error}");
    });
}
