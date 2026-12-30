use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

struct Fixture(PathBuf);

impl Drop for Fixture {
    fn drop(&mut self) {
        if let Err(error) = fs::remove_dir_all(&self.0)
            && !std::thread::panicking()
        {
            panic!("cannot remove {}: {error}", self.0.display());
        }
    }
}

fn installation(name: &str, folder: &str, test: impl FnOnce(&Path, &Path)) {
    let parent = Path::new(env!("CARGO_TARGET_TMPDIR"));
    fs::create_dir_all(parent).unwrap();
    let mut attempt = 0;
    let fixture = loop {
        let path = parent.join(format!("{name}-{}-{attempt}", std::process::id()));
        match fs::create_dir(&path) {
            Ok(()) => break Fixture(path),
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => attempt += 1,
            Err(error) => panic!("{}: {error}", path.display()),
        }
    };
    let root = &fixture.0;
    let bin = root.join(folder);
    fs::create_dir(&bin).unwrap();
    let compiler = bin.join(format!("peeper{}", std::env::consts::EXE_SUFFIX));
    fs::copy(env!("CARGO_BIN_EXE_peeper"), &compiler).unwrap();
    fs::write(root.join("main.peep"), "fn main() -> i32 { return 0; }\n").unwrap();
    test(root, &compiler);
}

fn run(compiler: &Path, root: &Path, args: &[&str], code: i32) -> String {
    let output = Command::new(compiler)
        .current_dir(root)
        .args(args)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(code), "{args:?}: {output:?}");
    String::from_utf8(if code == 0 {
        output.stdout
    } else {
        output.stderr
    })
    .unwrap()
}

#[test]
fn relocated_compiler_only_needs_its_installation_after_parsing() {
    installation("relocated", "other", |root, compiler| {
        fs::create_dir(root.join("libs")).unwrap();
        assert!(run(compiler, root, &["-help"], 0).starts_with("usage: peeper"));
        assert!(run(compiler, root, &["-unknown"], 2).contains("usage: peeper"));
        let error = run(compiler, root, &["check", "main.peep"], 1);
        assert!(
            error
                .trim_end()
                .ends_with(": not in a bin folder of an installation"),
            "{error}"
        );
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
fn build_rejects_output_that_would_replace_the_input() {
    installation("output-conflict", "bin", |root, compiler| {
        fs::create_dir(root.join("libs")).unwrap();
        let input = root.join("app");
        let text = "fn main() {}\n";
        fs::write(&input, text).unwrap();
        for args in [
            ["build", "-target", "i686-linux", "app"],
            ["build", "-o", "./app", "app"],
        ] {
            let error = run(compiler, root, &args, 1);
            assert!(error.contains("would overwrite the entry file"), "{error}");
            assert_eq!(fs::read_to_string(&input).unwrap(), text);
        }
        let error = run(compiler, root, &["build", "-o", "other", "app"], 1);
        assert!(error.contains("runtime library is missing"), "{error}");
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
