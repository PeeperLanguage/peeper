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

#[cfg(unix)]
#[test]
fn dumps_preserve_native_file_names() {
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;

    installation("dumps", "bin", |root, compiler| {
        fs::create_dir(root.join("libs")).unwrap();
        let names = [OsStr::from_bytes(b"\xff.peep"), OsStr::new("�.peep")];
        for (value, name) in names.iter().enumerate() {
            let text = format!("fn main() -> i32 {{ return {value}; }}");
            fs::write(root.join(name), text).unwrap();
            let output = Command::new(compiler)
                .current_dir(root)
                .args(["check", "-dump", "mir"])
                .arg(name)
                .output()
                .unwrap();
            assert!(output.status.success(), "{output:?}");
        }
        let dumps = names.map(|name| {
            let file = root
                .join("build/debug/dumps")
                .join(name)
                .with_extension("mir");
            fs::read_to_string(file).unwrap()
        });
        assert_ne!(dumps[0], dumps[1]);
    });
}

#[cfg(windows)]
#[test]
fn verbatim_entry_reads_and_fixes_only_the_dotted_file() {
    installation("verbatim-entry", "bin", |root, compiler| {
        fs::create_dir(root.join("libs")).unwrap();
        let root = root.canonicalize().unwrap();
        let dotted = root.join("app.peep.");
        let other = root.join("app.peep");
        let sibling = "fn main() { let sibling = 2\n}\n";
        fs::write(&other, sibling).unwrap();
        fs::write(&dotted, "fn main() { let dotted = 1\n}\n").unwrap();
        let path = dotted.to_str().unwrap();
        let error = run(compiler, &root, &["check", path], 1);
        run(compiler, &root, &["fix", path], 0);
        assert_eq!(fs::read_to_string(other).unwrap(), sibling, "{error}");
        assert!(error.contains("let dotted = 1"), "{error}");
        assert_eq!(
            fs::read_to_string(&dotted).unwrap(),
            "fn main() { let dotted = 1;\n}\n"
        );
        run(compiler, &root, &["check", path], 0);
        fs::remove_file(dotted).unwrap();
    });
}

#[cfg(windows)]
#[test]
fn long_verbatim_entry_survives_check_and_fix() {
    use std::os::windows::ffi::OsStrExt;

    installation("long-entry", "bin", |root, compiler| {
        fs::create_dir(root.join("libs")).unwrap();
        let mut parent = root.canonicalize().unwrap();
        while parent.as_os_str().encode_wide().count() < 300 {
            parent.push("long-component");
        }
        fs::create_dir_all(&parent).unwrap();
        let file = parent.join("long.peep");
        fs::write(&file, "fn main() { let long = 1\n}\n").unwrap();
        let path = file.to_str().unwrap();
        let error = run(compiler, root, &["check", path], 1);
        assert!(error.contains("let long = 1"), "{error}");
        run(compiler, root, &["fix", path], 0);
        assert_eq!(
            fs::read_to_string(&file).unwrap(),
            "fn main() { let long = 1;\n}\n"
        );
        run(compiler, root, &["check", path], 0);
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
        let error = run(compiler, root, &["build", "-o", "main.peep", "app"], 1);
        assert!(error.contains("a source file"), "{error}");
    });
}

#[cfg(unix)]
#[test]
fn build_keeps_a_source_file_with_the_default_output_name() {
    installation("output-sibling", "bin", |root, compiler| {
        fs::create_dir(root.join("libs")).unwrap();
        fs::write(root.join("app.peep."), "fn main() {}").unwrap();
        let error = run(compiler, root, &["build", "app.peep."], 1);
        assert!(error.contains("a source file"), "{error}");
        assert!(!root.join("app.peep").exists());
        fs::write(root.join("app.peep"), "fn Other() {}").unwrap();
        let error = run(compiler, root, &["build", "app.peep."], 1);
        assert!(error.contains("is reserved for a source file"), "{error}");
        assert_eq!(
            fs::read_to_string(root.join("app.peep")).unwrap(),
            "fn Other() {}"
        );
    });
}

#[test]
fn build_protects_project_inputs_and_allows_replacing_a_binary() {
    installation("output-project", "bin", |root, compiler| {
        fs::create_dir(root.join("libs")).unwrap();
        fs::create_dir(root.join("src")).unwrap();
        fs::write(root.join("peeper.toml"), "name = \"app\"").unwrap();
        fs::write(
            root.join("src/main.peep"),
            "import \"app:util\";\nfn main() {}",
        )
        .unwrap();
        fs::write(root.join("src/util.peep"), "fn Util() {}").unwrap();
        #[cfg(unix)]
        {
            fs::rename(root.join("src/util.peep"), root.join("source-data")).unwrap();
            std::os::unix::fs::symlink("../source-data", root.join("src/util.peep")).unwrap();
        }
        for path in [
            "src/util.peep",
            "peeper.toml",
            #[cfg(unix)]
            "source-data",
        ] {
            let before = fs::read(root.join(path)).unwrap();
            let error = run(compiler, root, &["build", "-o", path, "."], 1);
            assert!(error.contains("would overwrite"), "{error}");
            assert_eq!(fs::read(root.join(path)).unwrap(), before);
        }
        fs::write(root.join("app"), "previous build").unwrap();
        let error = run(compiler, root, &["build", "-o", "app", "."], 1);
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
