use std::fmt::Write;
use std::sync::Arc;

use model::program::{Import, Module};
use source::{Owner, SourceFile};

use super::*;

/// The module of `program` at the import path `path`.
fn module_named<'p>(program: &'p Program, path: &str) -> &'p Module {
    let module = program.modules.iter().find(|module| module.path == path);
    module.unwrap_or_else(|| panic!("no module {path}"))
}

/// The paths of `program`'s modules, in its order.
fn order(program: &Program) -> Vec<&str> {
    program
        .modules
        .iter()
        .map(|module| module.path.as_str())
        .collect()
}

/// Writes `files` (paths relative to a new temporary folder) and returns that
/// folder and its packages: "myapp" in src, "core" in libs/core/src.
fn write(test: &str, files: &[(&str, &str)]) -> Project {
    let root = std::env::temp_dir().join(format!("peeper-project-{}-{test}", std::process::id()));
    _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(&root).unwrap();
    for (name, text) in files {
        let file = root.join(name);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    }
    let packages = HashMap::from([
        ("myapp".to_string(), root.join("src")),
        ("core".to_string(), root.join("libs/core/src")),
    ]);
    Project {
        packages,
        entry: Some(root.join("src/main.peep")),
        root,
        name: "myapp".to_string(),
    }
}

/// "module: CODE message" for every diagnostic, sorted.
/// Each diagnostic as the path of the module its first label is in, its
/// code and its message, sorted.
/// The file of `label`, a finding of loading, which is made before modules
/// have ids and so names its file.
fn label_file(label: &diagnostics::Label) -> &SourceFile {
    let Owner::File(file) = &label.at.owner else {
        panic!("a finding of loading names its file");
    };
    file
}

fn messages(program: &Program) -> Vec<String> {
    let module = |d: &Diagnostic| {
        let file = label_file(d.labels.first()?).disk_path();
        Some(program.module_of(file)?.path.as_str())
    };
    let mut out: Vec<String> = program
        .diagnostics
        .iter()
        .map(|d| {
            format!(
                "{}: {} {}",
                module(d).unwrap_or("program"),
                d.code.id,
                d.message
            )
        })
        .collect();
    out.sort();
    out
}

fn imports(program: &Program, module: &Module) -> Vec<String> {
    let path = |import: &Import| &program.modules[import.module.index()].path;
    module
        .imports
        .iter()
        .map(|i| format!("{}={}", i.name().unwrap_or(""), path(i)))
        .collect()
}

/// `..` and `.` are dropped as text, and nothing goes above the root.
#[test]
fn canonical_paths() {
    let here = std::env::current_dir().unwrap();
    for (path, want) in [
        // On Windows a path from the root is on the current drive.
        ("/a/./b/../c", std::path::absolute("/a/c").unwrap()),
        ("/a/b/../../..", std::path::absolute("/").unwrap()),
        ("x/../y", here.join("y")),
    ] {
        assert_eq!(canonical_path(Path::new(path)).unwrap(), want, "{path}");
    }
}

/// A path's text has `/` between its parts; on Windows a `\` is one, and
/// elsewhere a `\` is part of a name and kept.
#[test]
fn path_texts() {
    #[cfg(windows)]
    let (path, want) = (r"C:\a\b.peep", "C:/a/b.peep");
    #[cfg(unix)]
    let (path, want) = (r"/a/b\c.peep", r"/a/b\c.peep");
    assert_eq!(path_text(Path::new(path)), want);
}

#[test]
fn windows_device_imports() {
    // Exercise resolution without ever passing a device name to the filesystem.
    let packages = HashMap::from([("demo".to_string(), PathBuf::from("src"))]);
    assert!(reserved_device("Lpt² .txt".as_ref()));
    assert!(!reserved_device("COM12.peep".as_ref()));
    assert_eq!(
        checked_entry_path(PathBuf::from("src/NUL.peep")).is_err(),
        cfg!(windows)
    );
    assert!(checked_entry_path(PathBuf::from("src/null.peep")).is_ok());
    for path in ["demo:NUL", "demo:dir/conin$.peep", "demo:Lpt² .txt/x"] {
        let result = packages::resolve(&packages, path);
        if cfg!(windows) {
            assert!(
                matches!(
                    result,
                    Err(packages::InvalidImport::Path(message, None))
                        if message.contains("reserved Windows device name")
                ),
                "{path}"
            );
        } else {
            assert!(result.is_ok(), "{path}");
        }
    }
    assert!(packages::resolve(&packages, "demo:auxiliary/COM12").is_ok());
}

/// Editor and filesystem paths share a key unless stripping the verbatim
/// prefix would change the name Windows opens.
#[cfg(windows)]
#[test]
fn canonical_windows_paths() {
    for (path, want) in [
        (r"c:\Work Dir\main.peep", r"C:\Work Dir\main.peep"),
        (r"\\?\C:\a\b", r"C:\a\b"),
        (r"C:/a/./b", r"C:\a\b"),
        (r"\\?\UNC\server\share\x", r"\\server\share\x"),
        (r"\\?\c:\a\x.", r"\\?\C:\a\x."),
        (r"\\?\C:\a \x", r"\\?\C:\a \x"),
        (r"\\?\UNC\server\share\a.\x", r"\\?\UNC\server\share\a.\x"),
        (r"\\?\UNC\server\share\x ", r"\\?\UNC\server\share\x "),
        (r"\\?\C:\console\COM12.peep", r"C:\console\COM12.peep"),
        (r"\\?\C:\auxiliary\null.peep", r"C:\auxiliary\null.peep"),
    ] {
        assert_eq!(
            canonical_path(Path::new(path)).unwrap().as_os_str(),
            std::ffi::OsStr::new(want),
            "{path}"
        );
    }
}

#[cfg(windows)]
#[test]
fn unsupported_windows_entries_stop_before_io() {
    // Never pass these names to metadata, open or write, even on a regression.
    for path in [
        r"C:\src\PRN.peep",
        r"\\?\C:\src\conout$.txt",
        r"\\?\C:\src\COM9.peep",
        r"\\?\C:\src\NUL.peep",
        r"\\?\C:\src\con",
        r"\\?\C:\src\Lpt1 .txt",
        r"\\?\UNC\server\share\COM².peep",
        r"\\?\C:\src\aux.foo.peep",
        r"\\?\GLOBALROOT\Device\example",
        r"\\?\Volume{00000000-0000-0000-0000-000000000000}\app.peep",
        r"\\.\pipe\example",
        r"\\?\UNC\localhost\pipe\example",
        r"\\?\UNC\.\share\example",
        r"\\?\UNC\?\share\example",
    ] {
        let error = canonical_path(Path::new(path)).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::InvalidInput, "{path}");
    }
}

/// A file named from the current folder gets an absolute root, the form
/// `load` gives its files' paths.
#[test]
fn a_single_file_has_an_absolute_root() {
    let project = find(Path::new("src/lib.rs"), Path::new("no-libraries"))
        .unwrap()
        .unwrap();
    let here = std::env::current_dir().unwrap();
    assert_eq!(project.root, here.join("src"));
    assert_eq!(project.entry, Some(here.join("src/lib.rs")));
}

#[test]
fn create_makes_a_project_find_reads() {
    let library = "name = \"core\"\nbuild = \"lib\"\n";
    let root = write(
        "create",
        &[
            ("libs/core/peeper.toml", library),
            ("libs/core/src/global.peep", ""),
        ],
    )
    .root;
    let create = |name| create(&root, name, &root.join("libs"));
    assert_eq!(
        create("my-app").map_err(|e| e.contains(manifest::NAME_RULE)),
        Err(true)
    );
    let taken = "project name `core` is taken by a bundled library";
    assert_eq!(create("core"), Err(taken.to_string()));
    assert!(!root.join(manifest::FILE_NAME).exists());
    assert_eq!(create("hello"), Ok(true));
    let found = find(&root, &root.join("libs")).unwrap().unwrap();
    let main = root.join("src/main.peep");
    assert_eq!(
        (found.name.as_str(), &found.entry),
        ("hello", &Some(main.clone()))
    );
    assert_eq!(std::fs::read_to_string(&main).unwrap(), NEW_PROJECT_MAIN);
    // A second create keeps the project as it is.
    let error = create("other").unwrap_err();
    assert!(error.ends_with("peeper.toml: already exists"), "{error}");
    assert_eq!(
        find(&root, &root.join("libs")).unwrap().unwrap().name,
        "hello"
    );
    // A main.peep already there is kept.
    std::fs::remove_file(root.join(manifest::FILE_NAME)).unwrap();
    std::fs::write(&main, "fn main() {}").unwrap();
    assert_eq!(create("hello"), Ok(false));
    assert_eq!(std::fs::read_to_string(&main).unwrap(), "fn main() {}");
}

/// A library has no entry: each source file of it is loaded, in folders
/// too, imported or not.
#[test]
fn a_library_loads_each_of_its_files() {
    let root = write(
        "library",
        &[
            ("peeper.toml", "name = \"tools\"\nbuild = \"lib\"\n"),
            ("src/a.peep", "fn A() {}"),
            ("src/deep/b.peep", "import \"tools:a\";\nfn B() { a::A(); }"),
            ("src/notes.txt", "not a module"),
        ],
    )
    .root;
    // A link back up is not followed, or each file would load again.
    #[cfg(unix)]
    std::os::unix::fs::symlink(&root, root.join("src/back")).unwrap();
    let project = find(&root, &root.join("libs")).unwrap().unwrap();
    assert_eq!(project.entry, None);
    let program = load(&project, &HashMap::<PathBuf, String>::new(), Load::Fresh);
    assert_eq!(messages(&program), Vec::<String>::new());
    assert_eq!(order(&program), ["tools:a", "tools:deep/b"]);
    assert_eq!(program.entry, None);
}

#[cfg(any(unix, windows))]
#[test]
fn library_keeps_native_names_distinct() {
    #[cfg(unix)]
    use std::os::unix::ffi::OsStrExt;
    #[cfg(windows)]
    use std::os::windows::ffi::OsStringExt;

    let mut project = write("native", &[("src/�.peep", "fn A() {}")]);
    project.entry = None;
    let source = &project.packages["myapp"];
    #[cfg(unix)]
    let native = source.join(std::ffi::OsStr::from_bytes(b"\xff.peep"));
    #[cfg(windows)]
    let native = source
        .join(OsString::from_wide(&[0xd800]))
        .with_extension("peep");
    let text = "import \"myapp:�\" as other;\nfn B() { other::A(); }";
    std::fs::write(&native, text).unwrap();

    let program = load(&project, &HashMap::<PathBuf, String>::new(), Load::Fresh);
    assert_eq!(program.order.len(), 2);
    assert_eq!(messages(&program), Vec::<String>::new());
    let module = program.module_of(&native).unwrap();
    assert_eq!(module.ast.file.text, text);
    assert_eq!(imports(&program, module), ["other=myapp:�"]);
    let unicode = program.module_of(&source.join("�.peep")).unwrap();
    assert_eq!(unicode.ast.file.text, "fn A() {}");
}

/// A library with no files to load is an error, not a clean check: its
/// src folder missing or empty. Its files open in an editor or on a page
/// need no disk.
#[test]
fn a_library_without_files_is_an_error() {
    let root = write(
        "library_without_files",
        &[("peeper.toml", "name = \"tools\"\nbuild = \"lib\"\n")],
    )
    .root;
    let project = find(&root, &root.join("libs")).unwrap().unwrap();
    let none = HashMap::<PathBuf, String>::new();
    let missing = load(&project, &none, Load::Fresh);
    let got = messages(&missing);
    assert!(
        got.len() == 1 && got[0].starts_with("program: M0001 read library: "),
        "{got:?}"
    );
    assert!(!missing.checkable);
    std::fs::create_dir(root.join("src")).unwrap();
    let source = path_text(&root.join("src"));
    let empty = load(&project, &none, Load::Fresh);
    assert_eq!(
        messages(&empty),
        [format!("program: M0001 no source files in {source}")]
    );
    std::fs::remove_dir(root.join("src")).unwrap();
    let open = HashMap::from([(root.join("src/a.peep"), "fn A() {}".to_string())]);
    let program = load(&project, &open, Load::Fresh);
    assert_eq!(messages(&program), Vec::<String>::new());
    assert_eq!(order(&program), ["tools:a"]);
}

/// A bundled library is a folder whose peeper.toml says `build = "lib"`,
/// named by that file, not by its folder. A library project of the same
/// name takes its place, as it is that library being worked on; a program
/// cannot have the name.
#[test]
fn a_bundled_library_is_named_by_its_manifest() {
    let library = "name = \"basics\"\nbuild = \"lib\"\n";
    let root = write(
        "bundled",
        &[
            ("libs/folder/peeper.toml", library),
            ("libs/folder/src/x.peep", ""),
            ("libs/README.md", "a file beside the libraries\n"),
            ("app/peeper.toml", "name = \"app\"\n"),
            ("work/peeper.toml", library),
            ("named/peeper.toml", "name = \"basics\"\n"),
        ],
    )
    .root;
    let libraries = root.join("libs");
    let app = find(&root.join("app"), &libraries).unwrap().unwrap();
    let mut names: Vec<&str> = app.packages.keys().map(String::as_str).collect();
    names.sort_unstable();
    assert_eq!(names, ["app", "basics"]);
    assert_eq!(app.packages["basics"], libraries.join("folder/src"));
    let work = find(&root.join("work"), &libraries).unwrap().unwrap();
    assert_eq!(work.packages["basics"], root.join("work/src"));
    let Ok(Err(problem)) = find(&root.join("named"), &libraries) else {
        panic!("a program took a bundled library's name");
    };
    assert_eq!(problem.code, diagnostics::INVALID_PROJECT_FILE);
    assert!(
        (problem.message).ends_with("project name `basics` is taken by a bundled library"),
        "{}",
        problem.message
    );
}

/// A folder among the bundled libraries that is no library, or a second
/// library of a name, is an error, not left out: every program could miss
/// it.
#[test]
fn a_bad_bundled_library_is_an_error() {
    let library = "name = \"basics\"\nbuild = \"lib\"\n";
    let root = write(
        "bad_bundled",
        &[
            ("program/one/peeper.toml", "name = \"program\"\n"),
            ("plain/one/src/y.peep", ""),
            ("twice/one/peeper.toml", library),
            ("twice/two/peeper.toml", library),
            ("app/peeper.toml", "name = \"app\"\n"),
        ],
    )
    .root;
    let error = |libraries: &str| {
        let Err(error) = find(&root.join("app"), &root.join(libraries)) else {
            panic!("the libraries in {libraries} were taken");
        };
        error
    };
    let program = error("program");
    assert!(
        program.ends_with("a bundled library needs `build = \"lib\"`"),
        "{program}"
    );
    let plain = error("plain");
    assert!(plain.ends_with("no peeper.toml in this folder"), "{plain}");
    let twice = error("twice");
    assert!(twice.ends_with("is a library of this name too"), "{twice}");
}

/// A libraries folder may hold a link to a library's folder, as an
/// installation that links its libraries in does.
#[cfg(unix)]
#[test]
fn a_linked_bundled_library_is_found() {
    let library = "name = \"basics\"\nbuild = \"lib\"\n";
    let root = write(
        "linked_bundled",
        &[
            ("real/basics/peeper.toml", library),
            ("app/peeper.toml", "name = \"app\"\n"),
        ],
    )
    .root;
    std::fs::create_dir_all(root.join("libs")).unwrap();
    std::os::unix::fs::symlink(root.join("real/basics"), root.join("libs/basics")).unwrap();
    let project = find(&root.join("app"), &root.join("libs"))
        .unwrap()
        .unwrap();
    assert!(
        project.packages.contains_key("basics"),
        "{:?}",
        project.packages
    );
}

#[test]
fn loads_nested_imports() {
    let project = write(
        "nested",
        &[
            (
                "src/main.peep",
                "import \"myapp:a\";\nimport \"myapp:b/c\" as c2;\nfn main() {}",
            ),
            ("src/a.peep", "import \"myapp:b/c\";\nfn A() {}"),
            ("src/b/c.peep", "fn C() {}"),
            ("libs/core/src/global.peep", "fn Exit(code: i32) {}"),
        ],
    );
    let program = load(&project, &HashMap::<PathBuf, String>::new(), Load::Fresh);
    assert_eq!(messages(&program), Vec::<String>::new());
    assert_eq!(
        order(&program).join(" "),
        "core:global myapp:b/c myapp:a myapp:main"
    );
    assert_eq!(
        imports(&program, module_named(&program, "myapp:main")),
        ["a=myapp:a", "c2=myapp:b/c", "=core:global"]
    );
    assert!(
        module_named(&program, "core:global").imports.is_empty(),
        "the prelude imports itself"
    );
}

#[test]
fn rejects_a_dot_in_an_imported_file_name() {
    let project = write(
        "dotted",
        &[
            ("src/main.peep", "import \"myapp:a.b.peep\";\nfn main() {}"),
            ("src/a.b.peep", "fn X() {}"),
        ],
    );
    let program = load(&project, &HashMap::<PathBuf, String>::new(), Load::Fresh);
    assert!(!program.checkable);
    assert_eq!(order(&program), ["myapp:main"]);
    assert_eq!(
        messages(&program),
        ["myapp:main: M0003 file name `a.b.peep` cannot contain dots before `.peep`"]
    );

    let file = project.root.join("src/a.b.peep");
    let mut open = HashMap::from([(file.clone(), "fn X() {}")]);
    let both = load(&project, &open, Load::Reuse(&program));
    assert!(!both.checkable);
    assert_eq!(messages(&both), messages(&program));
    let labels = &both.diagnostics[0].labels;
    assert_eq!(labels.len(), 2);
    assert_eq!(label_file(&labels[1]).disk_path(), file);

    open.insert(project.root.join("src/main.peep"), "fn main() {}");
    let edited = load(&project, &open, Load::Reuse(&both));
    assert!(edited.checkable);
    let fresh = load(&project, &open, Load::Fresh);
    assert_eq!(messages(&edited), messages(&fresh));
    assert_eq!(
        messages(&edited),
        ["myapp:a.b: M0003 file name `a.b.peep` cannot contain dots before `.peep`"]
    );
}

#[test]
fn rejects_dotted_file_names_without_an_import() {
    let mut project = write("dotted_library", &[("src/a.b.peep", "fn A() {}")]);
    project.entry = None;
    let file = project.root.join("src/a.b.peep");
    let open = HashMap::from([
        (
            project.root.join("src/v1.2/a.b.peep"),
            "import \"myapp:valid\";",
        ),
        (project.root.join("src/valid.peep"), "fn C() {}"),
    ]);
    let library = load(&project, &open, Load::Fresh);
    assert!(library.checkable);
    assert_eq!(
        imports(&library, module_named(&library, "myapp:v1.2/a.b")),
        ["valid=myapp:valid"]
    );
    assert_eq!(
        messages(&library),
        [
            "myapp:a.b: M0003 file name `a.b.peep` cannot contain dots before `.peep`",
            "myapp:v1.2/a.b: M0003 file name `a.b.peep` cannot contain dots before `.peep`",
        ]
    );
    let standalone = lone_file(file, HashMap::new());
    let program = load(&standalone, &HashMap::<PathBuf, String>::new(), Load::Fresh);
    assert!(program.checkable);
    assert_eq!(
        messages(&program),
        ["a.b: M0003 file name `a.b.peep` cannot contain dots before `.peep`"]
    );
}

#[test]
fn import_errors() {
    let main = [
        r#"import "myapp:missing";"#,
        r#"import "myapp:./x";"#,
        r#"import "myapp:../x";"#,
        r#"import "myapp:";"#,
        r#"import "myapp:C:/x";"#,
        r#"import "myapp:a\\b";"#,
        r#"import "other:x";"#,
        r#"import "x/y";"#,
        r#"import "myapp:x.txt";"#,
        r#"import "myapp:\xff" as wrong;"#,
        r#"import "myapp:\xef\xbf\xbd" as right;"#,
        r#"import "myapp:a";"#,
        r#"import "myapp:c" as a;"#,
        r#"import "myapp:a.peep";"#, // the same module as myapp:a under the same name: kept once
        r#"import "myapp:b";"#,
    ]
    .join("\n");
    let project = write(
        "errors",
        &[
            ("src/main.peep", &main),
            ("src/a.peep", ""),
            ("src/b.peep", "fn f( {"), // a syntax error belongs to b's own diagnostics
            ("src/c.peep", ""),
            ("src/�.peep", ""),
        ],
    );
    let program = load(&project, &HashMap::<PathBuf, String>::new(), Load::Fresh);
    let missing = project.root.join("src/missing.peep");
    let parts =
        "myapp:main: M0003 import path parts cannot be empty, `.` or `..`, or hold `\\` or `:`"
            .to_string();
    let want = [
        format!(
            "myapp:main: M0001 module not found: {}",
            path_text(&missing)
        ),
        "myapp:main: M0003 import path must be valid UTF-8".to_string(),
        "myapp:main: M0003 import path needs a package, such as `myapp:utils/file`".to_string(),
        parts.clone(),
        parts.clone(),
        parts.clone(),
        parts.clone(),
        parts.clone(),
        r#"myapp:main: M0003 invalid import extension ".txt""#.to_string(),
        "myapp:main: M0003 unknown package `other`".to_string(),
        "myapp:main: M0005 import alias already in use".to_string(),
    ];
    let got: Vec<String> = messages(&program)
        .into_iter()
        .filter(|m| m.starts_with("myapp:main: "))
        .collect();
    assert_eq!(got, want);
    assert!(!program.checkable);
    let b = messages(&program)
        .into_iter()
        .find(|m| m.starts_with("myapp:b: "));
    let expected_token = format!("myapp:b: {} ", diagnostics::EXPECTED_TOKEN.id);
    assert!(b.is_some_and(|b| b.starts_with(&expected_token)));
}

/// A missing module's guess is a module next to it, never the module
/// that imports it, which would import itself.
#[test]
fn guesses_a_missing_module_but_not_itself() {
    let main = "import \"myapp:shapez\";\nimport \"myapp:mainn\";\nfn main() {}";
    let project = write(
        "guess",
        &[
            ("src/main.peep", main),
            ("src/shapes.peep", ""),
            ("src/main.n.peep", ""),
        ],
    );
    let program = load(&project, &HashMap::<PathBuf, String>::new(), Load::Fresh);
    let guesses: Vec<&str> = program
        .diagnostics
        .iter()
        .flat_map(|d| d.notes.iter().map(|note| note.text.as_str()))
        .collect();
    assert_eq!(guesses, ["did you mean \"myapp:shapes\"?"]);
}

#[test]
fn reports_imports_at_their_line() {
    let project = write(
        "line",
        &[("src/main.peep", "fn main() {}\nimport \"myapp:missing\";\n")],
    );
    let program = load(&project, &HashMap::<PathBuf, String>::new(), Load::Fresh);
    let main = module_named(&program, "myapp:main");
    assert_eq!(program.diagnostics.len(), 1, "{:?}", messages(&program));
    let label = &program.diagnostics[0].labels[0];
    assert_eq!(main.ast.file.position(label.at.span.start as usize), (2, 1));
}

/// Each place of the import cycles `program` found, as the importer's
/// path and the place's message, then each note.
fn cycle_steps(program: &Program) -> Vec<String> {
    let cycles = program.diagnostics.iter();
    let cycles = cycles.filter(|d| d.code == diagnostics::CYCLIC_IMPORT);
    let steps = |d: &Diagnostic| {
        let importer = |label: &diagnostics::Label| {
            let file = label_file(label).disk_path();
            let path = &program.module_of(file).unwrap().path;
            format!("{path}: {}", label.message)
        };
        let notes = d.notes.iter().map(|note| note.text.clone());
        d.labels
            .iter()
            .map(importer)
            .chain(notes)
            .collect::<Vec<_>>()
    };
    cycles.flat_map(steps).collect()
}

#[test]
fn reports_a_cycle_with_each_import() {
    let project = write(
        "cycle",
        &[
            ("src/main.peep", r#"import "myapp:a";"#),
            ("src/a.peep", r#"import "myapp:b";"#),
            ("src/b.peep", r#"import "myapp:a";"#),
        ],
    );
    let program = load(&project, &HashMap::<PathBuf, String>::new(), Load::Fresh);
    assert_eq!(
        messages(&program),
        ["myapp:a: M0002 modules import each other in a cycle"]
    );
    assert_eq!(
        cycle_steps(&program),
        [
            "myapp:a: `myapp:a` imports `myapp:b`",
            "myapp:b: `myapp:b` imports `myapp:a`, closing the cycle",
        ]
    );
}

/// A cycle through the prelude, closed by a written import of it, is
/// reported once, at that import.
#[test]
fn a_cycle_through_the_prelude_is_reported_once() {
    let project = write(
        "prelude_cycle",
        &[
            ("src/main.peep", "fn main() {}"),
            ("libs/core/src/global.peep", r#"import "core:x";"#),
            ("libs/core/src/x.peep", r#"import "core:global";"#),
        ],
    );
    let program = load(&project, &HashMap::<PathBuf, String>::new(), Load::Fresh);
    assert_eq!(
        cycle_steps(&program),
        [
            "core:global: `core:global` imports `core:x`",
            "core:x: `core:x` imports `core:global`, closing the cycle",
        ]
    );
}

/// The prelude's implicit import has no place; its step is a note.
#[test]
fn a_cycle_through_the_implicit_prelude_import_notes_it() {
    let project = write(
        "implicit_cycle",
        &[
            ("src/main.peep", "fn main() {}"),
            ("libs/core/src/global.peep", r#"import "core:x";"#),
            ("libs/core/src/x.peep", "fn F() {}"),
        ],
    );
    let program = load(&project, &HashMap::<PathBuf, String>::new(), Load::Fresh);
    assert_eq!(
        cycle_steps(&program),
        [
            "core:global: `core:global` imports `core:x`",
            "`core:x` imports `core:global` implicitly, as every module does, closing the cycle",
        ]
    );
}

#[test]
fn redundant_prelude_import() {
    let project = write(
        "prelude",
        &[
            ("src/main.peep", r#"import "core:global";"#),
            ("libs/core/src/global.peep", ""),
        ],
    );
    let program = load(&project, &HashMap::<PathBuf, String>::new(), Load::Fresh);
    assert_eq!(
        messages(&program),
        ["myapp:main: S0004 `core:global` is imported automatically"]
    );
    // the implicit import is kept beside the written one
    assert_eq!(
        imports(&program, module_named(&program, "myapp:main")),
        ["global=core:global", "=core:global"]
    );
}

#[test]
fn a_single_file_cannot_import() {
    let mut project = write(
        "single",
        &[
            ("tool.peep", "import \"myapp:a\";\nfn main() {}"),
            ("libs/core/src/global.peep", ""),
        ],
    );
    project.entry = Some(project.root.join("tool.peep"));
    let program = load(&project, &HashMap::<PathBuf, String>::new(), Load::Fresh);
    assert_eq!(
        messages(&program),
        ["tool: M0003 a single file cannot import; check its project folder instead"]
    );
    assert_eq!(
        imports(&program, module_named(&program, "tool")),
        ["=core:global"],
        "the prelude still comes in"
    );
}

#[test]
fn unreadable_and_non_utf8_entries() {
    let mut project = write("unreadable", &[("src/bad.peep", "fn \u{0} main")]);
    std::fs::write(project.root.join("src/bad.peep"), b"fn \xff main() {}").unwrap();
    let program = load(&project, &HashMap::<PathBuf, String>::new(), Load::Fresh);
    let got = messages(&program);
    assert!(
        got.len() == 1 && got[0].starts_with("program: M0001 read module: "),
        "{got:?}"
    );
    project.entry = Some(project.root.join("src/bad.peep"));
    let program = load(&project, &HashMap::<PathBuf, String>::new(), Load::Fresh);
    assert_eq!(
        messages(&program),
        ["myapp:bad: L0001 file is not valid UTF-8"]
    );
}

/// A long chain of imports is ordered, not a stack overflow.
#[test]
fn orders_a_long_import_chain() {
    const DEPTH: usize = 5000;
    let project = write("chain", &[]);
    let mut open_files: HashMap<PathBuf, String> = (0..DEPTH)
        .map(|i| {
            let file = project.root.join(format!("src/m{i}.peep"));
            (file, format!("import \"myapp:m{}\";", i + 1))
        })
        .collect();
    open_files.insert(
        project.root.join(format!("src/m{DEPTH}.peep")),
        String::new(),
    );
    open_files.insert(
        project.root.join("src/main.peep"),
        "import \"myapp:m0\";".to_string(),
    );
    let program = load(&project, &open_files, Load::Fresh);
    assert_eq!(messages(&program), Vec::<String>::new());
    assert_eq!(order(&program).last(), Some(&"myapp:main"));
}

/// A wide, deep project; the order must be the same every run.
#[test]
fn loads_many_modules_in_a_stable_order() {
    let mut files = vec![("libs/core/src/global.peep".to_string(), String::new())];
    let mut main = String::new();
    for i in 0..200 {
        _ = writeln!(main, "import \"myapp:m{i}\";");
        let mut module = String::new();
        for j in i + 1..(i + 4).min(200) {
            _ = writeln!(module, "import \"myapp:m{j}\";");
        }
        module.push_str("fn f() {}\n");
        files.push((format!("src/m{i}.peep"), module));
    }
    files.push(("src/main.peep".to_string(), main));
    let files: Vec<(&str, &str)> = files
        .iter()
        .map(|(n, t)| (n.as_str(), t.as_str()))
        .collect();
    let project = write("many", &files);
    let first = load(&project, &HashMap::<PathBuf, String>::new(), Load::Fresh);
    assert!(messages(&first).is_empty());
    assert_eq!(first.modules.len(), 202);
    for (index, module) in first.modules.iter().enumerate() {
        for import in &module.imports {
            assert!(
                import.module.index() < index,
                "{} before {}",
                module.path,
                first.modules[import.module.index()].path
            );
        }
    }
    for _ in 0..5 {
        assert_eq!(
            order(&load(
                &project,
                &HashMap::<PathBuf, String>::new(),
                Load::Fresh
            )),
            order(&first),
            "order differs between runs"
        );
    }
}

#[test]
fn open_files_win_over_disk() {
    let project = write(
        "open",
        &[
            ("src/main.peep", "import \"myapp:a\";\nfn main() {}"),
            ("src/a.peep", "fn A( {"),
        ],
    );
    let open_files = HashMap::from([
        (
            project.root.join("src/a.peep"),
            "import \"myapp:b\";\nfn A() {}".to_string(),
        ),
        (project.root.join("src/b.peep"), "fn B() {}".to_string()), // not on disk
    ]);
    let program = load(&project, &open_files, Load::Fresh);
    assert_eq!(messages(&program), Vec::<String>::new());
    assert_eq!(module_named(&program, "myapp:b").ast.file.text, "fn B() {}");
}

/// A file whose text is as in the previous load keeps its tree and its
/// entries; one changed on disk or in an editor is parsed again.
#[test]
fn keeps_the_trees_of_unchanged_files() {
    let main = "import \"myapp:a\";\nimport \"myapp:b\";\nimport \"myapp:c\";\nfn main() {}";
    let project = write(
        "kept",
        &[
            ("src/main.peep", main),
            ("src/a.peep", "fn A() {}"),
            ("src/b.peep", "fn B() {}"),
            ("src/c.peep", "fn C() {}"),
        ],
    );
    let first = load(&project, &HashMap::<PathBuf, String>::new(), Load::Fresh);
    assert_eq!(messages(&first), Vec::<String>::new());
    std::fs::write(project.root.join("src/a.peep"), "fn A() { }").unwrap();
    let open = HashMap::from([
        (project.root.join("src/b.peep"), "fn B() {}".to_string()), // as on disk
        (project.root.join("src/c.peep"), "fn C() { }".to_string()),
    ]);
    let second = load(&project, &open, Load::Reuse(&first));
    let kept = |path| {
        let (old, new) = (module_named(&first, path), module_named(&second, path));
        let same_entries = Arc::ptr_eq(&old.declarations, &new.declarations);
        assert_eq!(Arc::ptr_eq(&old.ast, &new.ast), same_entries, "{path}");
        same_entries
    };
    assert!(kept("myapp:main") && kept("myapp:b"));
    assert!(!kept("myapp:a") && !kept("myapp:c"));
    assert_eq!(module_named(&second, "myapp:c").ast.file.text, "fn C() { }");
}

/// A file whose stamp is the same is not read again, so a write that keeps
/// its size and modified time goes unseen; while that time is recent, a write
/// within the same tick of the clock could keep it, so the file is read.
#[test]
fn a_file_with_the_same_stamp_is_not_read_again() {
    let main = "import \"myapp:a\";\nimport \"myapp:b\";\nfn main() {}";
    let project = write(
        "stamp",
        &[
            ("src/main.peep", main),
            ("src/a.peep", "fn A() {}"),
            ("src/b.peep", "fn B() {}"),
        ],
    );
    let now = std::time::SystemTime::now();
    let old = now - std::time::Duration::from_secs(60);
    let recent = now - std::time::Duration::from_millis(500);
    let rewrite = |name: &str, text: &str, modified| {
        let file = project.root.join(name);
        std::fs::write(&file, text).unwrap();
        let file = std::fs::File::options().write(true).open(file).unwrap();
        file.set_modified(modified).unwrap();
    };
    rewrite("src/a.peep", "fn A() {}", old);
    rewrite("src/b.peep", "fn B() {}", recent);
    let none = HashMap::<PathBuf, String>::new();
    let first = load(&project, &none, Load::Fresh);
    rewrite("src/a.peep", "fn X() {}", old);
    rewrite("src/b.peep", "fn Y() {}", recent);
    let second = load(&project, &none, Load::Reuse(&first));
    assert_eq!(module_named(&second, "myapp:a").ast.file.text, "fn A() {}");
    assert_eq!(module_named(&second, "myapp:b").ast.file.text, "fn Y() {}");
}

/// A file that gave a diagnostic is parsed again, so it gives it again, even
/// one whose tree has every token.
#[test]
fn an_unchanged_file_reports_again() {
    let project = write(
        "again",
        &[
            ("src/main.peep", "import \"myapp:a\";\nfn main() {}"),
            ("src/a.peep", "fn A() {\n    let a = 1\n    let b = 2;\n}"),
        ],
    );
    let none = HashMap::<PathBuf, String>::new();
    let first = load(&project, &none, Load::Fresh);
    assert!(module_named(&first, "myapp:a").ast.complete);
    let got = messages(&first);
    assert!(
        got == ["myapp:a: P0002 expected `;`, found `let`"],
        "{got:?}"
    );
    assert_eq!(
        messages(&load(&project, &none, Load::Reuse(&first))),
        messages(&first)
    );
}

/// An unread or non-UTF-8 file's text is not what it was read from: a later
/// file with that text is parsed, not given the old tree.
#[test]
fn an_unread_file_is_parsed_once_readable() {
    let mut project = write("unread", &[]);
    let bad = project.root.join("src/bad.peep");
    std::fs::create_dir_all(&bad).unwrap(); // a folder reads as an error
    project.entry = Some(bad.clone());
    let none = HashMap::<PathBuf, String>::new();
    let unread = load(&project, &none, Load::Fresh);
    std::fs::remove_dir(&bad).unwrap();
    std::fs::write(&bad, "").unwrap();
    let empty = load(&project, &none, Load::Reuse(&unread));
    assert_eq!(messages(&empty), Vec::<String>::new());
    assert!(module_named(&empty, "myapp:bad").ast.complete);

    std::fs::write(&bad, b"fn \xff() {}").unwrap();
    let not_utf8 = load(&project, &none, Load::Fresh);
    let text = &module_named(&not_utf8, "myapp:bad").ast.file.text;
    std::fs::write(&bad, text).unwrap();
    let read = load(&project, &none, Load::Reuse(&not_utf8));
    let got = messages(&read);
    assert!(
        got.len() == 1 && got[0].starts_with("myapp:bad: L"),
        "the replacement character is reported: {got:?}"
    );
}

/// Imports are resolved on every load: an unchanged importer whose module
/// is gone reports it.
#[test]
fn an_unchanged_importer_reports_a_deleted_module() {
    let project = write(
        "deleted",
        &[
            ("src/main.peep", "import \"myapp:a\";\nfn main() {}"),
            ("src/a.peep", "fn A() {}"),
        ],
    );
    let none = HashMap::<PathBuf, String>::new();
    let first = load(&project, &none, Load::Fresh);
    std::fs::remove_file(project.root.join("src/a.peep")).unwrap();
    let second = load(&project, &none, Load::Reuse(&first));
    let got = messages(&second);
    assert!(
        got.len() == 1 && got[0].starts_with("myapp:main: M0001 module not found"),
        "{got:?}"
    );
}

/// Every test program loaded again, with its first load as the previous one,
/// gives the same diagnostics, and keeps each tree that gave none.
#[test]
fn every_test_program_loads_the_same_twice() {
    let projects =
        std::env::temp_dir().join(format!("peeper-project-twice-{}", std::process::id()));
    let libraries = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../_builtin_library");
    let none = HashMap::<PathBuf, String>::new();
    let mut kept = 0;
    for program in test_programs::all() {
        let folder = projects.join(&program.name);
        program.write_project(&folder);
        let project = find(&folder, &libraries).unwrap().unwrap();
        let first = load(&project, &none, Load::Fresh);
        let second = load(&project, &none, Load::Reuse(&first));
        let full = |program: &Program| {
            let all = program.diagnostics.iter();
            all.map(|d| format!("{} {}", d.code.id, d.full_message()))
                .collect::<Vec<_>>()
        };
        assert_eq!(full(&second), full(&first), "{}", program.name);
        assert_eq!(order(&second), order(&first), "{}", program.name);
        let reported: HashSet<&Path> = (first.diagnostics.iter())
            .flat_map(|d| &d.labels)
            .map(|label| label_file(label).disk_path())
            .collect();
        for (old, new) in first.modules.iter().zip(&second.modules) {
            if old.ast.complete && !reported.contains(old.ast.file.disk_path()) {
                assert!(Arc::ptr_eq(&old.ast, &new.ast), "{}", old.path);
                kept += 1;
            }
        }
    }
    _ = std::fs::remove_dir_all(&projects);
    assert!(kept > 300, "only {kept} trees kept");
}

#[test]
fn path_of_a_file() {
    let project = write("path", &[]);
    assert_eq!(
        import_path_of(&project, &project.root.join("src/deep/x.peep")),
        ("myapp:deep/x".to_string(), true)
    );
    assert_eq!(
        import_path_of(&project, &project.root.join("tool.peep")),
        ("tool".to_string(), false)
    );
    let (path, file) = packages::resolve(&project.packages, "myapp:v1.2/b.peep").unwrap();
    assert_eq!(path, "myapp:v1.2/b");
    assert_eq!(file, project.root.join("src/v1.2/b.peep"));
}

/// A declaration's key, its declared path and which of the declarations
/// with that path it is, keeps one slot while loads follow each other: a
/// declaration moved keeps its slot, a new one takes a new slot, and one
/// removed and written again takes its own back, so the same text always
/// gives the same slots.
#[test]
fn a_key_keeps_its_slot_while_loads_follow_each_other() {
    let load = |text: &str, previous: Option<(&model::entries::Declarations, &SourceFile)>| {
        let file = Arc::new(SourceFile::new("main.peep", text));
        let (tree, _) = parser::parse(&file);
        let entries = entries::module_entries(&tree);
        (
            model::entries::Declarations::new(entries, &file, previous),
            file,
        )
    };
    let slots = |(declarations, file): &(model::entries::Declarations, Arc<SourceFile>)| {
        let in_order = declarations.in_order();
        in_order
            .map(|(slot, entry)| (entry.declared_path(file), slot))
            .collect::<Vec<_>>()
    };
    let first = load("fn Ten() {}\nfn Two() {}\nfn Two() {}\n", None);
    let second = load("fn Ten() {}\n", Some((&first.0, &first.1)));
    let third = load(
        "fn Zero() {}\nfn Two() {}\nfn Two() {}\nfn Ten() {}\n",
        Some((&second.0, &second.1)),
    );
    let expected = [("Zero", 3), ("Two", 1), ("Two", 2), ("Ten", 0)];
    let expected = expected.map(|(path, slot)| (path.to_string(), slot));
    assert_eq!(slots(&third), expected);
}

#[test]
fn create_rolls_back_when_source_is_blocked() {
    let root = write("create-source-blocked", &[("src", "keep")]).root;
    let source = root.join(SOURCE_FOLDER);
    let manifest = root.join(manifest::FILE_NAME);
    let error = create(&root, "hello", &root.join("libs")).unwrap_err();
    assert!(error.contains(&source.display().to_string()), "{error}");
    assert!(!manifest.exists());
    assert_eq!(std::fs::read_to_string(&source).unwrap(), "keep");
    std::fs::remove_file(&source).unwrap();
    assert_eq!(create(&root, "hello", &root.join("libs")), Ok(true));
}

#[test]
fn create_rejects_a_directory_in_place_of_main() {
    let root = write("create-blocked-main", &[("src/main.peep/keep", "keep")]).root;
    let main = entry(&root.join(SOURCE_FOLDER));
    let libraries = root.join("libs");
    let error = create(&root, "hello", &libraries).unwrap_err();
    assert!(error.contains(&main.display().to_string()), "{error}");
    assert!(!root.join(manifest::FILE_NAME).exists());
    assert_eq!(std::fs::read_to_string(main.join("keep")).unwrap(), "keep");
    std::fs::rename(main, root.join("saved")).unwrap();
    assert_eq!(create(&root, "hello", &libraries), Ok(true));
}

fn before_main<'a>(manifest: &'a Path, source: &'a Path) -> Initialization<'a> {
    use std::io::Write;

    let mut init = Initialization::default();
    assert!(
        init.write_new(manifest, |file| file.write_all(b"complete"))
            .unwrap()
    );
    init.create_source(source).unwrap();
    init
}

fn partial_write(file: &mut std::fs::File) -> std::io::Result<()> {
    use std::io::Write;

    file.write_all(b"partial").unwrap();
    Err(std::io::Error::other("injected write failure"))
}

#[test]
fn create_rolls_back_partial_writes_and_allows_retry() {
    for (fail_at, existing) in [
        (manifest::FILE_NAME, true),
        ("src/main.peep", true),
        ("src/main.peep", false),
    ] {
        let root = write(
            "create-partial",
            if existing {
                &[("src/keep.peep", "keep")]
            } else {
                &[]
            },
        )
        .root;
        let manifest = root.join(manifest::FILE_NAME);
        let source = root.join(SOURCE_FOLDER);
        let failed = root.join(fail_at);
        let mut init = if failed == manifest {
            Initialization::default()
        } else {
            before_main(&manifest, &source)
        };
        let error = init.write_new(&failed, partial_write).unwrap_err();
        assert_eq!(
            error,
            format!("{}: injected write failure", failed.display())
        );
        assert!(!manifest.exists());
        assert!(!entry(&source).exists());
        if existing {
            assert_eq!(
                std::fs::read_to_string(source.join("keep.peep")).unwrap(),
                "keep"
            );
        } else {
            assert!(!source.exists());
        }
        assert_eq!(create(&root, "hello", &root.join("libs")), Ok(true));
    }
}

#[test]
fn create_rolls_back_when_main_cannot_be_opened() {
    for existing in [false, true] {
        let root = write("create-main-open", &[]).root;
        let source = root.join(SOURCE_FOLDER);
        let manifest = root.join(manifest::FILE_NAME);
        let main = source.join("missing/main.peep");
        if existing {
            std::fs::create_dir(&source).unwrap();
        }
        let mut init = before_main(&manifest, &source);
        let error = init
            .write_new(&main, |_| panic!("missing parent"))
            .unwrap_err();
        assert!(
            error.starts_with(&format!("{}: ", main.display())),
            "{error}"
        );
        assert!(!manifest.exists());
        assert_eq!(source.is_dir(), existing);
        assert_eq!(create(&root, "hello", &root.join("libs")), Ok(true));
    }
}

#[test]
fn create_keeps_original_error_and_continues_after_cleanup_failure() {
    let root = write("create-cleanup", &[]).root;
    let source = root.join(SOURCE_FOLDER);
    let manifest = root.join(manifest::FILE_NAME);
    let main = entry(&source);
    let keep = source.join("keep.peep");
    let mut init = before_main(&manifest, &source);
    std::fs::write(&keep, "keep").unwrap();
    let error = init.write_new(&main, partial_write).unwrap_err();
    let prefix = format!(
        "{}: injected write failure; could not remove {}: ",
        main.display(),
        source.display()
    );
    assert!(error.starts_with(&prefix), "{error}");
    assert_eq!(std::fs::read_to_string(keep).unwrap(), "keep");
    assert!(!main.exists());
    assert!(!manifest.exists());
    assert_eq!(create(&root, "hello", &root.join("libs")), Ok(true));
}
