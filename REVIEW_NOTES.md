# Peeper review notes

All five findings from the targeted CLI, driver and project creation review
are resolved. This was not a full repository audit.

## Temporary executables

`RunDirectory` reserves a fresh directory atomically before linking and
cleans it up after link or launch failure. A cleanup failure no longer hides
an earlier launch error. Tests cover collisions, concurrent directory creation,
partial output and simultaneous launch and cleanup errors.

## Project initialization

`project::create` records newly created files before writing and rolls back in
reverse order on failure. It preserves existing files, rejects a directory in
place of `src/main.peep` and reports cleanup failures alongside the original
error. Tests cover partial writes, blocked paths, preservation and retry.
Rollback requires exclusive access to these paths until the call returns;
it does not provide crash recovery.

## Native paths and arguments

The CLI validates textual options separately from OS-native paths and forwarded
arguments. `SourceFile::disk_path` keeps fix selection and writes distinct even
when two filenames display identically. Standalone output names and linker
staging names preserve native encoding. `build` rejects an output resolving
to the entry file and suggests choosing a different path with `-o`.

## Interpreted output

`run -interpret` stops on a write or flush error and returns 1. Broken pipes
are quiet; other failures name the stream and report the cause when stderr
is writable. Successful output preserves the program's exit code.

## Installation layout

The CLI resolves the executable before checking for `<root>/bin` and a sibling
`libs` directory. Help and argument errors do not require an installation.
Runtime and toolchain checks remain at link time, so checking and interpreting
do not require the native backend.

## Validation

On Windows, 401 tests passed across `source`, `diagnostics`, `project`,
`compile`, `lsp`, `llvm` and `peeper` (libraries, CLI and installation tests).
Formatting and strict Clippy passed for those packages. Validation ran offline.
The bundled native toolchain was absent, so native end-to-end linking was
not tested. The directory conflict's `AlreadyExists` case was simulated on
Windows; Unix-specific tests were not run.
