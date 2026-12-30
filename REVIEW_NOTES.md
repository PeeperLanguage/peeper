# Peeper review notes

Scope: targeted static reading of README.md, the CLI and driver, and project creation. This is not a full repository audit. No tests were run and no source code was changed. Findings below are candidates to verify.

## Temporary executable path is predictable
~~`crates/driver/peeper/src/driver.rs:184-194` builds the `run` executable in the system temporary directory using only the process ID and target suffix. The path is not exclusively reserved before linking. A stale or conflicting entry can interfere, particularly in a shared temporary directory. A link failure returns before cleanup, and removal errors are ignored.
Consider creating a private, unique temporary directory atomically and using a cleanup guard across all exit paths. Test pre-existing entries, link failure, cleanup failure, and concurrent runs.~~

## Partial project initialization
`crates/driver/project/src/lib.rs:187-200` creates and writes the manifest before creating the source directory and main file. If a later operation fails, the manifest remains; a retry then reports that it already exists. A failed write can also leave a newly created partial file.
Consider staging or rolling back only artifacts created by this invocation, while preserving pre-existing files. Add failure-injection tests for directory and file creation and for retry behavior.

## Non-Unicode arguments can panic
`crates/driver/peeper/src/cli.rs:14` collects `std::env::args()` into strings, and `args.rs:78` parses strings. An OS argument that is not valid Unicode can cause a panic before a useful diagnostic, including a path or an argument intended for the program being run.
Consider `args_os`, keeping paths and forwarded arguments as OS strings while validating textual flags separately. Add a platform-specific test with a non-Unicode argument.

## Interpreted output errors are discarded
`crates/driver/peeper/src/driver.rs:214-222` ignores errors from writing and flushing interpreted stdout and from writing stderr, then returns the interpreted program's exit code. Output can be lost while the command appears successful.
Define the intended broken-pipe behavior and propagate or report other write failures. Test with a writer that fails after a partial write.

## Installation root is inferred but not validated
`crates/driver/peeper/src/driver.rs:298-313` canonicalizes the executable and takes its grandparent as the installation root. It does not check that the parent is `bin` or that expected resources exist. If a binary is relocated or launched outside the documented layout, errors may appear later as missing libraries or toolchains instead of identifying the layout problem.
Consider validating the expected layout or supporting an explicit root, with tests for a relocated binary and missing resources. This may be an intentional deployment constraint; verify before changing it.
