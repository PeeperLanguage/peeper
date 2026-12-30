//! The language server for `peeper lsp` and the browser. It tracks open
//! files, schedules checks and publishes diagnostics and fixes. It checks
//! on open, save and close, and after typing pauses (`DEBOUNCE`).
//!
//! `project` loads the program and `compile` checks it. The server gives
//! `editor` current text for cursor queries and current checked results
//! for references, highlights, rename and semantic tokens.

mod checked;
mod convert;
pub mod server;

use std::collections::HashMap;
use std::error::Error;
use std::path::Path;
use std::time::{Duration, Instant};

use lsp_server::{Connection, Message};
use machine::Machine;

use crate::server::Server;

type BoxError = Box<dyn Error + Send + Sync>;

/// How long typing must pause before changed files are checked: a check per
/// keystroke costs more than it shows (gopls waits the same way, its
/// `diagnosticsDelay`).
const DEBOUNCE: Duration = Duration::from_millis(200);

/// Serves the editor on stdin and stdout until it shuts the server down,
/// checking for the host. `libraries` holds the bundled libraries, as for
/// `project::find`.
pub fn serve(libraries: &Path) -> Result<(), BoxError> {
    let target = Machine::host()?;
    let (connection, io_threads) = Connection::stdio();
    serve_connection(connection, libraries, target)?;
    io_threads.join()?;
    Ok(())
}

/// Serves `connection` until the client says `exit`: sends what the
/// server gives back for each message, and checks the pending files once
/// the server's deadline passes. It takes the connection so it drops on
/// return, which lets the IO threads end before `serve` joins them.
fn serve_connection(
    connection: Connection,
    libraries: &Path,
    target: &'static Machine,
) -> Result<(), BoxError> {
    let packages = project::bundled_libraries(libraries)?;
    let mut server = Server::new(target, packages, HashMap::new());
    loop {
        let wait =
            (server.deadline).map(|deadline| deadline.saturating_duration_since(Instant::now()));
        let message = match wait {
            None => connection.receiver.recv().ok(),
            Some(wait) => match connection.receiver.recv_timeout(wait) {
                Ok(message) => Some(message),
                Err(error) if error.is_timeout() => {
                    for message in server.check_pending() {
                        connection.sender.send(message)?;
                    }
                    continue;
                }
                Err(_) => None,
            },
        };
        let Some(message) = message else {
            return Ok(()); // the client is gone
        };
        if let Message::Notification(notification) = &message
            && notification.method == "exit"
        {
            return Ok(());
        }
        for message in server.receive(message) {
            connection.sender.send(message)?;
        }
    }
}

/// A text the server reads in place of the disk: a file open in the editor,
/// with the version the editor gave that text, which a quick fix names so
/// the editor refuses it once the text moves on; or, on a page, a bundled
/// library's file, which no editor opened and has no version.
struct HeldText {
    text: String,
    version: Option<i32>,
}

/// `project::load` reads a held text.
impl AsRef<str> for HeldText {
    fn as_ref(&self) -> &str {
        &self.text
    }
}

#[cfg(test)]
mod tests;
