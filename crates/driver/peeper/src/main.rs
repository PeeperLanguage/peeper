//! The Peeper compiler command.

mod args;
mod cli;
mod driver;
mod dump;

use std::process::ExitCode;

#[cfg(all(test, any(unix, windows)))]
fn non_unicode_name() -> std::ffi::OsString {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStringExt;
        std::ffi::OsString::from_vec(vec![0xff])
    }
    #[cfg(windows)]
    {
        use std::os::windows::ffi::OsStringExt;
        std::ffi::OsString::from_wide(&[0xd800])
    }
}

fn main() -> ExitCode {
    cli::run()
}
