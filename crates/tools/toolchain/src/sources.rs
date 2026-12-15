//! Pinning the latest upstream releases in the sources lock, from what
//! GitHub says of each release, so nothing is downloaded.

use std::collections::HashMap;
use std::collections::hash_map::Entry;
use std::path::Path;

use llvm::link::run_tool;
use serde::Deserialize;

use crate::SOURCES_LOCK;
use crate::SourcesLock;
use crate::curl;
use crate::read_json;
use crate::write_json;

/// Each file the sources lock pins: its id, the GitHub repository whose
/// latest release it follows, what that release's tag has before the
/// version, the file's name in the release, `{version}` standing for the
/// version, and the name of the repository's license file.
const SOURCES: [(&str, &str, &str, &str, &str); 5] = [
    (
        "llvm-linux-amd64",
        "llvm/llvm-project",
        "llvmorg-",
        "LLVM-{version}-Linux-X64.tar.xz",
        "LICENSE.TXT",
    ),
    (
        "llvm-linux-arm64",
        "llvm/llvm-project",
        "llvmorg-",
        "LLVM-{version}-Linux-ARM64.tar.xz",
        "LICENSE.TXT",
    ),
    (
        "llvm-darwin-arm64",
        "llvm/llvm-project",
        "llvmorg-",
        "LLVM-{version}-macOS-ARM64.tar.xz",
        "LICENSE.TXT",
    ),
    (
        "llvm-mingw-windows-amd64",
        "mstorsjo/llvm-mingw",
        "",
        "llvm-mingw-{version}-ucrt-x86_64.zip",
        "LICENSE.txt",
    ),
    (
        "llvm-mingw-windows-arm64",
        "mstorsjo/llvm-mingw",
        "",
        "llvm-mingw-{version}-ucrt-aarch64.zip",
        "LICENSE.txt",
    ),
];

/// A GitHub release, as its API gives it.
#[derive(Deserialize)]
struct Release {
    tag_name: String,
    assets: Vec<ReleaseFile>,
}

#[derive(Deserialize)]
struct ReleaseFile {
    name: String,
    browser_download_url: String,
    size: u64,
    /// `sha256:<hex>`.
    digest: Option<String>,
}

/// Pins each source's latest release in the sources lock and prints what
/// changed and what stays behind, a line each, for the pull request; writes
/// the lock only when a version changed.
pub(crate) fn update() -> Result<(), String> {
    let mut lock: SourcesLock = read_json(Path::new(SOURCES_LOCK))?;
    let mut releases = HashMap::new();
    for (_, repository, ..) in SOURCES {
        if let Entry::Vacant(entry) = releases.entry(repository) {
            entry.insert(latest_release(repository)?);
        }
    }
    if pin(&mut lock, &releases)? {
        write_json(Path::new(SOURCES_LOCK), &lock)?;
    }
    Ok(())
}

/// Uses `$GH_TOKEN` for the GitHub API when it is set.
fn latest_release(repository: &str) -> Result<Release, String> {
    let url = format!("https://api.github.com/repos/{repository}/releases/latest");
    let mut request = curl(&url);
    request.args(["--header", "Accept: application/vnd.github+json"]);
    if let Ok(token) = std::env::var("GH_TOKEN") {
        request
            .arg("--header")
            .arg(format!("Authorization: Bearer {token}"));
    }
    let text = run_tool(&mut request)?;
    serde_json::from_slice(&text).map_err(|error| format!("{url}: {error}"))
}

/// Pins each source to its repository's release in `releases`; `true` when a
/// version changed. A source whose file the release does not have keeps its
/// pin, so one machine does not hold back the others. A release that has no
/// source's file, or is older than the one pinned, is an error.
fn pin(lock: &mut SourcesLock, releases: &HashMap<&str, Release>) -> Result<bool, String> {
    let mut changed = false;
    for (id, repository, tag_prefix, file, license) in SOURCES {
        let release = &releases[repository];
        let version = release.tag_name.strip_prefix(tag_prefix).ok_or_else(|| {
            format!(
                "{repository}'s tag {} has no {tag_prefix}",
                release.tag_name
            )
        })?;
        let at = lock.position(id)?;
        let source = &mut lock.assets[at];
        let find = |file: &str| {
            let name = file.replace("{version}", version);
            release.assets.iter().find(|asset| asset.name == name)
        };
        let Some(asset) = find(file) else {
            let has_another = (SOURCES.iter())
                .any(|&(_, other, _, file, _)| other == repository && find(file).is_some());
            if !has_another {
                return Err(format!(
                    "{repository} {version} has none of the files the sources lock pins"
                ));
            }
            println!(
                "- {id}: stays at {}, {version} has no file for it",
                source.version
            );
            continue;
        };
        let sha256 = asset
            .digest
            .as_deref()
            .and_then(|digest| digest.strip_prefix("sha256:"))
            .ok_or_else(|| format!("GitHub gives no sha256 of {}", asset.name))?;
        let order = |version: &str| {
            version
                .split('.')
                .map(str::parse)
                .collect::<Result<Vec<u64>, _>>()
                .map_err(|error| format!("{id} version {version}: {error}"))
        };
        if order(version)? < order(&source.version)? {
            return Err(format!(
                "{repository}'s latest release {version} is older than the {} pinned",
                source.version
            ));
        }
        if source.version != version {
            println!("- {id}: {} → {version}", source.version);
            changed = true;
        }
        source.version = version.to_owned();
        source.url.clone_from(&asset.browser_download_url);
        source.size = asset.size;
        sha256.clone_into(&mut source.sha256);
        source.license_url = format!(
            "https://github.com/{repository}/blob/{}/{license}",
            release.tag_name
        );
    }
    Ok(changed)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn release(tag: &str, files: &[&str]) -> Release {
        Release {
            tag_name: tag.to_owned(),
            assets: (files.iter())
                .map(|name| ReleaseFile {
                    name: (*name).to_owned(),
                    browser_download_url: format!("https://example.com/{name}"),
                    size: 1,
                    digest: Some("sha256:00".to_owned()),
                })
                .collect(),
        }
    }

    /// Pins LLVM 99.1.0 with `llvm_files` over the checkout's lock, and
    /// gives the result with the lock before and after.
    fn pin_llvm(llvm_files: &[&str]) -> (Result<bool, String>, SourcesLock, SourcesLock) {
        let read = || read_json::<SourcesLock>(Path::new(SOURCES_LOCK)).unwrap();
        let mingw = [
            "llvm-mingw-99990101-ucrt-x86_64.zip",
            "llvm-mingw-99990101-ucrt-aarch64.zip",
        ];
        let releases = HashMap::from([
            ("llvm/llvm-project", release("llvmorg-99.1.0", llvm_files)),
            ("mstorsjo/llvm-mingw", release("99990101", &mingw)),
        ]);
        let mut lock = read();
        (pin(&mut lock, &releases), read(), lock)
    }

    #[test]
    fn a_missing_file_holds_back_only_its_machine() {
        let (changed, before, after) = pin_llvm(&[
            "LLVM-99.1.0-Linux-X64.tar.xz",
            "LLVM-99.1.0-Linux-ARM64.tar.xz",
        ]);
        assert_eq!(changed, Ok(true));
        for (before, after) in before.assets.iter().zip(&after.assets) {
            let wanted = match after.id.as_str() {
                "llvm-linux-amd64" | "llvm-linux-arm64" => "99.1.0",
                "llvm-mingw-windows-amd64" | "llvm-mingw-windows-arm64" => "99990101",
                _ => {
                    assert_eq!(after.url, before.url);
                    assert_eq!(after.sha256, before.sha256);
                    &before.version
                }
            };
            assert_eq!(after.version, wanted, "{}", after.id);
        }
    }

    #[test]
    fn a_release_with_none_of_the_files_is_an_error() {
        let (changed, ..) = pin_llvm(&["LLVM-99.1.0-linux-x86_64.tar.xz"]);
        assert_eq!(
            changed,
            Err("llvm/llvm-project 99.1.0 has none of the files the sources lock pins".to_owned())
        );
    }
}
