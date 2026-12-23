//! Pinned C toolchain shelf: resolution, on-demand SHA-256-verified HTTPS fetch, and
//! concurrency-safe atomic unpack into `<home>/.blaze/toolchain/clang/<sha256>` (D69, #2916).
//!
//! One home (rule 30) for everything that ensures the host's pinned clang shelf exists:
//! - [`resolve_shelf_paths`] / [`resolve_shelf_paths_in_table`]: pure path resolution from
//!   `tools/pins/clang.json` (`<home>/.blaze/toolchain/clang/<sha256>`, download URL, archive top dir).
//! - [`ensure_clang_shelf`] / [`ensure_clang_shelf_at_root`]: idempotent fast-path hit when
//!   the shelf already exists with every required member; crisp actionable refusal under
//!   [`ShelfMode::Offline`] naming `blaze warm-toolchain` and the exact expected shelf path
//!   (never falling back to an ambient host compiler, rule 3); on-demand streamed HTTPS fetch
//!   via `blaze-http` (`clang-fetch` feature) with exact byte-count + SHA-256 verification
//!   BEFORE unpacking, per-member SHA-256 verification via `blaze_build_script::shelf_pins`,
//!   and atomic staging directory + rename safe under concurrent processes.
//! - [`ensure_shelf_with`]: the exact same state machine over injectable [`ArchiveFetcher`] and
//!   [`ArchiveUnpacker`] seams so tests prove the real code path without hitting GitHub.

#![blaze::host_glue]

use core::fmt;
use core::sync::atomic::{AtomicU64, Ordering};
use core::time::Duration;
use std::collections::BTreeSet;
use std::fs::{self, File, OpenOptions};
use std::io::{self, BufWriter, Read as _, Write as _};
use std::path::{Component, Path, PathBuf};
use std::process::Stdio;
use std::string::String as OwnedStr;
use std::sync::OnceLock;

use blaze_build_script::shelf_pins;
use blaze_build_script::toolchain::{self, ClangPin, Sysroot};
use blaze_core::wait::{Clock as _, Deadline, Monotonic, sleep_until};
use blaze_own::{Alloc, Heap};
use blaze_pins::{CLANG_JSON, CLANG_PATH};

use crate::guarded::Scratch;
use crate::native_setting::SHELF_DIR;

/// Per-process monotonic sequence so concurrent downloads/unpacks in the same process never
/// collide on temporary `.part` or `.stage-*` names.
static STAGE_SEQ: AtomicU64 = AtomicU64::new(0);

/// Default per-chunk read buffer when streaming archive or shelf member bytes for hashing.
const HASH_BUF_BYTES: usize = 64 * 1024;

// SHA-256 encodes the message length in bits in one u64.
const MAX_SHA256_BYTES: u64 = u64::MAX / 8;

/// Buffered write chunk size when writing a downloaded archive `.part` file.
const WRITE_BUF_BYTES: usize = 256 * 1024;

/// Maximum time an `ArchiveUnpacker` (`tar -xJf`) call may take before being killed (rule 18).
const UNPACK_DEADLINE: Duration = Duration::from_secs(10 * 60);

/// Poll interval while waiting for `tar` to finish under [`UNPACK_DEADLINE`].
const UNPACK_POLL_STEP: Duration = Duration::from_millis(50);

/// Maximum time `tar --version` may take when detecting GNU vs BSD tar flavor (rule 18).
const TAR_PROBE_DEADLINE: Duration = Duration::from_secs(5);

/// Maximum stderr/stdout bytes kept from a `tar --version` probe (rule 18).
const MAX_TAR_STDERR_BYTES: usize = 8 * 1024;

/// Maximum symlink resolution hops allowed when extracting dangling symlink targets from a
/// verified LLVM archive (rule 18).
const MAX_SYMLINK_HOPS: usize = 8;

// Bound the breadth of each staging walk as well as the number of extraction passes.
const MAX_SHELF_ENTRIES: usize = 65_536;
const MAX_SHELF_PATH_BYTES: usize = 16 * 1024 * 1024;

/// Default `bin/clang.cfg` and `bin/clang++.cfg` content written onto a macOS shelf (D69/D112):
/// selects the shelf's own `lld` linker (`ld64.lld`) instead of an ambient host linker.
pub const MACOS_CLANG_CFG: &str = "-fuse-ld=lld\n-Wno-unused-command-line-argument\n";

/// Whether network access is permitted when the pinned clang shelf is absent (rule 73).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ShelfMode {
    /// Fetch and unpack the pinned archive on demand when absent.
    Online,
    /// Never touch the network; fail loudly naming `blaze warm-toolchain` and the expected path.
    Offline,
}

/// Explicit TLS certificate overrides read at the command edge (rule 75: never read env here).
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct TlsCertPlaces<'a> {
    pub cert_file: Option<&'a str>,
    pub cert_dir: Option<&'a str>,
}

/// Resolved shelf locations and pin metadata for one host target.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ShelfPaths<'t> {
    /// `<home>/.blaze/toolchain/clang`
    pub root: std::string::String,
    /// `<home>/.blaze/toolchain/clang/<sha256>`
    pub dir: std::string::String,
    /// 64-character lowercase hex SHA-256 of the pinned archive.
    pub digest: std::string::String,
    /// Full HTTPS URL of the pinned archive (`<release>/<name>`).
    pub url: std::string::String,
    /// Top-level folder name inside the `.tar.xz` archive (e.g. `LLVM-23.1.4-macOS-ARM64`).
    pub archive_top: std::string::String,
    /// Parsed archive pin row from the pin table.
    pub pin: ClangPin<'t>,
    /// Selected sysroot model from the pin table.
    pub sysroot: Sysroot,
}

/// Outcome of ensuring the pinned clang shelf is present.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum EnsureOutcome {
    /// The complete, pinned shelf was already unpacked on disk (zero network/archive work).
    Hit { shelf_dir: std::string::String },
    /// The pinned archive was verified by size + SHA-256 and atomically unpacked into place.
    Fetched { shelf_dir: std::string::String, bytes: u64 },
    /// A concurrent process published the verified shelf first; our staging dir was cleaned up.
    Raced { shelf_dir: std::string::String },
}

impl EnsureOutcome {
    /// The final canonical-ready shelf directory `<home>/.blaze/toolchain/clang/<sha256>`.
    pub fn shelf_dir(&self) -> &str {
        match self {
            EnsureOutcome::Hit { shelf_dir }
            | EnsureOutcome::Fetched { shelf_dir, .. }
            | EnsureOutcome::Raced { shelf_dir } => shelf_dir.as_str(),
        }
    }
}

/// Why ensuring the pinned clang shelf failed; every variant names the exact host, path, URL, or
/// digest involved (rule 19, zero silent fallbacks).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ClangShelfError {
    /// `tools/pins/clang.json` has no valid row or sysroot for `host`.
    Pin { host: std::string::String, detail: std::string::String },
    /// The shelf is absent and `--offline` forbids network access.
    Offline { shelf_dir: std::string::String, host: std::string::String, digest: std::string::String },
    /// Built without the `clang-fetch` (`blaze-http`) feature.
    NoFetchSupport { shelf_dir: std::string::String, host: std::string::String, url: std::string::String },
    /// A shelf directory already exists on disk (or was unpacked) without a required member.
    Incomplete { shelf_dir: std::string::String, member: &'static str },
    /// HTTPS fetch failed (TLS, driver, non-200 status, timeout, or transport error).
    Http { url: std::string::String, detail: std::string::String },
    /// Downloaded or pre-staged archive failed exact byte-size or SHA-256 verification BEFORE
    /// unpacking; no partial shelf directory was created.
    SizeOrDigestMismatch {
        url: std::string::String,
        expected_size: u64,
        got_size: u64,
        expected_sha256: std::string::String,
        got_sha256: std::string::String,
    },
    /// An extracted program binary failed `tools/pins/clang.json` `shelf_programs` SHA-256 verification;
    /// staging directory was removed and nothing was published.
    MemberPin { member: std::string::String, detail: std::string::String },
    /// Unpacking the verified archive into its staging directory failed; staging was removed.
    Unpack { archive: std::string::String, detail: std::string::String },
    /// Filesystem I/O failure on the shelf root, staging directory, or atomic publish rename.
    Io { path: std::string::String, detail: std::string::String },
}

impl fmt::Display for ClangShelfError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ClangShelfError::Pin { host, detail } => {
                write!(f, "{CLANG_PATH} ({host}): {detail}")
            }
            ClangShelfError::Offline { shelf_dir, host, digest } => write!(
                f,
                "pinned clang toolchain for {host} is not unpacked at {shelf_dir} ({CLANG_PATH} sha256 {digest}) and --offline disables network fetches; run `blaze warm-toolchain` while online to populate the shelf"
            ),
            ClangShelfError::NoFetchSupport { shelf_dir, host, url } => write!(
                f,
                "pinned clang toolchain for {host} is not unpacked at {shelf_dir} and this blaze binary was built without `clang-fetch` (HTTPS) to download {url}; unpack it or run `blaze warm-toolchain` with a network-enabled blaze"
            ),
            ClangShelfError::Incomplete { shelf_dir, member } => write!(
                f,
                "{shelf_dir}/{member}: missing from clang shelf ({CLANG_PATH}); remove the incomplete directory `{shelf_dir}` and run `blaze warm-toolchain` to re-populate it"
            ),
            ClangShelfError::Http { url, detail } => {
                write!(f, "fetching pinned clang toolchain from {url}: {detail}")
            }
            ClangShelfError::SizeOrDigestMismatch {
                url,
                expected_size,
                got_size,
                expected_sha256,
                got_sha256,
            } => write!(
                f,
                "{url}: REFUSED (D69): got {got_size} bytes with sha256 {got_sha256}, but {CLANG_PATH} pins {expected_size} bytes with sha256 {expected_sha256}; partial download removed, nothing was unpacked"
            ),
            ClangShelfError::MemberPin { member, detail } => {
                write!(f, "pinned clang shelf member `{member}` failed verification (shelf-pins): {detail}; staging directory removed")
            }
            ClangShelfError::Unpack { archive, detail } => {
                write!(f, "unpacking verified clang archive {archive}: {detail}; staging directory removed")
            }
            ClangShelfError::Io { path, detail } => {
                write!(f, "clang shelf {path}: {detail}")
            }
        }
    }
}

impl core::error::Error for ClangShelfError {}

/// Resolves the expected clang shelf root, digest directory, archive URL, and pin metadata for
/// `host` under `home` from the compiled-in `tools/pins/clang.json`. Pure (no filesystem or network IO).
pub fn resolve_shelf_paths<'t>(home: &str, host: &'t str) -> Result<ShelfPaths<'t>, ClangShelfError> {
    resolve_shelf_paths_in_table(CLANG_JSON, home, host)
}

/// Resolves the expected clang shelf paths for `host` under an explicit `shelf_root` directory
/// (such as `<home>/.blaze/toolchain/clang`). Pure (no filesystem or network IO).
pub fn resolve_shelf_paths_at_root<'t>(
    pin_table: &'t str,
    shelf_root: &str,
    host: &'t str,
) -> Result<ShelfPaths<'t>, ClangShelfError> {
    if shelf_root.is_empty() {
        return Err(ClangShelfError::Pin { host: host.to_owned(), detail: "empty shelf root".to_owned() });
    }
    let pin = toolchain::clang_pin(pin_table, host).map_err(|error| ClangShelfError::Pin {
        host: host.to_owned(),
        detail: std::format!("{error}"),
    })?;
    let sysroot = toolchain::sysroot(pin_table, host).map_err(|error| ClangShelfError::Pin {
        host: host.to_owned(),
        detail: std::format!("{error}"),
    })?;
    let archive_top = pin
        .name
        .strip_suffix(".tar.xz")
        .filter(|top| !top.is_empty() && !matches!(*top, "." | "..")
            && !top.contains(['/', '\\', ':', '*', '?', '[']) && !top.chars().any(char::is_control))
        .ok_or_else(|| ClangShelfError::Pin {
            host: host.to_owned(),
            detail: std::format!("expected one literal .tar.xz archive name, got `{}`", pin.name),
        })?;
    let digest = std::format!("{}", blaze_hex::Hex(&pin.sha256));
    let root_trimmed = shelf_root.trim_end_matches('/');
    let root = if root_trimmed.is_empty() && shelf_root.starts_with('/') {
        "/".to_owned()
    } else {
        root_trimmed.to_owned()
    };
    let dir = if root == "/" {
        std::format!("/{digest}")
    } else {
        std::format!("{root}/{digest}")
    };
    let url = std::format!("{}/{}", pin.release.trim_end_matches('/'), pin.name);
    Ok(ShelfPaths {
        root,
        dir,
        digest,
        url,
        archive_top: archive_top.to_owned(),
        pin,
        sysroot,
    })
}

/// Resolves the expected clang shelf paths for `host` under `home` from an explicit `pin_table`
/// JSON string (used by tests and [`resolve_shelf_paths`]). Pure (no filesystem or network IO).
pub fn resolve_shelf_paths_in_table<'t>(
    pin_table: &'t str,
    home: &str,
    host: &'t str,
) -> Result<ShelfPaths<'t>, ClangShelfError> {
    if home.is_empty() {
        return Err(ClangShelfError::Pin { host: host.to_owned(), detail: "empty shelf home".to_owned() });
    }
    let trimmed = home.trim_end_matches('/');
    let shelf_root = if trimmed.is_empty() && home.starts_with('/') {
        std::format!("/{SHELF_DIR}")
    } else {
        std::format!("{trimmed}/{SHELF_DIR}")
    };
    resolve_shelf_paths_at_root(pin_table, &shelf_root, host)
}

/// Structural check only. LLVM ships aliases and versioned library links, but their
/// targets must remain beneath a direct shelf directory.
pub fn shelf_complete(shelf_dir: &Path, sysroot: Sysroot) -> Result<(), &'static str> {
    if !fs::symlink_metadata(shelf_dir).map_or(false, |m| m.is_dir()) {
        return Err("bin/clang");
    }
    let root = fs::canonicalize(shelf_dir).map_err(|_| "bin/clang")?;
    match toolchain::shelf_missing_for(sysroot, |member| {
        let Ok(path) = fs::canonicalize(root.join(member)) else { return false };
        path.starts_with(&root) && if member == "lib/clang" { path.is_dir() } else { path.is_file() }
    }) {
        None => Ok(()),
        Some(missing) => Err(missing),
    }
}

enum ShelfSource<'a> {
    Staging(&'a Path),
    ReadOnly(&'a Path),
}

/// Apply the same member pins to a fresh extraction, a cache hit and a concurrent winner.
fn verify_shelf(
    source: ShelfSource<'_>,
    pin_table: &str,
    paths: &ShelfPaths<'_>,
    heap: &'static Heap,
) -> Result<(), ClangShelfError> {
    let dir = match source {
        ShelfSource::Staging(dir) | ShelfSource::ReadOnly(dir) => dir,
    };
    shelf_complete(dir, paths.sysroot).map_err(|member| ClangShelfError::Incomplete {
        shelf_dir: dir.display().to_string(),
        member,
    })?;
    let root = fs::canonicalize(dir).map_err(|err| ClangShelfError::Io {
        path: dir.display().to_string(), detail: err.to_string(),
    })?;
    let programs = shelf_pins::shelf_programs(pin_table, paths.pin.target, heap.alloc()).map_err(|err| {
        ClangShelfError::Pin { host: cat_str(&[paths.pin.target]), detail: err.to_string() }
    })?;
    for program in ["bin/clang-23", "bin/lld", "bin/llvm-ar", "bin/llvm-nm"] {
        if !programs.iter().any(|row| row.shelf_path == program) {
            return Err(ClangShelfError::MemberPin {
                member: program.to_owned(), detail: "missing executable pin".to_owned(),
            });
        }
    }
    let mut rebuilt_alias = false;
    for row in programs.iter().copied() {
        let failed = |err: io::Error| ClangShelfError::MemberPin {
            member: cat_str(&[row.member]), detail: std::format!("reading `{}`: {err}", row.shelf_path),
        };
        let member = fs::canonicalize(root.join(row.shelf_path)).map_err(failed)?;
        if !member.starts_with(&root) {
            return Err(failed(io::Error::new(io::ErrorKind::InvalidData, "member leaves shelf")));
        }
        let (_, got_sha) = hash_file(&member, heap.alloc()).map_err(failed)?;
        let _proof = shelf_pins::check_member(paths.pin.target, row, got_sha).map_err(|err| {
            ClangShelfError::MemberPin { member: cat_str(&[row.member]), detail: err.to_string() }
        })?;
        // LLVM normally ships links. A copied alias must independently match the
        // same pin, and an alias to a different pinned program is still wrong.
        let aliases: &[&str] = match row.shelf_path {
            "bin/clang-23" => &["bin/clang", "bin/clang++"],
            "bin/lld" => &["bin/ld64.lld", "bin/ld.lld"],
            _ => &[],
        };
        for &alias in aliases {
            let error = |err: io::Error| ClangShelfError::MemberPin {
                member: alias.to_owned(), detail: err.to_string(),
            };
            let path = root.join(alias);
            let optional = !toolchain::shelf_members_for(paths.sysroot).contains(&alias);
            if optional && matches!(fs::symlink_metadata(&path), Err(e) if e.kind() == io::ErrorKind::NotFound) {
                continue;
            }
            // Some unpackers materialize link entries as regular files. Only
            // rebuild those entries in private staging, from the pinned sibling.
            if matches!(source, ShelfSource::Staging(_))
                && fs::symlink_metadata(root.join("bin")).map_err(error)?.is_dir()
                && fs::symlink_metadata(&path).map_err(error)?.is_file()
                && member == root.join(row.shelf_path)
            {
                fs::remove_file(&path).map_err(error)?;
                #[cfg(unix)]
                {
                    let target = row.shelf_path.strip_prefix("bin/").ok_or_else(|| {
                        error(io::Error::new(io::ErrorKind::InvalidData, "alias target outside bin"))
                    })?;
                    std::os::unix::fs::symlink(target, &path).map_err(error)?;
                }
                #[cfg(not(unix))]
                fs::copy(&member, &path).map_err(error)?;
                rebuilt_alias = true;
            }
            let resolved = fs::canonicalize(path).map_err(error)?;
            if !resolved.starts_with(&root) {
                return Err(error(io::Error::new(io::ErrorKind::InvalidData, "alias leaves shelf")));
            }
            if resolved != member {
                let (_, digest) = hash_file(&resolved, heap.alloc()).map_err(error)?;
                shelf_pins::check_member(paths.pin.target, row, digest).map_err(|err| {
                    ClangShelfError::MemberPin { member: alias.to_owned(), detail: err.to_string() }
                })?;
            }
        }
    }
    // A previously verified member could itself link through a rebuilt alias.
    if rebuilt_alias {
        return verify_shelf(ShelfSource::ReadOnly(dir), pin_table, paths, heap);
    }
    Ok(())
}

/// Streams bytes for `url` into `sink`.
pub trait ArchiveFetcher {
    fn fetch(
        &mut self,
        url: &str,
        expected_size: u64,
        sink: &mut dyn FnMut(&[u8]) -> Result<(), std::string::String>,
    ) -> Result<(), std::string::String>;
}

/// Extracts exact `members` from the already-verified `archive_path` into `stage_dir`, stripping
/// the archive's leading top-level folder (`--strip-components=1`).
pub trait ArchiveUnpacker {
    fn unpack(
        &mut self,
        archive_path: &Path,
        stage_dir: &Path,
        members: &[std::string::String],
    ) -> Result<(), std::string::String>;
}

/// Host `tar` implementation flavor used to choose single-pass `.so*` wildcard flags cleanly.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum TarFlavor {
    /// GNU tar: requires `--wildcards` to match versioned `.so*` symlink chains in one pass.
    Gnu,
    /// BSD tar (`libarchive`, default on macOS and Windows): matches globs natively without `--wildcards`.
    Bsd,
    /// Unrecognized `tar` (e.g. BusyBox): extract exact members and rely on `resolve_dangling_symlinks`.
    Unknown,
}

static TAR_FLAVOR: OnceLock<TarFlavor> = OnceLock::new();

fn wait_tar(
    child: &mut std::process::Child,
    what: &'static str,
    timeout: Duration,
) -> Result<std::process::ExitStatus, OwnedStr> {
    let clock = Monotonic::new();
    let deadline = Deadline::after(clock.now(), timeout);
    let mut failure = loop {
        match child.try_wait() {
            Ok(Some(status)) => return Ok(status),
            Ok(None) => {
                let now = clock.now();
                if deadline.passed(now) {
                    break std::format!("{what} exceeded its {}s deadline", timeout.as_secs());
                }
                let next_step = Deadline::after(now, UNPACK_POLL_STEP).min(deadline);
                if let Err(err) = sleep_until(what, next_step, &clock) {
                    break std::format!("sleeping during {what} failed: {err}");
                }
            }
            Err(err) => break std::format!("waiting on {what} failed: {err}"),
        }
    };
    if let Err(err) = child.kill() {
        failure.push_str(&std::format!("; killing child failed: {err}"));
    }
    if let Err(err) = child.wait() {
        failure.push_str(&std::format!("; reaping child failed: {err}"));
    }
    Err(failure)
}

fn detect_tar_flavor(tar_bin: &str) -> Result<TarFlavor, OwnedStr> {
    if let Some(flavor) = TAR_FLAVOR.get() {
        return Ok(*flavor);
    }
    #[expect(
        clippy::disallowed_methods,
        reason = "one-time bounded `tar --version` probe detects GNU vs BSD tar wildcard support"
    )]
    let mut child = std::process::Command::new(tar_bin)
        .env_remove("TAR_OPTIONS")
        .arg("--version")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|err| std::format!("starting {tar_bin} --version: {err}"))?;
    let status = wait_tar(&mut child, "clang_shelf.tar_probe", TAR_PROBE_DEADLINE)?;
    // Some tar implementations lack --version but accept exact member names.
    if !status.success() {
        return Ok(TarFlavor::Unknown);
    }
    let mut out = [0u8; MAX_TAR_STDERR_BYTES * 2];
    let limit = u64::try_from(MAX_TAR_STDERR_BYTES)
        .map_err(|err| std::format!("tar output limit: {err}"))?;
    let mut tail = out.as_mut_slice();
    if let Some(stdout) = child.stdout.take() {
        io::copy(&mut stdout.take(limit), &mut tail)
            .map_err(|err| std::format!("reading {tar_bin} --version stdout: {err}"))?;
    }
    if let Some(stderr) = child.stderr.take() {
        io::copy(&mut stderr.take(limit), &mut tail)
            .map_err(|err| std::format!("reading {tar_bin} --version stderr: {err}"))?;
    }
    // The unused suffix is zeroed and cannot match a flavor name.
    let text = std::string::String::from_utf8_lossy(&out);
    Ok(*TAR_FLAVOR.get_or_init(|| if text.contains("GNU tar") {
        TarFlavor::Gnu
    } else if text.contains("bsdtar") || text.contains("libarchive") {
        TarFlavor::Bsd
    } else {
        TarFlavor::Unknown
    }))
}

/// Default unpacker invoking the host's `tar -xJf` under [`UNPACK_DEADLINE`].
///
/// Only ever called AFTER the archive's exact byte size and whole-archive SHA-256 have already
/// been verified against `tools/pins/clang.json`, and its extracted binaries are verified individually
/// against `shelf_programs` SHA-256 rows before atomic publish.
pub struct TarXzUnpacker;

fn literal_member(member: &str) -> Result<(), OwnedStr> {
    crate::include_reads::validate(member).map_err(|error| std::format!("tar member: {error}"))?;
    if member.contains(['*', '?', '[']) {
        return Err(std::format!("expected a literal tar member, got {member:?}"));
    }
    Ok(())
}

impl ArchiveUnpacker for TarXzUnpacker {
    fn unpack(
        &mut self,
        archive_path: &Path,
        stage_dir: &Path,
        members: &[std::string::String],
    ) -> Result<(), std::string::String> {
        #[cfg(target_os = "macos")]
        let tar_bin = "/usr/bin/tar";
        #[cfg(not(target_os = "macos"))]
        let tar_bin = "tar";

        if members.len() > MAX_SHELF_ENTRIES {
            return Err(std::format!("tar member count exceeds {MAX_SHELF_ENTRIES}"));
        }
        // Only the explicit .so expansion below may introduce a tar pattern.
        for member in members {
            literal_member(member)?;
        }
        let flavor = detect_tar_flavor(tar_bin)?;
        // Extract versioned Linux .so symlink chains in a single pass when supported.
        let expand = |member: &OwnedStr| matches!(flavor, TarFlavor::Gnu | TarFlavor::Bsd) && member.ends_with(".so");

        #[expect(
            clippy::disallowed_methods,
            reason = "tar -xJf unpacks the already SHA-256-verified LLVM .tar.xz inside stage_dir until blaze-xz exists"
        )]
        let mut cmd = std::process::Command::new(tar_bin);
        // Resolve the archive before changing directories. A relative shelf root must
        // not be applied twice, nor should tar interpret a colon as a remote host.
        let archive = fs::canonicalize(archive_path)
            .map_err(|err| std::format!("resolving archive {}: {err}", archive_path.display()))?;
        cmd.current_dir(stage_dir).env_remove("TAR_OPTIONS")
            .env_remove("XZ_DEFAULTS").env_remove("XZ_OPT");
        if flavor == TarFlavor::Gnu {
            cmd.arg("--force-local");
        }
        if flavor == TarFlavor::Gnu && members.iter().any(expand) {
            cmd.arg("--wildcards");
        }
        cmd.arg("-xJf")
            .arg(archive)
            .arg("--strip-components=1")
            .arg("--");
        for member in members {
            if expand(member) {
                cmd.arg(std::format!("{member}*"));
            } else {
                cmd.arg(member);
            }
        }
        cmd.stdin(Stdio::null())
            .stdout(Stdio::null())
            // Waiting before draining piped diagnostics can block tar on a full pipe.
            .stderr(Stdio::inherit());

        let mut child = cmd
            .spawn()
            .map_err(|err| std::format!("failed to start `{tar_bin}`: {err}"))?;

        let status = wait_tar(&mut child, "clang_shelf.tar_unpack", UNPACK_DEADLINE)?;
        if status.success() {
            return Ok(());
        }

        Err(std::format!("`{tar_bin} -xJf` exited with {status}"))
    }
}

/// HTTPS fetcher backed by `blaze-http` (`clang-fetch` feature): HTTPS only, redirects followed,
/// bounded by `expected_size`, streamed directly without buffering the whole archive in memory.
#[cfg(feature = "clang-fetch")]
pub struct HttpArchiveFetcher<'t, 'p> {
    pub tls: TlsCertPlaces<'t>,
    pub heap: &'static Heap,
    pub on_progress: Option<&'p mut dyn FnMut(u64, u64)>,
}

#[cfg(feature = "clang-fetch")]
impl ArchiveFetcher for HttpArchiveFetcher<'_, '_> {
    fn fetch(
        &mut self,
        url: &str,
        expected_size: u64,
        sink: &mut dyn FnMut(&[u8]) -> Result<(), std::string::String>,
    ) -> Result<(), std::string::String> {
        const CHUNK_TIMEOUT: Duration = Duration::from_secs(60);

        let tls = blaze_http::roots::system(
            blaze_http::roots::Places {
                cert_file: self.tls.cert_file.map(std::ffi::OsStr::new),
                cert_dir: self.tls.cert_dir.map(std::ffi::OsStr::new),
            },
            self.heap.alloc(),
        )
        .map_err(|error| std::format!("system TLS roots: {error}"))?;

        let client = blaze_http::Client::new(blaze_http::Config::new(blaze_http::ConfigOpts {
            tls,
            user_agent: "blaze-clang-shelf",
            timeout: CHUNK_TIMEOUT,
            alloc: self.heap.shared(),
        }));
        let handle = blaze_http::driver::Handle::spawn(client, 1)
            .map_err(|error| std::format!("blaze-http driver: {error}"))?;

        let mut request = blaze_http::Request::get(url, self.heap.shared());
        request.method = blaze_http::Method::Get;
        request.gzip = false;
        request.most = expected_size;
        request.https_only = true;

        let mut answer = handle.ask(request);
        let mut got: u64 = 0;
        let mut last_reported: u64 = 0;
        const REPORT_STEP: u64 = 128 << 20;

        loop {
            let event = answer
                .next(CHUNK_TIMEOUT)
                .map_err(|unanswered| std::format!("{unanswered}"))?;
            match event {
                Some(blaze_http::Event::Head { url: at, status, .. }) => {
                    if status != 200 {
                        return Err(std::format!("HTTP {status} from {at}"));
                    }
                }
                Some(blaze_http::Event::Body { bytes, .. }) => {
                    let count = u64::try_from(bytes.len()).map_err(|err| err.to_string())?;
                    got = got.checked_add(count)
                        .ok_or_else(|| "archive progress byte count overflow".to_owned())?;
                    sink(&bytes)?;
                    if got >= last_reported.saturating_add(REPORT_STEP) {
                        if let Some(progress) = self.on_progress.as_deref_mut() {
                            last_reported = got;
                            progress(got, expected_size);
                        }
                    }
                }
                Some(blaze_http::Event::Done { .. }) => break,
                Some(blaze_http::Event::Failed { error, .. }) => {
                    return Err(std::format!("{error}"));
                }
                None => return Err("blaze-http driver stopped unexpectedly".to_owned()),
            }
        }
        Ok(())
    }
}

/// A partial archive is always removed, including after a successful publish.
struct RemoveFileOnDrop(PathBuf);

impl Drop for RemoveFileOnDrop {
    fn drop(&mut self) {
        if let Err(err) = fs::remove_file(&self.0) {
            report_cleanup(&self.0, err);
        }
    }
}

/// Drop guard that recursively removes a temporary staging directory unless disarmed after
/// atomic rename.
struct RemoveDirOnDrop {
    path: Option<PathBuf>,
}

impl RemoveDirOnDrop {
    fn new(path: PathBuf) -> Self {
        Self { path: Some(path) }
    }

    fn disarm(&mut self) {
        self.path = None;
    }
}

impl Drop for RemoveDirOnDrop {
    fn drop(&mut self) {
        if let Some(path) = self.path.take() {
            if let Err(err) = fs::remove_dir_all(&path) {
                report_cleanup(&path, err);
            }
        }
    }
}

// Drop cannot propagate an error or panic if stderr itself is closed.
fn report_cleanup(path: &Path, err: io::Error) {
    if err.kind() != io::ErrorKind::NotFound {
        let _ = writeln!(io::stderr(), "removing temporary clang shelf path {}: {err}", path.display());
    }
}

/// Options for [`ensure_clang_shelf`] and [`ensure_clang_shelf_at_root`].
pub struct EnsureClangShelfOpts<'a> {
    /// User home directory (`<home>/.blaze/toolchain/clang/<sha256>`), or shelf root when passed
    /// to [`ensure_clang_shelf_at_root`].
    pub home: &'a str,
    /// Target triple (e.g. `aarch64-apple-darwin`, `aarch64-unknown-linux-gnu`).
    pub host: &'a str,
    /// Online vs offline policy.
    pub mode: ShelfMode,
    /// TLS certificate overrides from the command edge.
    pub tls: TlsCertPlaces<'a>,
    /// Process heap handle for `blaze-http` requests and pin-table scratch.
    pub heap: &'static Heap,
}

/// Ensures `<home>/.blaze/toolchain/clang/<sha256>` exists for `opts.host`, fetching over HTTPS
/// and atomically unpacking with full SHA-256 verification when absent and [`ShelfMode::Online`].
pub fn ensure_clang_shelf(
    opts: EnsureClangShelfOpts<'_>,
    on_progress: Option<&mut dyn FnMut(u64, u64)>,
) -> Result<EnsureOutcome, ClangShelfError> {
    let paths = resolve_shelf_paths(opts.home, opts.host)?;
    ensure_with_default_transport(CLANG_JSON, &paths, opts.mode, opts.tls, opts.heap, on_progress)
}

/// Same as [`ensure_clang_shelf`], targeting an explicit shelf root folder
/// (e.g. `<home>/.blaze/toolchain/clang`) rather than `<home>`.
pub fn ensure_clang_shelf_at_root(
    shelf_root: &str,
    host: &str,
    mode: ShelfMode,
    tls: TlsCertPlaces<'_>,
    heap: &'static Heap,
    on_progress: Option<&mut dyn FnMut(u64, u64)>,
) -> Result<EnsureOutcome, ClangShelfError> {
    let paths = resolve_shelf_paths_at_root(CLANG_JSON, shelf_root, host)?;
    ensure_with_default_transport(CLANG_JSON, &paths, mode, tls, heap, on_progress)
}

fn path_exists_no_follow(path: &Path) -> bool {
    fs::symlink_metadata(path).is_ok()
}

fn io_kind_str(kind: io::ErrorKind) -> &'static str {
    match kind {
        io::ErrorKind::NotFound => "not found",
        io::ErrorKind::PermissionDenied => "permission denied",
        io::ErrorKind::AlreadyExists => "already exists",
        io::ErrorKind::InvalidInput => "invalid input",
        io::ErrorKind::InvalidData => "invalid data",
        io::ErrorKind::TimedOut => "timed out",
        io::ErrorKind::Interrupted => "interrupted",
        io::ErrorKind::UnexpectedEof => "unexpected EOF",
        _ => "I/O error",
    }
}

fn cat_str(parts: &[&str]) -> OwnedStr {
    let mut cap = 0usize;
    for p in parts {
        cap = cap.saturating_add(p.len());
    }
    let mut out = OwnedStr::with_capacity(cap);
    for p in parts {
        out.push_str(p);
    }
    out
}

fn hex_sha256(digest: &[u8; 32]) -> OwnedStr {
    let mut buf = [0u8; 64];
    let s = blaze_hex::encode_array_str::<32, 64>(digest, &mut buf);
    cat_str(&[s])
}

#[cfg(not(feature = "clang-fetch"))]
struct NoFetch<'a> {
    shelf_dir: &'a str,
    host: &'a str,
}

#[cfg(not(feature = "clang-fetch"))]
impl ArchiveFetcher for NoFetch<'_> {
    fn fetch(
        &mut self,
        _url: &str,
        _expected_size: u64,
        _sink: &mut dyn FnMut(&[u8]) -> Result<(), OwnedStr>,
    ) -> Result<(), OwnedStr> {
        Err(cat_str(&["built without clang-fetch for ", self.host, " at ", self.shelf_dir]))
    }
}

fn ensure_with_default_transport(
    pin_table: &str,
    paths: &ShelfPaths<'_>,
    mode: ShelfMode,
    tls: TlsCertPlaces<'_>,
    heap: &'static Heap,
    on_progress: Option<&mut dyn FnMut(u64, u64)>,
) -> Result<EnsureOutcome, ClangShelfError> {
    with_fetcher(&paths.dir, paths.pin.target, tls, heap, on_progress, |fetcher| {
        ensure_shelf_with(pin_table, paths, mode, fetcher, &mut TarXzUnpacker, heap)
    })
}

fn with_fetcher(
    shelf_dir: &str,
    host: &str,
    tls: TlsCertPlaces<'_>,
    heap: &'static Heap,
    on_progress: Option<&mut dyn FnMut(u64, u64)>,
    ensure: impl FnOnce(&mut dyn ArchiveFetcher) -> Result<EnsureOutcome, ClangShelfError>,
) -> Result<EnsureOutcome, ClangShelfError> {
    #[cfg(feature = "clang-fetch")]
    {
        let _ = (shelf_dir, host);
        ensure(&mut HttpArchiveFetcher { tls, heap, on_progress })
    }
    #[cfg(not(feature = "clang-fetch"))]
    {
        let _ = (tls, heap, on_progress);
        // Preserve fast-path hits, offline errors and verified pre-staged archives.
        match ensure(&mut NoFetch { shelf_dir, host }) {
            Err(ClangShelfError::Http { url, .. }) => Err(ClangShelfError::NoFetchSupport {
                shelf_dir: cat_str(&[shelf_dir]),
                host: cat_str(&[host]),
                url,
            }),
            other => other,
        }
    }
}

/// Streams `url` into `<incoming_dir>/<stem>.<pid>.<seq>.tar.xz.part`, verifying exact SHA-256
/// (and exact byte size when `exact_size` is `Some`, otherwise bounded by `max_size`) BEFORE
/// returning the verified partial archive path and drop guard.
#[expect(clippy::too_many_arguments, reason = "internal verified-archive download seam shared by clang shelf and cross-sysroots")]
fn download_verified_archive(
    incoming_dir: &Path,
    stem: &str,
    url: &str,
    exact_size: Option<u64>,
    max_size: u64,
    expected_sha256: [u8; 32],
    expected_digest: &str,
    fetcher: &mut dyn ArchiveFetcher,
) -> Result<(RemoveFileOnDrop, PathBuf, u64), ClangShelfError> {
    fs::create_dir_all(incoming_dir).map_err(|err| ClangShelfError::Io {
        path: incoming_dir.display().to_string(),
        detail: std::format!("create incoming directory: {err}"),
    })?;

    let seq = STAGE_SEQ.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let part_path = incoming_dir.join(std::format!("{stem}.{pid}.{seq}.tar.xz.part"));
    let file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&part_path)
        .map_err(|err| ClangShelfError::Io {
            path: part_path.display().to_string(),
            detail: std::format!("create partial archive: {err}"),
        })?;
    let part_guard = RemoveFileOnDrop(part_path.clone());
    let mut writer = BufWriter::with_capacity(WRITE_BUF_BYTES, file);
    let mut sha = blaze_sha256::Sha256::new();
    let mut got_size: u64 = 0;
    let mut write_err: Option<OwnedStr> = None;
    let mut exceeded_size = false;

    let fetch_res = fetcher.fetch(url, max_size, &mut |chunk| {
        let count = u64::try_from(chunk.len()).map_err(|err| err.to_string())?;
        let Some(total) = got_size.checked_add(count).filter(|&n| n <= MAX_SHA256_BYTES) else {
            let msg = "archive exceeds SHA-256 length limit".to_owned();
            write_err = Some(msg.clone());
            return Err(msg);
        };
        got_size = total;
        sha.update(chunk);
        if got_size > max_size {
            exceeded_size = true;
            return Err(std::format!(
                "response exceeded pinned size {} bytes (got at least {} bytes)",
                max_size, got_size
            ));
        }
        if let Err(err) = writer.write_all(chunk) {
            let msg = std::format!("writing partial archive: {err}");
            write_err = Some(cat_str(&[&msg]));
            return Err(msg);
        }
        Ok(())
    });

    if let Some(detail) = write_err {
        return Err(ClangShelfError::Io { path: part_path.display().to_string(), detail });
    }
    if exceeded_size {
        let got_sha = sha.finish();
        return Err(ClangShelfError::SizeOrDigestMismatch {
            url: cat_str(&[url]),
            expected_size: max_size,
            got_size,
            expected_sha256: cat_str(&[expected_digest]),
            got_sha256: hex_sha256(&got_sha),
        });
    }
    if let Err(detail) = fetch_res {
        return Err(ClangShelfError::Http { url: cat_str(&[url]), detail });
    }

    writer.flush().map_err(|err| ClangShelfError::Io {
        path: part_path.display().to_string(),
        detail: std::format!("flush partial archive: {err}"),
    })?;
    let file = writer.into_inner().map_err(|err| ClangShelfError::Io {
        path: part_path.display().to_string(),
        detail: std::format!("finalize partial archive: {err}"),
    })?;
    file.sync_all().map_err(|err| ClangShelfError::Io {
        path: part_path.display().to_string(),
        detail: std::format!("sync partial archive: {err}"),
    })?;
    drop(file);

    let got_sha = sha.finish();
    let size_mismatch = exact_size.map_or(false, |want| got_size != want);
    if size_mismatch || got_sha != expected_sha256 {
        return Err(ClangShelfError::SizeOrDigestMismatch {
            url: cat_str(&[url]),
            expected_size: exact_size.unwrap_or(got_size),
            got_size,
            expected_sha256: cat_str(&[expected_digest]),
            got_sha256: hex_sha256(&got_sha),
        });
    }

    Ok((part_guard, part_path, got_size))
}

fn create_stage_dir(root: &Path, stem: &str) -> Result<(PathBuf, RemoveDirOnDrop), ClangShelfError> {
    let seq = STAGE_SEQ.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let stage_path = root.join(std::format!(".stage-{stem}.{pid}.{seq}"));
    fs::create_dir(&stage_path).map_err(|err| ClangShelfError::Io {
        path: stage_path.display().to_string(),
        detail: std::format!("create staging directory: {err}"),
    })?;
    let stage_guard = RemoveDirOnDrop::new(stage_path.clone());
    Ok((stage_path, stage_guard))
}

fn publish_stage_dir(
    stage_path: &Path,
    mut stage_guard: RemoveDirOnDrop,
    final_dir: &Path,
    final_dir_str: &str,
    archive_bytes: u64,
    is_raced_ready: impl FnOnce(&Path) -> bool,
) -> Result<EnsureOutcome, ClangShelfError> {
    match fs::rename(stage_path, final_dir) {
        Ok(()) => {
            stage_guard.disarm();
            Ok(EnsureOutcome::Fetched {
                shelf_dir: cat_str(&[final_dir_str]),
                bytes: archive_bytes,
            })
        }
        Err(rename_err) => {
            if is_raced_ready(final_dir) {
                Ok(EnsureOutcome::Raced { shelf_dir: cat_str(&[final_dir_str]) })
            } else {
                Err(ClangShelfError::Io {
                    path: cat_str(&[final_dir_str]),
                    detail: std::format!(
                        "atomic publish rename from {} failed: {rename_err}",
                        stage_path.display()
                    ),
                })
            }
        }
    }
}

/// Core state machine ensuring `paths.dir` holds the verified pinned clang shelf, using the
/// provided `fetcher` and `unpacker`.
///
/// Guarantees:
/// 1. Idempotent fast-path hit when `paths.dir` already exists with every required member.
/// 2. Under [`ShelfMode::Offline`], fails immediately with [`ClangShelfError::Offline`] naming
///    `blaze warm-toolchain` and the exact expected shelf path.
/// 3. Exact byte size and whole-archive SHA-256 are verified BEFORE invoking `unpacker`.
/// 4. Every pinned binary in `shelf_programs` is verified with `shelf_pins::check_member` BEFORE
///    atomic publish.
/// 5. Unpacks into a process- and sequence-unique staging directory and atomically renames it into
///    place; concurrent winners resolve to [`EnsureOutcome::Raced`] with full cleanup of our
///    staging directory, and any failure leaves zero partial `<digest>` directory behind.
pub fn ensure_shelf_with(
    pin_table: &str,
    paths: &ShelfPaths<'_>,
    mode: ShelfMode,
    fetcher: &mut dyn ArchiveFetcher,
    unpacker: &mut dyn ArchiveUnpacker,
    heap: &'static Heap,
) -> Result<EnsureOutcome, ClangShelfError> {
    let shelf_dir = Path::new(&paths.dir);
    let shelf_root = Path::new(&paths.root);
    if paths != &resolve_shelf_paths_at_root(pin_table, &paths.root, paths.pin.target)? {
        return Err(ClangShelfError::Pin {
            host: paths.pin.target.to_owned(),
            detail: "shelf paths do not match the selected archive pin".to_owned(),
        });
    }

    // 1. Fast-path check: already present?
    if path_exists_no_follow(shelf_dir) {
        verify_shelf(ShelfSource::ReadOnly(shelf_dir), pin_table, paths, heap)?;
        return Ok(EnsureOutcome::Hit { shelf_dir: cat_str(&[&paths.dir]) });
    }

    // 2. Respect offline mode before any network or disk mutations.
    if mode == ShelfMode::Offline {
        return Err(ClangShelfError::Offline {
            shelf_dir: cat_str(&[&paths.dir]),
            host: cat_str(&[paths.pin.target]),
            digest: cat_str(&[&paths.digest]),
        });
    }

    // 3. Obtain a verified archive file (either pre-staged `<root>/<digest>.tar.xz` or fresh
    //    streamed download into a process-unique `.part` file).
    let incoming_dir = shelf_root.join("incoming");
    let pre_staged = shelf_root.join(cat_str(&[&paths.digest, ".tar.xz"]));
    let (_part_guard, archive_path, archive_bytes) = if path_exists_no_follow(&pre_staged) {
        let (got_size, got_sha) = hash_file(&pre_staged, heap.alloc()).map_err(|err| ClangShelfError::Io {
            path: pre_staged.display().to_string(),
            detail: std::format!("reading pre-staged archive: {err}"),
        })?;
        if got_size != paths.pin.size || got_sha != paths.pin.sha256 {
            return Err(ClangShelfError::SizeOrDigestMismatch {
                url: pre_staged.display().to_string(),
                expected_size: paths.pin.size,
                got_size,
                expected_sha256: cat_str(&[&paths.digest]),
                got_sha256: hex_sha256(&got_sha),
            });
        }
        (None, pre_staged, got_size)
    } else {
        let (guard, path, bytes) = download_verified_archive(
            &incoming_dir,
            &paths.digest,
            &paths.url,
            Some(paths.pin.size),
            paths.pin.size,
            paths.pin.sha256,
            &paths.digest,
            fetcher,
        )?;
        (Some(guard), path, bytes)
    };

    // 5. Unpack into a process+sequence-unique staging directory (cleaned up automatically on any
    //    error or race loss).
    let (stage_path, stage_guard) = create_stage_dir(shelf_root, &paths.digest)?;

    let required_members = toolchain::shelf_members_for(paths.sysroot);
    let alloc = heap.alloc();
    let archive_members = with alloc = alloc {
        let mut members = Scratch::new();
        for member in required_members {
            members.try_push(cat_str(&[&paths.archive_top, "/", member]))
                .map_err(|err| ClangShelfError::Unpack {
                    archive: archive_path.display().to_string(),
                    detail: std::format!("allocating archive member list: {}", err.why),
                })?;
        }
        members
    };

    unpacker
        .unpack(&archive_path, &stage_path, archive_members.as_slice())
        .map_err(|detail| ClangShelfError::Unpack {
            archive: archive_path.display().to_string(),
            detail,
        })?;

    // 5b. Follow and extract any dangling symlink targets within the archive (e.g.
    //     `lib/libclang.so -> libclang.so.23.1 -> libclang.so.23.1.4` when an unpacker did not
    //     expand wildcards or a symlink targets a different name), refusing escaping targets or
    //     cycles loudly so no extracted symlink in the published shelf is ever dangling.
    (with alloc = alloc {
        resolve_dangling_symlinks(&archive_path, &stage_path, &paths.archive_top, unpacker)
    }).map_err(
        |detail| ClangShelfError::Unpack {
            archive: archive_path.display().to_string(),
            detail,
        },
    )?;

    verify_shelf(ShelfSource::Staging(&stage_path), pin_table, paths, heap)?;

    // 8. Write shelf config files / Linux ld.lld alias inside the staging directory before publish.
    match paths.sysroot {
        Sysroot::MacosSdk => {
            for cfg_name in ["bin/clang.cfg", "bin/clang++.cfg"] {
                let cfg_path = stage_path.join(cfg_name);
                if !cfg_path.exists() {
                    fs::write(&cfg_path, MACOS_CLANG_CFG.as_bytes()).map_err(|err| {
                        ClangShelfError::Io {
                            path: cfg_path.display().to_string(),
                            detail: std::format!("writing {cfg_name}: {err}"),
                        }
                    })?;
                }
            }
        }
        Sysroot::LinuxHost | Sysroot::Pinned { .. } => {
            #[cfg(unix)]
            {
                let ld_lld = stage_path.join("bin/ld.lld");
                let lld = stage_path.join("bin/lld");
                if !path_exists_no_follow(&ld_lld) {
                    std::os::unix::fs::symlink("lld", &ld_lld).map_err(|err| ClangShelfError::Io {
                        path: ld_lld.display().to_string(),
                        detail: std::format!("linking {}: {err}", lld.display()),
                    })?;
                }
            }
        }
    }

    // 9. Atomically publish `<stage>` -> `<shelf_root>/<digest>`.
    publish_stage_dir(&stage_path, stage_guard, shelf_dir, &paths.dir, archive_bytes, |dir| {
        verify_shelf(ShelfSource::ReadOnly(dir), pin_table, paths, heap).is_ok()
    })
}

/// Resolves a symlink `target` relative to `link_rel` (a stage-relative path such as
/// `lib/libclang.so`), returning the normalized forward-slash archive-relative path (such as
/// `lib/libclang.so.23.1`). Refuses absolute paths and `..` traversals that escape the staging
/// directory root.
fn resolve_stage_symlink_target(
    link_rel: &Path,
    target: &Path,
) -> Result<OwnedStr, OwnedStr> using alloc: Alloc<'_> {
    if target.is_absolute() {
        return Err(std::format!(
            "extracted symlink `{}` points to absolute target `{}` outside the archive",
            link_rel.display(),
            target.display()
        ));
    }
    let mut parts = Scratch::new();
    if let Some(parent) = link_rel.parent() {
        for comp in parent.components() {
            if let Component::Normal(seg) = comp {
                let s = seg.to_str().ok_or_else(|| {
                    std::format!("non-UTF-8 directory component in symlink `{}`", link_rel.display())
                })?;
                parts.try_push(s).map_err(|err| std::format!("allocating symlink components: {}", err.why))?;
            }
        }
    }
    for comp in target.components() {
        match comp {
            Component::CurDir => {}
            Component::Normal(seg) => {
                let s = seg.to_str().ok_or_else(|| {
                    std::format!(
                        "extracted symlink `{}` has non-UTF-8 target `{}`",
                        link_rel.display(),
                        target.display()
                    )
                })?;
                parts.try_push(s).map_err(|err| std::format!("allocating symlink components: {}", err.why))?;
            }
            Component::ParentDir => {
                if parts.pop().is_none() {
                    return Err(std::format!(
                        "extracted symlink `{}` target `{}` escapes the shelf root",
                        link_rel.display(),
                        target.display()
                    ));
                }
            }
            Component::RootDir | Component::Prefix(_) => {
                return Err(std::format!(
                    "extracted symlink `{}` points to absolute target `{}` outside the archive",
                    link_rel.display(),
                    target.display()
                ));
            }
        }
    }
    if parts.is_empty() {
        return Err(std::format!(
            "extracted symlink `{}` target `{}` resolves to the shelf root",
            link_rel.display(),
            target.display()
        ));
    }
    let member = parts.as_slice().join("/");
    literal_member(&member)?;
    Ok(member)
}

#[cfg(test)]
#[test]
fn staged_library_links_resolve_to_literal_members_only() {
    let alloc = blaze_own::testing::heap().alloc();
    let resolve = |target: &str| with alloc = alloc {
        resolve_stage_symlink_target(Path::new("lib/alias"), Path::new(target))
    };
    assert_eq!(resolve("../bin/clang").as_deref(), Ok("bin/clang"));
    for target in ["../../outside", "/outside", "C:other", "lib*.so", "name\n", "a\0b"] {
        assert!(resolve(target).is_err(), "{target:?}");
    }
}

/// Walks `stage_dir` deterministically (without following symlinked directories) and returns
/// `(link_rel, resolved_target_rel)` for every symlink missing its target.
/// Other resolution failures cannot be repaired by extracting more members.
fn collect_dangling_symlinks<'a>(
    stage_dir: &Path,
) -> Result<Scratch<'a, (OwnedStr, OwnedStr)>, OwnedStr> using alloc: Alloc<'a> {
    let root = fs::canonicalize(stage_dir)
        .map_err(|err| std::format!("resolving {}: {err}", stage_dir.display()))?;
    let mut dangling = Scratch::new();
    let mut dirs = Scratch::new();
    let dir_error = |err: blaze_own::Refused<PathBuf>| std::format!("allocating directory stack: {}", err.why);
    dirs.try_push(PathBuf::new()).map_err(dir_error)?;
    let mut entries_left = MAX_SHELF_ENTRIES;
    let mut bytes_left = MAX_SHELF_PATH_BYTES;
    let path_limit = || std::format!("staged clang paths exceed {MAX_SHELF_PATH_BYTES} bytes");
    while let Some(rel_dir) = dirs.pop() {
        let abs_dir = if rel_dir.as_os_str().is_empty() {
            stage_dir.to_path_buf()
        } else {
            stage_dir.join(&rel_dir)
        };
        let read_dir = fs::read_dir(&abs_dir).map_err(|err| {
            std::format!("scanning staged directory `{}` for symlinks: {err}", abs_dir.display())
        })?;
        let mut names = Scratch::new();
        for entry in read_dir {
            let entry = entry.map_err(|err| {
                std::format!("reading staged directory `{}`: {err}", abs_dir.display())
            })?;
            entries_left = entries_left.checked_sub(1)
                .ok_or_else(|| std::format!("staged clang shelf exceeds {MAX_SHELF_ENTRIES} entries"))?;
            let name = entry.file_name();
            bytes_left = bytes_left.checked_sub(rel_dir.as_os_str().len())
                .and_then(|left| left.checked_sub(name.len() + 1))
                .ok_or_else(path_limit)?;
            names.try_push(name).map_err(|err| std::format!("allocating directory entries: {}", err.why))?;
        }
        names.as_mut_slice().sort_unstable();
        for name in names.as_slice() {
            let rel_path = if rel_dir.as_os_str().is_empty() {
                PathBuf::from(name.as_os_str())
            } else {
                rel_dir.join(name)
            };
            let abs_path = stage_dir.join(&rel_path);
            let sym_meta = fs::symlink_metadata(&abs_path).map_err(|err| {
                std::format!("inspecting staged entry `{}`: {err}", rel_path.display())
            })?;
            if sym_meta.file_type().is_symlink() {
                let target = fs::read_link(&abs_path).map_err(|err| {
                    std::format!("reading symlink target `{}`: {err}", rel_path.display())
                })?;
                let target_rel = resolve_stage_symlink_target(&rel_path, &target)?;
                bytes_left = bytes_left.checked_sub(target_rel.len()).ok_or_else(path_limit)?;
                match fs::canonicalize(&abs_path) {
                    Ok(path) if path.starts_with(&root) => {}
                    Ok(path) => return Err(std::format!(
                        "symlink `{}` escapes the shelf root via `{}`", rel_path.display(), path.display()
                    )),
                    Err(err) if err.kind() == io::ErrorKind::NotFound => {
                        dangling.try_push((rel_path.to_string_lossy().into_owned(), target_rel))
                            .map_err(|err| std::format!("allocating dangling symlinks: {}", err.why))?;
                    }
                    Err(err) => return Err(std::format!(
                        "resolving symlink `{}` (possible cycle): {err}", rel_path.display()
                    )),
                }
            } else if sym_meta.file_type().is_dir() {
                dirs.try_push(rel_path).map_err(dir_error)?;
            }
        }
    }
    Ok(dangling)
}

/// Repeatedly extracts missing in-archive symlink targets from `archive_path` into `stage_path`
/// until no extracted symlink in `stage_path` is dangling, bounded by [`MAX_SYMLINK_HOPS`].
fn resolve_dangling_symlinks(
    archive_path: &Path,
    stage_path: &Path,
    archive_top: &str,
    unpacker: &mut dyn ArchiveUnpacker,
) -> Result<(), OwnedStr> using alloc: Alloc<'_> {
    let mut requested: BTreeSet<std::string::String> = BTreeSet::new();
    for _hop in 0..MAX_SYMLINK_HOPS {
        let dangling = collect_dangling_symlinks(stage_path)?;
        if dangling.is_empty() {
            return Ok(());
        }
        let mut missing: BTreeSet<std::string::String> = BTreeSet::new();
        for (_, target_rel) in dangling.as_slice() {
            if !path_exists_no_follow(&stage_path.join(target_rel)) {
                missing.insert(target_rel.clone());
            }
        }
        if missing.is_empty() {
            return Err(std::format!(
                "dangling symlink cycle in staged clang shelf: {}",
                symlink_pairs(dangling.as_slice())
            ));
        }
        let mut bytes_left = MAX_SHELF_PATH_BYTES;
        let mut archive_targets = Scratch::new();
        for target_rel in missing {
            bytes_left = bytes_left.checked_sub(archive_top.len())
                .and_then(|left| left.checked_sub(target_rel.len() + 1))
                .ok_or_else(|| std::format!("archive targets exceed {MAX_SHELF_PATH_BYTES} bytes"))?;
            if !requested.insert(target_rel.clone()) {
                return Err(std::format!(
                    "symlink target `{target_rel}` remained missing after extraction from archive"
                ));
            }
            archive_targets.try_push(std::format!("{archive_top}/{target_rel}"))
                .map_err(|err| std::format!("allocating archive targets: {}", err.why))?;
        }
        unpacker.unpack(archive_path, stage_path, archive_targets.as_slice())?;
    }

    let remaining = collect_dangling_symlinks(stage_path)?;
    if remaining.is_empty() {
        return Ok(());
    }
    Err(std::format!(
        "dangling symlinks remained after {MAX_SYMLINK_HOPS} resolution hops: {}",
        symlink_pairs(remaining.as_slice())
    ))
}

fn symlink_pairs(pairs: &[(OwnedStr, OwnedStr)]) -> OwnedStr {
    let mut out = OwnedStr::new();
    for (link, target) in pairs {
        if !out.is_empty() {
            out.push_str(", ");
        }
        out.push_str(&std::format!("`{link}` -> `{target}`"));
    }
    out
}

/// Stamp file written inside a Blaze-managed unpacked cross-compilation sysroot directory
/// (`~/.blaze/sysroots/<target>/.blaze-archive.sha256`) recording the verified 64-hex SHA-256 of
/// the `.tar.xz` archive it was unpacked from.
pub const SYSROOT_ARCHIVE_STAMP: &str = ".blaze-archive.sha256";
pub(crate) const SYSROOT_TREE_STAMP: &str = ".blaze-tree.sha256";

/// Upper bound on downloaded cross-sysroot archive size when `tools/pins/clang.json` omits `size`.
const MAX_SYSROOT_ARCHIVE_BYTES: u64 = 256 * 1024 * 1024;

/// Resolved paths and pin metadata for one auto-fetchable cross-compilation sysroot.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct CrossSysrootPaths<'t> {
    /// `<home>/.blaze/sysroots`
    pub root: OwnedStr,
    /// `<home>/.blaze/sysroots/<target>`
    pub dir: OwnedStr,
    /// Target triple (e.g. `aarch64-apple-darwin`).
    pub target: &'t str,
    /// Environment override variable name (e.g. `BLAZE_SYSROOT_AARCH64_APPLE_DARWIN`).
    pub env_var: &'t str,
    /// Marker file expected inside `dir` (e.g. `SDKSettings.json`).
    pub marker: &'t str,
    /// Public HTTPS URL of the `.tar.xz` sysroot archive.
    pub url: &'t str,
    /// Expected exact archive byte size when pinned.
    pub size: Option<u64>,
    /// Expected 32-byte SHA-256 of the `.tar.xz` sysroot archive.
    pub sha256: [u8; 32],
    /// 64-character lowercase hex SHA-256 of the `.tar.xz` sysroot archive.
    pub digest: OwnedStr,
}

/// Options for [`ensure_cross_sysroot`].
pub struct EnsureCrossSysrootOpts<'a> {
    /// User home directory (`<home>/.blaze/sysroots/<target>`).
    pub home: &'a str,
    /// Target triple (e.g. `aarch64-apple-darwin`).
    pub target: &'a str,
    /// Online vs offline policy.
    pub mode: ShelfMode,
    /// TLS certificate overrides from the command edge.
    pub tls: TlsCertPlaces<'a>,
    /// Process heap handle for `blaze-http` requests.
    pub heap: &'static Heap,
}

/// Resolves the pinned cross-sysroot paths and archive pin metadata for `target` under `home`
/// from the compiled-in `tools/pins/clang.json`. Returns `Err(ClangShelfError::Pin)` when `target`
/// has no pinned `url` or `sha256` in `cross_sysroots`.
pub fn resolve_cross_sysroot_paths<'t>(
    home: &str,
    target: &'t str,
) -> Result<CrossSysrootPaths<'t>, ClangShelfError> {
    resolve_cross_sysroot_paths_in_table(CLANG_JSON, home, target)
}

/// [`resolve_cross_sysroot_paths`] over an explicit `pin_table` JSON string.
pub fn resolve_cross_sysroot_paths_in_table<'t>(
    pin_table: &'t str,
    home: &str,
    target: &'t str,
) -> Result<CrossSysrootPaths<'t>, ClangShelfError> {
    if home.is_empty() {
        return Err(ClangShelfError::Pin { host: target.to_owned(), detail: "empty sysroot home".to_owned() });
    }
    let pin = toolchain::cross_sysroot_pin(pin_table, target).map_err(|error| ClangShelfError::Pin {
        host: cat_str(&[target]),
        detail: cat_str(&[CLANG_PATH, ": invalid cross_sysroots entry for ", target, " (", match error {
            toolchain::PinError::NoRow { .. } => "no row",
            toolchain::PinError::Malformed { field, .. } => field,
            toolchain::PinError::NoSysroot { .. } => "no sysroot",
            toolchain::PinError::NoVersion => "no version",
        }, ")"]),
    })?;
    let url = pin.url.ok_or_else(|| ClangShelfError::Pin {
        host: cat_str(&[target]),
        detail: cat_str(&[CLANG_PATH, ": `cross_sysroots.", target, "` has no pinned `url`"]),
    })?;
    let sha256 = pin.sha256.ok_or_else(|| ClangShelfError::Pin {
        host: cat_str(&[target]),
        detail: cat_str(&[CLANG_PATH, ": `cross_sysroots.", target, "` has no pinned `sha256`"]),
    })?;
    let trimmed = home.trim_end_matches('/');
    let root = if trimmed.is_empty() && home.starts_with('/') {
        cat_str(&["/", toolchain::PINNED_SYSROOT_HOME_SUBDIR])
    } else {
        cat_str(&[trimmed, "/", toolchain::PINNED_SYSROOT_HOME_SUBDIR])
    };
    let dir = cat_str(&[&root, "/", target]);
    let digest = hex_sha256(&sha256);
    Ok(CrossSysrootPaths {
        root,
        dir,
        target,
        env_var: pin.env_var,
        marker: pin.marker,
        url,
        size: pin.size,
        sha256,
        digest,
    })
}

/// Ensures `<home>/.blaze/sysroots/<target>` exists for `opts.target`, fetching the pinned public
/// `.tar.xz` sysroot archive over HTTPS, verifying its exact SHA-256 (and size when pinned)
/// BEFORE unpacking, and atomically installing it into place.
pub fn ensure_cross_sysroot(
    opts: EnsureCrossSysrootOpts<'_>,
    on_progress: Option<&mut dyn FnMut(u64, u64)>,
) -> Result<EnsureOutcome, ClangShelfError> {
    let paths = resolve_cross_sysroot_paths(opts.home, opts.target)?;
    with_fetcher(&paths.dir, paths.target, opts.tls, opts.heap, on_progress, |fetcher| {
        ensure_cross_sysroot_with(&paths, opts.mode, fetcher, &mut TarXzUnpacker)
    })
}

/// Typed readiness probe for an unpacked cross-compilation sysroot directory.
pub(crate) enum SysrootReady {
    Ready([u8; 32]),
    Unmanaged,
    Stale,
    MissingMarker,
    ReadStampFailed(io::Error),
}

fn sysroot_stamp(path: &Path) -> io::Result<Option<[u8; 32]>> {
    let (file, meta) = match crate::include_reads::open_artifact(path) {
        Err(err) if err.kind() == io::ErrorKind::NotFound => return Ok(None),
        result => result?,
    };
    let invalid = || io::Error::from(io::ErrorKind::InvalidData);
    let archive = path.file_name() == Some(std::ffi::OsStr::new(SYSROOT_ARCHIVE_STAMP));
    if meta.len() != (if archive { 65 } else { 64 }) {
        return Err(invalid());
    }
    let bytes = crate::include_reads::read_bytes(file, &meta)?;
    let hex = if archive { bytes.strip_suffix(b"\n").ok_or_else(invalid)? } else { bytes.as_slice() };
    blaze_hex::decode_lower_array::<32>(hex).map(Some)
        .map_err(|err| io::Error::new(io::ErrorKind::InvalidData, err))
}

/// The pin table authenticates the archive, not an unpacked-tree hash. Record
/// that hash independently in the installer-owned parent, keyed by archive.
/// Editing both the payload and its stamp cannot replace this receipt. As with
/// the archive cache, the installer directory itself must remain trusted.
fn tree_receipt(dir: &Path, archive: &[u8; 32]) -> PathBuf {
    dir.with_file_name(std::format!(".{}.tree.sha256", hex_sha256(archive)))
}

fn has_sysroot_marker(dir: &Path, marker: &str) -> io::Result<bool> {
    let file = dir.join(marker);
    Ok(fs::symlink_metadata(dir)?.is_dir()
        && fs::symlink_metadata(&file)?.is_file()
        && fs::canonicalize(file)?.starts_with(fs::canonicalize(dir)?))
}

pub(crate) fn probe_cross_sysroot(dir: &Path, marker: &str, expected_archive: [u8; 32]) -> SysrootReady {
    match has_sysroot_marker(dir, marker) {
        Ok(true) => {}
        Ok(false) => return SysrootReady::MissingMarker,
        Err(err) if err.kind() == io::ErrorKind::NotFound => return SysrootReady::MissingMarker,
        Err(err) => return SysrootReady::ReadStampFailed(err),
    }
    let probe = || -> io::Result<SysrootReady> {
        let archive = sysroot_stamp(&dir.join(SYSROOT_ARCHIVE_STAMP))?;
        let tree = sysroot_stamp(&dir.join(SYSROOT_TREE_STAMP))?;
        let receipt = sysroot_stamp(&tree_receipt(dir, &expected_archive))?;
        let Some(expected) = receipt else {
            return Ok(if archive.is_none() && tree.is_none() {
                SysrootReady::Unmanaged
            } else {
                SysrootReady::Stale
            });
        };
        if archive != Some(expected_archive) || tree != Some(expected) {
            return Ok(SysrootReady::Stale);
        }
        let path = dir.to_str().ok_or_else(|| io::Error::from(io::ErrorKind::InvalidData))?;
        let observed = crate::native_setting::installed_digest(path, marker)?;
        if observed != expected {
            return Ok(SysrootReady::Stale);
        }
        Ok(SysrootReady::Ready(observed))
    };
    probe().unwrap_or_else(SysrootReady::ReadStampFailed)
}

/// Core state machine ensuring `paths.dir` holds the verified pinned cross-compilation sysroot,
/// using the injectable `fetcher` and `unpacker` seams (sharing verified-archive download and
/// atomic publish with [`ensure_shelf_with`]).
pub fn ensure_cross_sysroot_with(
    paths: &CrossSysrootPaths<'_>,
    mode: ShelfMode,
    fetcher: &mut dyn ArchiveFetcher,
    unpacker: &mut dyn ArchiveUnpacker,
) -> Result<EnsureOutcome, ClangShelfError> {
    let sysroot_dir = Path::new(&paths.dir);
    let sysroot_root = Path::new(&paths.root);
    if paths.root.is_empty()
        || paths.target.is_empty()
        || !paths.target.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.'))
        || matches!(paths.target, "." | "..")
        || sysroot_dir != sysroot_root.join(paths.target)
        || paths.digest != hex_sha256(&paths.sha256)
    {
        return Err(ClangShelfError::Pin {
            host: paths.target.to_owned(),
            detail: "invalid cross-sysroot directory, marker or archive digest".to_owned(),
        });
    }
    crate::include_reads::validate(paths.marker).map_err(|error| ClangShelfError::Pin {
        host: paths.target.to_owned(),
        detail: std::format!("invalid cross-sysroot marker: {error}"),
    })?;

    // 1. Fast-path check: already unpacked and up to date?
    if path_exists_no_follow(sysroot_dir) {
        match probe_cross_sysroot(sysroot_dir, paths.marker, paths.sha256) {
            SysrootReady::Ready(_) | SysrootReady::Unmanaged => {
                return Ok(EnsureOutcome::Hit { shelf_dir: paths.dir.clone() });
            }
            SysrootReady::Stale => {}
            SysrootReady::MissingMarker => {
                return Err(ClangShelfError::Io {
                    path: cat_str(&[&paths.dir]),
                    detail: cat_str(&[
                        "missing expected sysroot marker `",
                        paths.marker,
                        "`; remove `",
                        &paths.dir,
                        "` and retry (or set `",
                        paths.env_var,
                        "`)",
                    ]),
                });
            }
            SysrootReady::ReadStampFailed(err) => {
                return Err(ClangShelfError::Io {
                    path: paths.dir.clone(),
                    detail: std::format!("checking installed sysroot and stamps: {err}"),
                });
            }
        }
    }

    // 2. Respect offline mode before any network or disk mutations.
    if mode == ShelfMode::Offline {
        return Err(ClangShelfError::Offline {
            shelf_dir: cat_str(&[&paths.dir]),
            host: cat_str(&[paths.target]),
            digest: cat_str(&[&paths.digest]),
        });
    }

    // 3. Stream download and verify exact SHA-256 (and size when pinned) BEFORE unpacking.
    let incoming_dir = sysroot_root.join("incoming");
    let stem = cat_str(&[paths.target, ".", &paths.digest]);
    let max_size = paths.size.unwrap_or(MAX_SYSROOT_ARCHIVE_BYTES);
    let (_part_guard, part_path, got_size) = download_verified_archive(
        &incoming_dir,
        &stem,
        paths.url,
        paths.size,
        max_size,
        paths.sha256,
        &paths.digest,
        fetcher,
    )?;

    // 4. Unpack the verified archive into a unique staging directory (auto-removed on error/race).
    let (stage_path, stage_guard) = create_stage_dir(sysroot_root, &stem)?;
    unpacker
        .unpack(&part_path, &stage_path, &[])
        .map_err(|detail| ClangShelfError::Unpack {
            archive: cat_str(&[part_path.to_str().unwrap_or(paths.url)]),
            detail,
        })?;

    // 5. Verify expected marker exists inside the unpacked staging dir, then write archive stamp.
    if !has_sysroot_marker(&stage_path, paths.marker).map_err(|err| ClangShelfError::Unpack {
        archive: cat_str(&[part_path.to_str().unwrap_or(paths.url)]),
        detail: std::format!("checking staged sysroot marker `{}`: {err}", paths.marker),
    })? {
        return Err(ClangShelfError::Unpack {
            archive: cat_str(&[part_path.to_str().unwrap_or(paths.url)]),
            detail: cat_str(&["unpacked sysroot archive is missing expected marker `", paths.marker, "`"]),
        });
    }
    let stamp_path = stage_path.join(SYSROOT_ARCHIVE_STAMP);
    let stamp_body = cat_str(&[&paths.digest, "\n"]);
    File::create_new(&stamp_path)
        .and_then(|mut file| file.write_all(stamp_body.as_bytes()))
        .map_err(|err| ClangShelfError::Io {
            path: cat_str(&[&paths.dir, "/", SYSROOT_ARCHIVE_STAMP]),
            detail: cat_str(&["writing sysroot archive stamp failed: ", io_kind_str(err.kind())]),
        })?;

    let tree_stamp = stage_path.join(SYSROOT_TREE_STAMP);
    let pending_receipt = stage_path.join(".blaze-install-receipt");
    let save_tree = || -> io::Result<()> {
        let path = stage_path.to_str().ok_or_else(|| io::Error::from(io::ErrorKind::InvalidData))?;
        let digest = crate::native_setting::installed_digest(path, paths.marker)?;
        let body = hex_sha256(&digest);
        File::create_new(&tree_stamp)?.write_all(body.as_bytes())?;
        File::create_new(&pending_receipt)?.write_all(body.as_bytes())
    };
    save_tree().map_err(|err| ClangShelfError::Io {
        path: tree_stamp.display().to_string(), detail: err.to_string(),
    })?;

    // The observation before the download cannot authorize moving the current tree.
    // Serialize writers and inspect the stamp again after acquiring the lock.
    let lock_path = sysroot_root.join(".publish.lock");
    let lock_error = |err: io::Error| ClangShelfError::Io {
        path: lock_path.display().to_string(),
        detail: std::format!("locking sysroot publication: {err}"),
    };
    let lock = OpenOptions::new().read(true).write(true).create(true).truncate(false)
        .open(&lock_path).map_err(lock_error)?;
    lock.lock().map_err(lock_error)?;
    let mut displaced = None;
    if path_exists_no_follow(sysroot_dir) {
        match probe_cross_sysroot(sysroot_dir, paths.marker, paths.sha256) {
            SysrootReady::Ready(_) | SysrootReady::Unmanaged => {
                return Ok(EnsureOutcome::Raced { shelf_dir: paths.dir.clone() });
            }
            SysrootReady::MissingMarker => return Err(ClangShelfError::Io {
                path: paths.dir.clone(),
                detail: std::format!("missing sysroot marker `{}` at publication", paths.marker),
            }),
            SysrootReady::ReadStampFailed(err) => return Err(ClangShelfError::Io {
                path: paths.dir.clone(),
                detail: std::format!("reading sysroot stamp at publication: {err}"),
            }),
            SysrootReady::Stale => {
                let old = sysroot_root.join(std::format!(
                    ".stale-{stem}.{}.{}", std::process::id(), STAGE_SEQ.fetch_add(1, Ordering::Relaxed)
                ));
                fs::rename(sysroot_dir, &old).map_err(|err| ClangShelfError::Io {
                    path: paths.dir.clone(),
                    detail: std::format!("moving stale sysroot aside: {err}"),
                })?;
                displaced = Some(old);
            }
        }
    }
    let receipt = tree_receipt(sysroot_dir, &paths.sha256);
    let result = fs::rename(&pending_receipt, &receipt)
        .map_err(|err| ClangShelfError::Io {
            path: receipt.display().to_string(),
            detail: std::format!("publishing verified sysroot digest: {err}"),
        })
        .and_then(|()| publish_stage_dir(&stage_path, stage_guard, sysroot_dir, &paths.dir, got_size, |dir| {
            matches!(probe_cross_sysroot(dir, paths.marker, paths.sha256), SysrootReady::Ready(_))
        }));
    if let Some(old) = displaced {
        if let Err(publish_err) = &result {
            fs::rename(&old, sysroot_dir).map_err(|err| ClangShelfError::Io {
                path: paths.dir.clone(),
                detail: std::format!("{publish_err}; restoring {} failed: {err}", old.display()),
            })?;
        } else {
            drop(RemoveDirOnDrop::new(old));
        }
    }
    result
}

/// Streams a regular file and computes `(byte_len, sha256)`.
fn hash_file(path: &Path, alloc: Alloc<'_>) -> io::Result<(u64, [u8; 32])> {
    let (file, meta) = crate::include_reads::open_artifact(path)?;
    if meta.len() > MAX_SHA256_BYTES {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "file exceeds SHA-256 length limit"));
    }
    let mut file = file.take(meta.len() + 1);
    let mut sha = blaze_sha256::Sha256::new();
    let mut buf = with alloc = alloc {
        let mut buf = Scratch::new();
        buf.try_resize(HASH_BUF_BYTES, 0u8).map_err(|err| io::Error::new(io::ErrorKind::OutOfMemory, err))?;
        buf
    };
    loop {
        let n = file.read(buf.as_mut_slice())?;
        if n == 0 {
            break;
        }
        if file.limit() == 0 {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "file grew while hashing"));
        }
        sha.update(buf.get(..n).ok_or(io::ErrorKind::InvalidData)?);
    }
    crate::include_reads::verify_unchanged(&file, &meta)?;
    Ok((meta.len(), sha.finish()))
}
