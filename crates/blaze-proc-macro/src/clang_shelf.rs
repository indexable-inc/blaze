//! Pinned C toolchain shelf: resolution, on-demand SHA-256-verified HTTPS fetch, and
//! concurrency-safe atomic unpack into `<home>/.blaze/toolchain/clang/<sha256>` (D69, #2916).
//!
//! One home (rule 30) for everything that ensures the host's pinned clang shelf exists:
//! - [`resolve_shelf_paths`] / [`resolve_shelf_paths_in_table`]: pure path resolution from
//!   `pins/clang.json` (`<home>/.blaze/toolchain/clang/<sha256>`, download URL, archive top dir).
//! - [`ensure_clang_shelf`] / [`ensure_clang_shelf_at_root`]: idempotent fast-path hit when
//!   the shelf already exists with every required member; crisp actionable refusal under
//!   [`ShelfMode::Offline`] naming `blaze warm-toolchain` and the exact expected shelf path
//!   (never falling back to an ambient host compiler, rule 3); on-demand streamed HTTPS fetch
//!   via `blaze-http` (`clang-fetch` feature) with exact byte-count + SHA-256 verification
//!   BEFORE unpacking, per-member SHA-256 verification via `blaze_build_script::shelf_pins`,
//!   and atomic staging directory + rename safe under concurrent processes.
//! - [`ensure_shelf_with`]: the exact same state machine over injectable [`ArchiveFetcher`] and
//!   [`ArchiveUnpacker`] seams so tests prove the real code path without hitting GitHub.

use core::fmt;
use core::sync::atomic::{AtomicU64, Ordering};
use core::time::Duration;
use std::collections::BTreeSet;
use std::fs::{self, File, OpenOptions};
use std::io::{self, BufWriter, Read as _, Write as _};
use std::path::{Component, Path, PathBuf};
use std::process::Stdio;
use std::sync::OnceLock;

use blaze_build_script::shelf_pins;
use blaze_build_script::toolchain::{self, ClangPin, Sysroot};
use blaze_core::wait::{Clock as _, Deadline, Monotonic, sleep_until};
use blaze_own::Heap;
use blaze_pins::{CLANG_JSON, CLANG_PATH};

use crate::native_setting::SHELF_DIR;

/// Per-process monotonic sequence so concurrent downloads/unpacks in the same process never
/// collide on temporary `.part` or `.stage-*` names.
static STAGE_SEQ: AtomicU64 = AtomicU64::new(0);

/// Default per-chunk read buffer when streaming archive or shelf member bytes for hashing.
const HASH_BUF_BYTES: usize = 64 * 1024;

/// Buffered write chunk size when writing a downloaded archive `.part` file.
const WRITE_BUF_BYTES: usize = 256 * 1024;

/// Maximum time an `ArchiveUnpacker` (`tar -xJf`) call may take before being killed (rule 18).
const UNPACK_DEADLINE: Duration = Duration::from_secs(10 * 60);

/// Poll interval while waiting for `tar` to finish under [`UNPACK_DEADLINE`].
const UNPACK_POLL_STEP: Duration = Duration::from_millis(50);

/// Maximum time `tar --version` may take when detecting GNU vs BSD tar flavor (rule 18).
const TAR_PROBE_DEADLINE: Duration = Duration::from_secs(5);

/// Maximum stderr/stdout bytes kept from a `tar --version` probe or failed `tar` invocation (rule 18).
const MAX_TAR_STDERR_BYTES: usize = 8 * 1024;

/// Maximum symlink resolution hops allowed when extracting dangling symlink targets from a
/// verified LLVM archive (rule 18).
const MAX_SYMLINK_HOPS: usize = 8;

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
    /// `pins/clang.json` has no valid row or sysroot for `host`.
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
    /// An extracted program binary failed `pins/clang.json` `shelf_programs` SHA-256 verification;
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
/// `host` under `home` from the compiled-in `pins/clang.json`. Pure (no filesystem or network IO).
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
        .filter(|top| !top.is_empty())
        .ok_or_else(|| ClangShelfError::Pin {
            host: host.to_owned(),
            detail: std::format!("pinned archive `{}` does not end with `.tar.xz`", pin.name),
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
    let trimmed = home.trim_end_matches('/');
    let shelf_root = if trimmed.is_empty() && home.starts_with('/') {
        std::format!("/{SHELF_DIR}")
    } else {
        std::format!("{trimmed}/{SHELF_DIR}")
    };
    resolve_shelf_paths_at_root(pin_table, &shelf_root, host)
}

/// Checks whether `shelf_dir` is an existing directory containing every required member for
/// `sysroot` (`fs::metadata` follows symlinks, matching `native_setting.rs`).
pub fn shelf_complete(shelf_dir: &Path, sysroot: Sysroot) -> Result<(), &'static str> {
    let is_dir = fs::metadata(shelf_dir).map(|m| m.is_dir()).unwrap_or(false);
    if !is_dir {
        let first = toolchain::shelf_members_for(sysroot).first().copied().unwrap_or("bin/clang");
        return Err(first);
    }
    match toolchain::shelf_missing_for(sysroot, |member| fs::metadata(shelf_dir.join(member)).is_ok()) {
        None => Ok(()),
        Some(missing) => Err(missing),
    }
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

fn detect_tar_flavor(tar_bin: &str) -> TarFlavor {
    *TAR_FLAVOR.get_or_init(|| probe_tar_flavor(tar_bin))
}

fn probe_tar_flavor(tar_bin: &str) -> TarFlavor {
    #[expect(
        clippy::disallowed_methods,
        reason = "one-time bounded `tar --version` probe detects GNU vs BSD tar wildcard support"
    )]
    let Ok(mut child) = std::process::Command::new(tar_bin)
        .arg("--version")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    else {
        return TarFlavor::Unknown;
    };

    let clock = Monotonic::new();
    let deadline = Deadline::after(clock.now(), TAR_PROBE_DEADLINE);
    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) => break status,
            Ok(None) => {
                let now = clock.now();
                if deadline.passed(now) {
                    let _ = child.kill();
                    let _ = child.wait();
                    return TarFlavor::Unknown;
                }
                let next_step = Deadline::after(now, UNPACK_POLL_STEP).min(deadline);
                let _ = sleep_until("clang_shelf.tar_probe", next_step, &clock);
            }
            Err(_) => {
                let _ = child.kill();
                let _ = child.wait();
                return TarFlavor::Unknown;
            }
        }
    };
    if !status.success() {
        return TarFlavor::Unknown;
    }
    let mut out = std::vec::Vec::new();
    if let Some(mut stdout) = child.stdout.take() {
        let _ = stdout.by_ref().take(MAX_TAR_STDERR_BYTES as u64).read_to_end(&mut out);
    }
    if let Some(mut stderr) = child.stderr.take() {
        let _ = stderr.by_ref().take(MAX_TAR_STDERR_BYTES as u64).read_to_end(&mut out);
    }
    let text = std::string::String::from_utf8_lossy(&out);
    if text.contains("GNU tar") {
        TarFlavor::Gnu
    } else if text.contains("bsdtar") || text.contains("libarchive") {
        TarFlavor::Bsd
    } else {
        TarFlavor::Unknown
    }
}

/// Default unpacker invoking the host's `tar -xJf` under [`UNPACK_DEADLINE`].
///
/// Only ever called AFTER the archive's exact byte size and whole-archive SHA-256 have already
/// been verified against `pins/clang.json`, and its extracted binaries are verified individually
/// against `shelf_programs` SHA-256 rows before atomic publish.
pub struct TarXzUnpacker;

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

        let flavor = detect_tar_flavor(tar_bin);
        let mut effective_members = std::vec::Vec::with_capacity(members.len());
        let mut used_wildcard = false;
        for member in members {
            // Linux LLVM archives store `lib/libclang.so` as a versioned symlink chain
            // (`libclang.so -> libclang.so.23.1 -> libclang.so.23.1.4`). Expanding `.so`
            // members to `.so*` when `tar` supports wildcards extracts the entire chain in one
            // decompression pass; `resolve_dangling_symlinks` still catches any remaining hops.
            if matches!(flavor, TarFlavor::Gnu | TarFlavor::Bsd)
                && member.ends_with(".so")
                && !member.contains(['*', '?', '['])
            {
                effective_members.push(std::format!("{member}*"));
                used_wildcard = true;
            } else {
                effective_members.push(member.clone());
            }
        }

        #[expect(
            clippy::disallowed_methods,
            reason = "tar -xJf unpacks the already SHA-256-verified LLVM .tar.xz with explicit current_dir(stage_dir) until blaze-xz exists"
        )]
        let mut cmd = std::process::Command::new(tar_bin);
        cmd.current_dir(stage_dir);
        if flavor == TarFlavor::Gnu && used_wildcard {
            cmd.arg("--wildcards");
        }
        cmd.arg("-xJf")
            .arg(archive_path)
            .arg("-C")
            .arg(stage_dir)
            .arg("--strip-components=1")
            .args(&effective_members)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::piped());

        let mut child = cmd
            .spawn()
            .map_err(|err| std::format!("failed to start `{tar_bin}`: {err}"))?;

        let clock = Monotonic::new();
        let deadline = Deadline::after(clock.now(), UNPACK_DEADLINE);
        let status = loop {
            match child.try_wait() {
                Ok(Some(status)) => break status,
                Ok(None) => {
                    let now = clock.now();
                    if deadline.passed(now) {
                        let _ = child.kill();
                        let _ = child.wait();
                        return Err(std::format!(
                            "`{tar_bin} -xJf` exceeded its {}s deadline",
                            UNPACK_DEADLINE.as_secs()
                        ));
                    }
                    let next_step = Deadline::after(now, UNPACK_POLL_STEP).min(deadline);
                    let _ = sleep_until("clang_shelf.tar_unpack", next_step, &clock);
                }
                Err(err) => {
                    let _ = child.kill();
                    let _ = child.wait();
                    return Err(std::format!("waiting on `{tar_bin}` failed: {err}"));
                }
            }
        };

        if status.success() {
            return Ok(());
        }

        let mut stderr_buf = std::vec::Vec::new();
        if let Some(mut stderr) = child.stderr.take() {
            let mut limited = stderr.by_ref().take(MAX_TAR_STDERR_BYTES as u64);
            let _ = limited.read_to_end(&mut stderr_buf);
        }
        let stderr_text = std::string::String::from_utf8_lossy(&stderr_buf);
        let stderr_trimmed = stderr_text.trim();
        if stderr_trimmed.is_empty() {
            Err(std::format!("`{tar_bin} -xJf` exited with {status}"))
        } else {
            Err(std::format!("`{tar_bin} -xJf` exited with {status}: {stderr_trimmed}"))
        }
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
                    got = got.saturating_add(bytes.len() as u64);
                    sink(&bytes)?;
                    if let Some(progress) = self.on_progress.as_deref_mut()
                        && got >= last_reported.saturating_add(REPORT_STEP)
                    {
                        last_reported = got;
                        progress(got, expected_size);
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

/// Drop guard that removes a temporary `.part` file unless disarmed.
struct RemoveFileOnDrop {
    path: Option<PathBuf>,
}

impl RemoveFileOnDrop {
    fn new(path: PathBuf) -> Self {
        Self { path: Some(path) }
    }
}

impl Drop for RemoveFileOnDrop {
    fn drop(&mut self) {
        if let Some(path) = self.path.take() {
            let _ = fs::remove_file(path);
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
            let _ = fs::remove_dir_all(path);
        }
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

fn ensure_with_default_transport(
    pin_table: &str,
    paths: &ShelfPaths<'_>,
    mode: ShelfMode,
    tls: TlsCertPlaces<'_>,
    heap: &'static Heap,
    on_progress: Option<&mut dyn FnMut(u64, u64)>,
) -> Result<EnsureOutcome, ClangShelfError> {
    #[cfg(feature = "clang-fetch")]
    {
        let mut fetcher = HttpArchiveFetcher { tls, heap, on_progress };
        let mut unpacker = TarXzUnpacker;
        ensure_shelf_with(pin_table, paths, mode, &mut fetcher, &mut unpacker, heap)
    }
    #[cfg(not(feature = "clang-fetch"))]
    {
        let _ = (tls, on_progress);
        struct NoFetch {
            shelf_dir: std::string::String,
            host: std::string::String,
        }
        impl ArchiveFetcher for NoFetch {
            fn fetch(
                &mut self,
                _url: &str,
                _expected_size: u64,
                _sink: &mut dyn FnMut(&[u8]) -> Result<(), std::string::String>,
            ) -> Result<(), std::string::String> {
                Err(std::format!(
                    "built without clang-fetch for {} at {}",
                    self.host,
                    self.shelf_dir
                ))
            }
        }
        // Still allow fast-path hit, offline error, or verified pre-staged archive before refusing.
        let mut fetcher = NoFetch { shelf_dir: paths.dir.clone(), host: paths.pin.target.to_owned() };
        let mut unpacker = TarXzUnpacker;
        match ensure_shelf_with(pin_table, paths, mode, &mut fetcher, &mut unpacker, heap) {
            Err(ClangShelfError::Http { url, .. }) => Err(ClangShelfError::NoFetchSupport {
                shelf_dir: paths.dir.clone(),
                host: paths.pin.target.to_owned(),
                url,
            }),
            other => other,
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

    // 1. Fast-path check: already present?
    if fs::symlink_metadata(shelf_dir).is_ok() {
        return match shelf_complete(shelf_dir, paths.sysroot) {
            Ok(()) => Ok(EnsureOutcome::Hit { shelf_dir: paths.dir.clone() }),
            Err(member) => Err(ClangShelfError::Incomplete {
                shelf_dir: paths.dir.clone(),
                member,
            }),
        };
    }

    // 2. Respect offline mode before any network or disk mutations.
    if mode == ShelfMode::Offline {
        return Err(ClangShelfError::Offline {
            shelf_dir: paths.dir.clone(),
            host: paths.pin.target.to_owned(),
            digest: paths.digest.clone(),
        });
    }

    // 3. Prepare shelf root & incoming directories.
    let incoming_dir = shelf_root.join("incoming");
    fs::create_dir_all(&incoming_dir).map_err(|err| ClangShelfError::Io {
        path: incoming_dir.display().to_string(),
        detail: std::format!("create incoming directory: {err}"),
    })?;

    // 4. Obtain a verified archive file (either pre-staged `<root>/<digest>.tar.xz` or fresh
    //    streamed download into a process-unique `.part` file).
    let pre_staged = shelf_root.join(std::format!("{}.tar.xz", paths.digest));
    let (_part_guard, archive_path, archive_bytes) = if fs::metadata(&pre_staged).map(|m| m.is_file()).unwrap_or(false) {
        let (got_size, got_sha) = hash_file(&pre_staged).map_err(|err| ClangShelfError::Io {
            path: pre_staged.display().to_string(),
            detail: std::format!("reading pre-staged archive: {err}"),
        })?;
        if got_size != paths.pin.size || got_sha != paths.pin.sha256 {
            return Err(ClangShelfError::SizeOrDigestMismatch {
                url: pre_staged.display().to_string(),
                expected_size: paths.pin.size,
                got_size,
                expected_sha256: paths.digest.clone(),
                got_sha256: std::format!("{}", blaze_hex::Hex(&got_sha)),
            });
        }
        (None, pre_staged, got_size)
    } else {
        let seq = STAGE_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let part_path = incoming_dir.join(std::format!("{}.{pid}.{seq}.tar.xz.part", paths.digest));
        let part_guard = RemoveFileOnDrop::new(part_path.clone());
        let file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&part_path)
            .map_err(|err| ClangShelfError::Io {
                path: part_path.display().to_string(),
                detail: std::format!("create partial archive: {err}"),
            })?;
        let mut writer = BufWriter::with_capacity(WRITE_BUF_BYTES, file);
        let mut sha = blaze_sha256::Sha256::new();
        let mut got_size: u64 = 0;
        let mut write_err: Option<std::string::String> = None;
        let max_size = paths.pin.size;
        let mut exceeded_size = false;

        let fetch_res = fetcher.fetch(&paths.url, paths.pin.size, &mut |chunk| {
            sha.update(chunk);
            got_size = got_size.saturating_add(chunk.len() as u64);
            if got_size > max_size {
                exceeded_size = true;
                return Err(std::format!(
                    "response exceeded pinned size {} bytes (got at least {} bytes)",
                    max_size, got_size
                ));
            }
            if let Err(err) = writer.write_all(chunk) {
                let msg = std::format!("writing partial archive: {err}");
                write_err = Some(msg.clone());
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
                url: paths.url.clone(),
                expected_size: paths.pin.size,
                got_size,
                expected_sha256: paths.digest.clone(),
                got_sha256: std::format!("{}", blaze_hex::Hex(&got_sha)),
            });
        }
        if let Err(detail) = fetch_res {
            return Err(ClangShelfError::Http { url: paths.url.clone(), detail });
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
        if got_size != paths.pin.size || got_sha != paths.pin.sha256 {
            return Err(ClangShelfError::SizeOrDigestMismatch {
                url: paths.url.clone(),
                expected_size: paths.pin.size,
                got_size,
                expected_sha256: paths.digest.clone(),
                got_sha256: std::format!("{}", blaze_hex::Hex(&got_sha)),
            });
        }

        (Some(part_guard), part_path, got_size)
    };

    // 5. Unpack into a process+sequence-unique staging directory (cleaned up automatically on any
    //    error or race loss).
    let seq = STAGE_SEQ.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let stage_path = shelf_root.join(std::format!(".stage-{}.{pid}.{seq}", paths.digest));
    fs::create_dir(&stage_path).map_err(|err| ClangShelfError::Io {
        path: stage_path.display().to_string(),
        detail: std::format!("create staging directory: {err}"),
    })?;
    let mut stage_guard = RemoveDirOnDrop::new(stage_path.clone());

    let required_members = toolchain::shelf_members_for(paths.sysroot);
    let mut archive_members: std::vec::Vec<std::string::String> =
        std::vec::Vec::with_capacity(required_members.len());
    for member in required_members {
        archive_members.push(std::format!("{}/{member}", paths.archive_top));
    }

    unpacker
        .unpack(&archive_path, &stage_path, &archive_members)
        .map_err(|detail| ClangShelfError::Unpack {
            archive: archive_path.display().to_string(),
            detail,
        })?;

    // 5b. Follow and extract any dangling symlink targets within the archive (e.g.
    //     `lib/libclang.so -> libclang.so.23.1 -> libclang.so.23.1.4` when an unpacker did not
    //     expand wildcards or a symlink targets a different name), refusing escaping targets or
    //     cycles loudly so no extracted symlink in the published shelf is ever dangling.
    resolve_dangling_symlinks(&archive_path, &stage_path, &paths.archive_top, unpacker).map_err(
        |detail| ClangShelfError::Unpack {
            archive: archive_path.display().to_string(),
            detail,
        },
    )?;

    // 6. Verify every pinned binary in `shelf_programs` via `shelf_pins::check_member` BEFORE
    //    publishing the staging directory.
    let alloc = heap.alloc();
    let programs = shelf_pins::shelf_programs(pin_table, paths.pin.target, alloc).map_err(|err| {
        ClangShelfError::Pin {
            host: paths.pin.target.to_owned(),
            detail: std::format!("{err}"),
        }
    })?;
    for row in programs.iter().copied() {
        let member_path = stage_path.join(row.shelf_path);
        let (_, got_sha) = hash_file(&member_path).map_err(|err| ClangShelfError::MemberPin {
            member: row.member.to_owned(),
            detail: std::format!("reading extracted `{}`: {err}", row.shelf_path),
        })?;
        let _proof = shelf_pins::check_member(paths.pin.target, row, got_sha).map_err(|err| {
            ClangShelfError::MemberPin {
                member: row.member.to_owned(),
                detail: std::format!("{err}"),
            }
        })?;
    }

    // 7. Verify all required shelf members exist inside `stage_path`.
    if let Err(member) = shelf_complete(&stage_path, paths.sysroot) {
        return Err(ClangShelfError::Incomplete {
            shelf_dir: stage_path.display().to_string(),
            member,
        });
    }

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
                if fs::symlink_metadata(&ld_lld).is_err() && fs::metadata(&lld).is_ok() {
                    let _ = std::os::unix::fs::symlink("lld", &ld_lld);
                }
            }
        }
    }

    // 9. Atomically publish `<stage>` -> `<shelf_root>/<digest>`.
    match fs::rename(&stage_path, shelf_dir) {
        Ok(()) => {
            stage_guard.disarm();
            Ok(EnsureOutcome::Fetched {
                shelf_dir: paths.dir.clone(),
                bytes: archive_bytes,
            })
        }
        Err(rename_err) => {
            // Concurrent process may have won the race and published a complete verified shelf.
            if shelf_complete(shelf_dir, paths.sysroot).is_ok() {
                Ok(EnsureOutcome::Raced { shelf_dir: paths.dir.clone() })
            } else {
                Err(ClangShelfError::Io {
                    path: paths.dir.clone(),
                    detail: std::format!(
                        "atomic publish rename from {} failed: {rename_err}",
                        stage_path.display()
                    ),
                })
            }
        }
    }
}

/// Resolves a symlink `target` relative to `link_rel` (a stage-relative path such as
/// `lib/libclang.so`), returning the normalized forward-slash archive-relative path (such as
/// `lib/libclang.so.23.1`). Refuses absolute paths and `..` traversals that escape the staging
/// directory root.
fn resolve_stage_symlink_target(
    link_rel: &Path,
    target: &Path,
) -> Result<std::string::String, std::string::String> {
    if target.is_absolute() {
        return Err(std::format!(
            "extracted symlink `{}` points to absolute target `{}` outside the archive",
            link_rel.display(),
            target.display()
        ));
    }
    let mut parts: std::vec::Vec<std::string::String> = std::vec::Vec::new();
    if let Some(parent) = link_rel.parent() {
        for comp in parent.components() {
            if let Component::Normal(seg) = comp {
                let s = seg.to_str().ok_or_else(|| {
                    std::format!("non-UTF-8 directory component in symlink `{}`", link_rel.display())
                })?;
                parts.push(s.to_owned());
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
                parts.push(s.to_owned());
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
    Ok(parts.join("/"))
}

/// Walks `stage_dir` deterministically (without following symlinked directories) and returns
/// `(link_rel, resolved_target_rel)` for every extracted symlink whose target cannot currently be
/// reached (`fs::metadata` fails).
fn collect_dangling_symlinks(
    stage_dir: &Path,
) -> Result<std::vec::Vec<(std::string::String, std::string::String)>, std::string::String> {
    let mut dangling = std::vec::Vec::new();
    let mut dirs = std::vec![PathBuf::new()];
    while let Some(rel_dir) = dirs.pop() {
        let abs_dir = if rel_dir.as_os_str().is_empty() {
            stage_dir.to_path_buf()
        } else {
            stage_dir.join(&rel_dir)
        };
        let read_dir = fs::read_dir(&abs_dir).map_err(|err| {
            std::format!("scanning staged directory `{}` for symlinks: {err}", abs_dir.display())
        })?;
        let mut names: std::vec::Vec<std::ffi::OsString> = std::vec::Vec::new();
        for entry in read_dir {
            let entry = entry.map_err(|err| {
                std::format!("reading staged directory `{}`: {err}", abs_dir.display())
            })?;
            names.push(entry.file_name());
        }
        names.sort_unstable();
        for name in names {
            let rel_path = if rel_dir.as_os_str().is_empty() {
                PathBuf::from(&name)
            } else {
                rel_dir.join(&name)
            };
            let abs_path = stage_dir.join(&rel_path);
            let sym_meta = fs::symlink_metadata(&abs_path).map_err(|err| {
                std::format!("inspecting staged entry `{}`: {err}", rel_path.display())
            })?;
            if sym_meta.file_type().is_symlink() {
                if fs::metadata(&abs_path).is_err() {
                    let target = fs::read_link(&abs_path).map_err(|err| {
                        std::format!("reading symlink target `{}`: {err}", rel_path.display())
                    })?;
                    let target_rel = resolve_stage_symlink_target(&rel_path, &target)?;
                    dangling.push((rel_path.to_string_lossy().into_owned(), target_rel));
                }
            } else if sym_meta.file_type().is_dir() {
                dirs.push(rel_path);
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
) -> Result<(), std::string::String> {
    let mut requested: BTreeSet<std::string::String> = BTreeSet::new();
    for _hop in 0..MAX_SYMLINK_HOPS {
        let dangling = collect_dangling_symlinks(stage_path)?;
        if dangling.is_empty() {
            return Ok(());
        }
        let mut missing: BTreeSet<std::string::String> = BTreeSet::new();
        for (_, target_rel) in &dangling {
            if fs::symlink_metadata(stage_path.join(target_rel)).is_err() {
                missing.insert(target_rel.clone());
            }
        }
        if missing.is_empty() {
            let pairs: std::vec::Vec<std::string::String> = dangling
                .iter()
                .map(|(link, target)| std::format!("`{link}` -> `{target}`"))
                .collect();
            return Err(std::format!(
                "dangling symlink cycle in staged clang shelf: {}",
                pairs.join(", ")
            ));
        }
        let mut archive_targets = std::vec::Vec::with_capacity(missing.len());
        for target_rel in missing {
            if !requested.insert(target_rel.clone()) {
                return Err(std::format!(
                    "symlink target `{target_rel}` remained missing after extraction from archive"
                ));
            }
            archive_targets.push(std::format!("{archive_top}/{target_rel}"));
        }
        unpacker.unpack(archive_path, stage_path, &archive_targets)?;
    }

    let remaining = collect_dangling_symlinks(stage_path)?;
    if remaining.is_empty() {
        return Ok(());
    }
    let pairs: std::vec::Vec<std::string::String> = remaining
        .iter()
        .map(|(link, target)| std::format!("`{link}` -> `{target}`"))
        .collect();
    Err(std::format!(
        "dangling symlinks remained after {MAX_SYMLINK_HOPS} resolution hops: {}",
        pairs.join(", ")
    ))
}

/// Streams a regular file and computes `(byte_len, sha256)`.
fn hash_file(path: &Path) -> io::Result<(u64, [u8; 32])> {
    let mut file = File::open(path)?;
    let mut sha = blaze_sha256::Sha256::new();
    let mut buf = std::vec![0u8; HASH_BUF_BYTES];
    let mut total: u64 = 0;
    loop {
        let n = file.read(&mut buf)?;
        if n == 0 {
            break;
        }
        sha.update(&buf[..n]);
        total = total.saturating_add(n as u64);
    }
    Ok((total, sha.finish()))
}
