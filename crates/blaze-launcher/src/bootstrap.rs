//! Thin OS driver for `blaze-launcher bootstrap --bundle-stdin --expected-digest <hex> --home <dir>`.
//!
//! All framing, digest pinning, path validation, local-store diffing, `BZWC01` decoding,
//! `BLPS` verification, and atomic promotion ordering live in the pure sans-IO core
//! [`crate::bootstrap_stream`]. This module only streams stdin chunks, probes local store files,
//! enforces no-symlink / `O_EXCL` staging invariants, and executes emitted [`BootstrapEffect`]
//! values on the host filesystem.

#![forbid(unsafe_code)]

use core::alloc::Allocator;
use core::fmt;
use core::sync::atomic::{AtomicU64, Ordering};
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read as _, Write as _};
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

use blaze_cas::plain::check_segment;
use blaze_ids::ContentId;
use blaze_own::{DropWith, LinearGuard, SharedAlloc, cap::Vec as CapVec};

use crate::write_stderr_line;
use crate::bootstrap_stream::{
    BOOTSTRAP_USAGE, BootstrapArgs, BootstrapCliOutcome, BootstrapEffect, BootstrapError,
    BootstrapSummary, BootstrapUnpacker, LocalStoreView, BundleDirEntry, parse_bootstrap_args,
};

/// Exit status for malformed CLI invocations.
const EXIT_BAD_ARGS: i32 = 2;
/// Exit status for stream, verification, or filesystem failures.
const EXIT_FAILED: i32 = 1;
/// Streaming stdin chunk size (64 KiB: zero full-bundle RAM buffering).
const STDIN_CHUNK_BYTES: usize = 65_536;

static RUN_COUNTER: AtomicU64 = AtomicU64::new(1);

fn next_staging_nonce() -> u64 {
    // Only the sequence number is shared. It publishes no staging data.
    let seq = RUN_COUNTER.fetch_add(1, Ordering::Relaxed);
    let pid = u64::from(std::process::id());
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0u128, |d| d.as_nanos());
    let mut seed = [0u8; 32];
    let (process, timestamp) = seed.split_at_mut(16);
    let (process_id, sequence) = process.split_at_mut(8);
    process_id.copy_from_slice(&pid.to_le_bytes());
    sequence.copy_from_slice(&seq.to_le_bytes());
    timestamp.copy_from_slice(&nanos.to_le_bytes());
    let mixed = ContentId::of("blaze-launcher bootstrap staging nonce v1", &seed);
    crate::bootstrap_stream::segment_id_of(mixed)
}

/// Typed driver failure wrapping sans-IO unpacker errors and host IO errors without lossy erasure.
#[derive(Debug)]
pub(crate) enum DriverError {
    Core(BootstrapError),
    SymlinkRefused { action: &'static str },
    ExistingReleaseMismatch { action: &'static str },
    Io { action: &'static str, detail: io::Error },
}

impl fmt::Display for DriverError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Core(err) => write!(f, "{err}"),
            Self::SymlinkRefused { action } => {
                write!(f, "{action}: refused symlink inside bootstrap home tree")
            }
            Self::ExistingReleaseMismatch { action } => {
                write!(f, "{action}: existing immutable release directory disagreed with verified manifest")
            }
            Self::Io { action, detail } => write!(f, "{action}: {detail}"),
        }
    }
}

impl core::error::Error for DriverError {}

/// Normalizes trailing separators and `.` components off `home` (preserving root `/` and
/// Windows drive roots like `C:\`) so `fs::symlink_metadata` inspects a symlinked home directory
/// itself instead of dereferencing it via trailing `/` or `/.`.
fn home_for_lstat(home: &Path) -> PathBuf {
    let mut normalized = PathBuf::new();
    for component in home.components() {
        if matches!(component, std::path::Component::CurDir) && !normalized.as_os_str().is_empty() {
            continue;
        }
        normalized.push(component.as_os_str());
    }
    if normalized.as_os_str().is_empty() {
        return home.to_path_buf();
    }
    normalized
}

/// Opens a regular file without following leaf symlinks/reparse points or blocking on FIFOs, then
/// reads strictly `expected_len` bytes (failing if the file grew or is shorter/non-regular).
fn read_regular_exact_len(path: &Path, expected_len: u64) -> io::Result<std::vec::Vec<u8>> {
    let mut options = OpenOptions::new();
    options.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt as _;
        use blaze_sys::posix::io::OpenFlags;
        let flags = OpenFlags::NO_FOLLOW
            .with(OpenFlags::NONBLOCK)
            .with(OpenFlags::CLOSE_ON_EXEC);
        options.custom_flags(core::ffi::c_int::from_ne_bytes(flags.bits().to_ne_bytes()));
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt as _;
        const FILE_FLAG_OPEN_REPARSE_POINT: u32 = 0x0020_0000;
        options.custom_flags(FILE_FLAG_OPEN_REPARSE_POINT);
    }
    let file = options.open(path)?;
    let meta = file.metadata()?;
    #[cfg(windows)]
    {
        use std::os::windows::fs::MetadataExt as _;
        const FILE_ATTRIBUTE_REPARSE_POINT: u32 = 0x0400;
        if (meta.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT) != 0 {
            return Err(io::Error::from(io::ErrorKind::InvalidData));
        }
    }
    if !meta.is_file() || meta.len() != expected_len {
        return Err(io::Error::from(io::ErrorKind::InvalidData));
    }
    let cap = usize::try_from(expected_len).map_err(|_| io::Error::from(io::ErrorKind::InvalidData))?;
    let mut bytes = std::vec::Vec::new();
    bytes
        .try_reserve_exact(cap)
        .map_err(|_| io::Error::from(io::ErrorKind::OutOfMemory))?;
    file.take(expected_len.saturating_add(1)).read_to_end(&mut bytes)?;
    if bytes.len() != cap {
        return Err(io::Error::from(io::ErrorKind::InvalidData));
    }
    Ok(bytes)
}

/// Rejects any symlink along `rel` under `home` (every existing ancestor component and leaf) so
/// pre-planted symlinks inside `$BLAZE_HOME` can never redirect bootstrap writes or cleanup.
fn ensure_no_symlink_components(
    home: &Path,
    rel: &str,
    action: &'static str,
) -> Result<PathBuf, DriverError> {
    let lstat_home = home_for_lstat(home);
    match fs::symlink_metadata(&lstat_home) {
        Ok(meta) if meta.file_type().is_symlink() => {
            return Err(DriverError::SymlinkRefused { action });
        }
        Ok(_) => {}
        Err(err) if err.kind() == io::ErrorKind::NotFound => {}
        Err(detail) => return Err(DriverError::Io { action, detail }),
    }
    let mut current = lstat_home;
    for segment in rel.split('/') {
        current.push(segment);
        match fs::symlink_metadata(&current) {
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    return Err(DriverError::SymlinkRefused { action });
                }
            }
            Err(err) if err.kind() == io::ErrorKind::NotFound => {}
            Err(detail) => return Err(DriverError::Io { action, detail }),
        }
    }
    Ok(current)
}

struct OsLocalStoreView<'a> {
    home: &'a Path,
}

impl LocalStoreView for OsLocalStoreView<'_> {
    fn has_verified_segment(&self, store_rel_path: &str, seg_meta: BundleDirEntry) -> bool {
        let Ok(full) =
            ensure_no_symlink_components(self.home, store_rel_path, "probing cached BLPS segment")
        else {
            return false;
        };
        let Ok(bytes) = read_regular_exact_len(&full, seg_meta.extent.len) else {
            return false;
        };
        seg_meta.verify_raw(&bytes).is_ok()
    }
}

fn ensure_parent_dir(path: &Path) -> Result<(), DriverError> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).map_err(|detail| DriverError::Io {
            action: "creating parent directory",
            detail,
        })?;
    }
    Ok(())
}

#[cfg(unix)]
fn sync_dir(dir_path: &Path, action: &'static str) -> Result<(), DriverError> {
    let dir = File::open(dir_path).map_err(|detail| DriverError::Io { action, detail })?;
    dir.sync_all().map_err(|detail| DriverError::Io { action, detail })?;
    Ok(())
}

#[cfg(not(unix))]
fn sync_dir(_dir_path: &Path, _action: &'static str) -> Result<(), DriverError> {
    Ok(())
}

#[cfg(unix)]
fn sync_parent_dir(path: &Path) -> Result<(), DriverError> {
    if let Some(parent) = path.parent() {
        sync_dir(parent, "syncing parent directory")?;
    }
    Ok(())
}

#[cfg(not(unix))]
fn sync_parent_dir(_path: &Path) -> Result<(), DriverError> {
    Ok(())
}

fn verify_existing_release_matches(src_dir: &Path, dst_dir: &Path) -> Result<(), DriverError> {
    let dst_meta = fs::symlink_metadata(dst_dir).map_err(|detail| DriverError::Io {
        action: "inspecting existing release directory",
        detail,
    })?;
    if !dst_meta.is_dir() || dst_meta.file_type().is_symlink() {
        return Err(DriverError::ExistingReleaseMismatch {
            action: "existing release target is not a real directory",
        });
    }
    let dst_manifest_path = dst_dir.join("manifest.txt");
    let dst_manifest_meta = fs::symlink_metadata(&dst_manifest_path).map_err(|detail| {
        DriverError::Io { action: "inspecting existing release manifest", detail }
    })?;
    if !dst_manifest_meta.is_file() || dst_manifest_meta.file_type().is_symlink() {
        return Err(DriverError::ExistingReleaseMismatch {
            action: "existing release manifest is missing or a symlink",
        });
    }
    let src_manifest = fs::read(src_dir.join("manifest.txt")).map_err(|detail| DriverError::Io {
        action: "reading staged release manifest for comparison",
        detail,
    })?;
    // Read at most one byte past the staged manifest, even if the existing file grows.
    let expected_len = u64::try_from(src_manifest.len()).map_err(|cause| DriverError::Io {
        action: "representing staged manifest length",
        detail: io::Error::new(io::ErrorKind::InvalidData, cause),
    })?;
    if dst_manifest_meta.len() != expected_len {
        return Err(DriverError::ExistingReleaseMismatch {
            action: "checking existing release manifest length",
        });
    }
    let dst_manifest = read_regular_exact_len(&dst_manifest_path, expected_len).map_err(|detail| {
        if detail.kind() == io::ErrorKind::InvalidData {
            DriverError::ExistingReleaseMismatch {
                action: "reading existing release manifest for comparison",
            }
        } else {
            DriverError::Io {
                action: "reading existing release manifest for comparison",
                detail,
            }
        }
    })?;
    if src_manifest != dst_manifest {
        return Err(DriverError::ExistingReleaseMismatch {
            action: "verifying existing immutable release directory",
        });
    }
    Ok(())
}

#[derive(Default)]
struct OwnedArtifacts {
    staging_dir_created: bool,
    temp_pointer_created: bool,
}

fn ensure_owned_staging_dir(
    staging_file: &Path,
    owned: &mut OwnedArtifacts,
) -> Result<(), DriverError> {
    if owned.staging_dir_created {
        return Ok(());
    }
    let Some(staging_dir) = staging_file.parent() else {
        return Ok(());
    };
    ensure_parent_dir(staging_dir)?;
    fs::create_dir(staging_dir).map_err(|detail| DriverError::Io {
        action: "creating exclusive private staging directory",
        detail,
    })?;
    owned.staging_dir_created = true;
    Ok(())
}

// No check-then-rename: another publisher can occupy the name between calls.
// Exclusive rename also works on volumes that cannot create hard links.
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn rename_exclusive(src: &Path, dst: &Path) -> io::Result<()> {
    use std::ffi::CString;
    use std::os::unix::ffi::OsStrExt as _;
    use blaze_sys::posix::io::CWD;
    use blaze_sys::posix::proc::{RenameFlags, rename_at_ex};

    let src = CString::new(src.as_os_str().as_bytes())?;
    let dst = CString::new(dst.as_os_str().as_bytes())?;
    rename_at_ex(
        CWD,
        blaze_sys::Path::new(&src),
        CWD,
        blaze_sys::Path::new(&dst),
        RenameFlags::EXCL,
    )
    .map_err(|errno| io::Error::from_raw_os_error(i32::from(errno.raw())))
}

fn execute_effect<A: Allocator>(
    home: &Path,
    effect: BootstrapEffect<A>,
    owned: &mut OwnedArtifacts,
) -> Result<(), DriverError> {
    match effect {
        BootstrapEffect::WriteStagedSegment { staged_path, data, .. } => {
            let dst = ensure_no_symlink_components(
                home,
                staged_path.as_str(),
                "staging verified BLPS segment",
            )?;
            ensure_owned_staging_dir(&dst, owned)?;
            let mut file = OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&dst)
                .map_err(|detail| DriverError::Io {
                    action: "creating exclusive staged BLPS segment",
                    detail,
                })?;
            for (_offset, chunk) in data.chunks() {
                file.write_all(chunk).map_err(|detail| DriverError::Io {
                    action: "writing page-aligned BLPS chunk",
                    detail,
                })?;
            }
            file.sync_all().map_err(|detail| DriverError::Io {
                action: "syncing staged BLPS segment",
                detail,
            })?;
        }
        BootstrapEffect::PromoteSegment { from_staged, to_store, digest } => {
            let src = ensure_no_symlink_components(
                home,
                from_staged.as_str(),
                "reading staged BLPS segment",
            )?;
            let dst = ensure_no_symlink_components(
                home,
                to_store.as_str(),
                "promoting verified BLPS segment",
            )?;
            ensure_parent_dir(&dst)?;
            // Store names contain only 64 digest bits. Publish the synced inode
            // without replacing an occupied name, even if another writer wins.
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            let published = rename_exclusive(&src, &dst);
            #[cfg(not(any(target_os = "linux", target_os = "macos")))]
            let published = fs::hard_link(&src, &dst);
            match published {
                Ok(()) => {
                    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
                    remove_file_if_present(&src)?;
                }
                Err(err) if err.kind() == io::ErrorKind::AlreadyExists => {
                    let staged = fs::metadata(&src).map_err(|detail| DriverError::Io {
                        action: "reading staged BLPS segment length",
                        detail,
                    })?;
                    let bytes = read_regular_exact_len(&dst, staged.len()).map_err(|detail| {
                        DriverError::Io {
                            action: "reading occupied BLPS segment",
                            detail,
                        }
                    })?;
                    let existing = check_segment(&bytes).map_err(|why| {
                        DriverError::Core(BootstrapError::Bundle(
                            blaze_remote::store_bundle::StoreBundleError::Segment(why),
                        ))
                    })?;
                    if existing.digest != digest {
                        return Err(DriverError::Core(BootstrapError::DuplicateSegmentId {
                            segment_id: crate::bootstrap_stream::segment_id_of(digest),
                            first: existing.digest,
                            second: digest,
                        }));
                    }
                    remove_file_if_present(&src)?;
                }
                Err(detail) => {
                    return Err(DriverError::Io {
                        action: "publishing verified BLPS segment into store",
                        detail,
                    });
                }
            }
            sync_parent_dir(&dst)?;
        }
        BootstrapEffect::WriteStagedReleaseFile { staged_path, bytes } => {
            let dst = ensure_no_symlink_components(
                home,
                staged_path.as_str(),
                "staging release manifest",
            )?;
            ensure_owned_staging_dir(&dst, owned)?;
            let mut file = OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&dst)
                .map_err(|detail| DriverError::Io {
                    action: "creating exclusive staged release manifest",
                    detail,
                })?;
            file.write_all(bytes.as_slice()).map_err(|detail| DriverError::Io {
                action: "writing staged release manifest",
                detail,
            })?;
            file.sync_all().map_err(|detail| DriverError::Io {
                action: "syncing staged release manifest",
                detail,
            })?;
        }
        BootstrapEffect::PromoteReleaseDir { from_staging_dir, to_release_dir } => {
            let src = ensure_no_symlink_components(
                home,
                from_staging_dir.as_str(),
                "reading staged release directory",
            )?;
            let dst = ensure_no_symlink_components(
                home,
                to_release_dir.as_str(),
                "promoting immutable release directory",
            )?;
            ensure_parent_dir(&dst)?;
            sync_dir(&src, "syncing staged release directory before promotion")?;
            match fs::symlink_metadata(&dst) {
                Ok(_) => {
                    // Content-addressed immutable release already present: verify manifest matches
                    // byte-for-byte before accepting, never overwrite in place or trust blindly.
                    verify_existing_release_matches(&src, &dst)?;
                    remove_dir_if_present(&src)?;
                }
                Err(err) if err.kind() == io::ErrorKind::NotFound => {
                    #[cfg(any(target_os = "linux", target_os = "macos"))]
                    let promoted = rename_exclusive(&src, &dst);
                    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
                    let promoted = fs::rename(&src, &dst);
                    if let Err(rename_err) = promoted {
                        match verify_existing_release_matches(&src, &dst) {
                            Ok(()) => remove_dir_if_present(&src)?,
                            Err(DriverError::Io { detail, .. }) if detail.kind() == io::ErrorKind::NotFound => {
                                return Err(DriverError::Io {
                                    action: "promoting immutable release directory",
                                    detail: rename_err,
                                });
                            }
                            Err(err) => return Err(err),
                        }
                    }
                }
                Err(detail) => {
                    return Err(DriverError::Io {
                        action: "inspecting release destination",
                        detail,
                    });
                }
            }
            owned.staging_dir_created = false;
            sync_parent_dir(&dst)?;
        }
        BootstrapEffect::FlipCurrentPointer {
            temp_pointer_path,
            current_pointer_path,
            target_release_rel,
        } => {
            let tmp = ensure_no_symlink_components(
                home,
                temp_pointer_path.as_str(),
                "staging current-release pointer",
            )?;
            let cur = ensure_no_symlink_components(
                home,
                current_pointer_path.as_str(),
                "flipping current-release pointer",
            )?;
            ensure_parent_dir(&cur)?;
            let mut file = OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&tmp)
                .map_err(|detail| DriverError::Io {
                    action: "creating exclusive temporary current-release pointer",
                    detail,
                })?;
            owned.temp_pointer_created = true;
            file.write_all(target_release_rel.as_str().as_bytes())
                .map_err(|detail| DriverError::Io {
                    action: "writing current-release pointer",
                    detail,
                })?;
            file.write_all(b"\n").map_err(|detail| DriverError::Io {
                action: "writing current-release pointer newline",
                detail,
            })?;
            file.sync_all().map_err(|detail| DriverError::Io {
                action: "syncing current-release pointer",
                detail,
            })?;
            fs::rename(&tmp, &cur).map_err(|detail| DriverError::Io {
                action: "flipping current-release pointer",
                detail,
            })?;
            owned.temp_pointer_created = false;
            sync_parent_dir(&cur)?;
        }
        BootstrapEffect::RemoveStagingDir { staging_dir } => {
            if !owned.staging_dir_created {
                return Ok(());
            }
            let dir = ensure_no_symlink_components(
                home,
                staging_dir.as_str(),
                "cleaning staging directory",
            )?;
            remove_dir_if_present(&dir)?;
            owned.staging_dir_created = false;
        }
        BootstrapEffect::RemoveTempPointer { temp_pointer_path } => {
            if !owned.temp_pointer_created {
                return Ok(());
            }
            let path = ensure_no_symlink_components(
                home,
                temp_pointer_path.as_str(),
                "cleaning temporary pointer file",
            )?;
            remove_file_if_present(&path)?;
            owned.temp_pointer_created = false;
        }
    }
    Ok(())
}

fn remove_file_if_present(path: &Path) -> Result<(), DriverError> {
    match fs::remove_file(path) {
        Ok(()) => Ok(()),
        Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(()),
        Err(detail) => Err(DriverError::Io { action: "removing temporary file", detail }),
    }
}

fn remove_dir_if_present(path: &Path) -> Result<(), DriverError> {
    match fs::remove_dir_all(path) {
        Ok(()) => Ok(()),
        Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(()),
        Err(detail) => Err(DriverError::Io { action: "cleaning staging directory", detail }),
    }
}

fn drain_effects<A: Allocator + Copy>(
    home: &Path,
    unpacker: &mut BootstrapUnpacker<A>,
    owned: &mut OwnedArtifacts,
) -> Result<(), DriverError> {
    while let Some(effect) = unpacker.next_effect() {
        execute_effect(home, effect, owned)?;
    }
    Ok(())
}

fn cleanup_on_error<A: Allocator + Copy>(
    home: &Path,
    unpacker: &mut BootstrapUnpacker<A>,
    owned: &mut OwnedArtifacts,
) {
    if let Err(err) = unpacker.abort_effects() {
        write_stderr_line("blaze-launcher bootstrap cleanup warning: ", &err);
        return;
    }
    while let Some(effect) = unpacker.next_effect() {
        if let Err(err) = execute_effect(home, effect, owned) {
            write_stderr_line("blaze-launcher bootstrap cleanup warning: ", &err);
        }
    }
}

/// Streams a `BZEX01` byte stream from `reader` through [`BootstrapUnpacker`] into `args.home`.
pub(crate) fn run_bootstrap_reader<R: io::Read, A: Allocator + Copy>(
    args: &BootstrapArgs<'_>,
    mut reader: R,
    alloc: A,
) -> Result<BootstrapSummary, DriverError> {
    let home_path = Path::new(args.home.as_str());
    let local_store = OsLocalStoreView { home: home_path };
    let staging_nonce = next_staging_nonce();
    let mut unpacker =
        BootstrapUnpacker::try_new(args.expected_digest, args.limits, staging_nonce, alloc)
            .map_err(DriverError::Core)?;
    let mut owned = OwnedArtifacts::default();
    let mut buf = [0u8; STDIN_CHUNK_BYTES];

    loop {
        match reader.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => {
                let Some(chunk) = buf.get(..n) else {
                    cleanup_on_error(home_path, &mut unpacker, &mut owned);
                    return Err(DriverError::Io {
                        action: "reading BZEX01 stream from stdin",
                        detail: io::Error::new(io::ErrorKind::InvalidData, "read exceeded buffer size"),
                    });
                };
                if let Err(err) = unpacker.feed(chunk, &local_store) {
                    cleanup_on_error(home_path, &mut unpacker, &mut owned);
                    return Err(DriverError::Core(err));
                }
                if let Err(err) = drain_effects(home_path, &mut unpacker, &mut owned) {
                    cleanup_on_error(home_path, &mut unpacker, &mut owned);
                    return Err(err);
                }
            }
            Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
            Err(detail) => {
                cleanup_on_error(home_path, &mut unpacker, &mut owned);
                return Err(DriverError::Io {
                    action: "reading BZEX01 stream from stdin",
                    detail,
                });
            }
        }
    }

    let summary = match unpacker.finish() {
        Ok(summary) => summary,
        Err(err) => {
            cleanup_on_error(home_path, &mut unpacker, &mut owned);
            return Err(DriverError::Core(err));
        }
    };
    if let Err(err) = drain_effects(home_path, &mut unpacker, &mut owned) {
        cleanup_on_error(home_path, &mut unpacker, &mut owned);
        return Err(err);
    }
    Ok(summary)
}

/// Entry point for `blaze-launcher bootstrap ...`. Never returns.
pub(crate) fn run_from_cli(alloc: SharedAlloc<'static>) -> ! {
    std::process::exit(bootstrap_status(alloc));
}

// Return before exiting so every path runs the argument and unpacker destructors.
fn bootstrap_status(alloc: SharedAlloc<'static>) -> i32 {
    let local = alloc.local();
    let mut owned_args = LinearGuard::new(CapVec::new(), |args| args.drop_with(local));
    for raw in std::env::args_os().skip(2) {
        match raw.into_string() {
            Ok(text) => {
                let pushed = with alloc = local { owned_args.try_push(text) };
                if let Err(refused) = pushed {
                    write_stderr_line("blaze-launcher bootstrap argument allocation failed: ", &refused.why);
                    return EXIT_FAILED;
                }
            }
            Err(_) => {
                write_stderr_line(
                    "blaze-launcher bootstrap error: ",
                    &"non-UTF-8 CLI argument is unsupported",
                );
                return EXIT_BAD_ARGS;
            }
        }
    }

    let parsed = parse_bootstrap_args(owned_args.as_slice().iter().map(std::string::String::as_str));
    let parsed = match parsed {
        Ok(BootstrapCliOutcome::Help) => {
            let mut stdout = io::stdout().lock();
            if stdout.write_all(BOOTSTRAP_USAGE.as_bytes()).is_err() {
                return EXIT_FAILED;
            }
            return 0;
        }
        Ok(BootstrapCliOutcome::Run(args)) => args,
        Err(err) => {
            write_stderr_line("blaze-launcher bootstrap error: ", &err);
            return EXIT_BAD_ARGS;
        }
    };

    let stdin = io::stdin();
    match run_bootstrap_reader(&parsed, stdin.lock(), alloc) {
        Ok(summary) => {
            let mut stdout = io::stdout().lock();
            if writeln!(
                stdout,
                "ok digest={} sha256={} segments={} written={} reused={} bytes_written={} release=releases/{}",
                blaze_hex::Hex(&summary.digest.0),
                blaze_hex::Hex(&summary.sha256),
                summary.segment_count,
                summary.segments_written,
                summary.segments_reused,
                summary.bytes_written,
                blaze_hex::Hex(&summary.digest.0),
            )
            .is_err()
            {
                return EXIT_FAILED;
            }
            0
        }
        Err(err) => {
            write_stderr_line("blaze-launcher bootstrap error: ", &err);
            EXIT_FAILED
        }
    }
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use blaze_cas::plain::{Namespace, check_segment, seal_segment};
    use blaze_ids::ContentId;
    use blaze_keyed::exec::RecordRef;
    use blaze_keyed::kind::{Kind as _, SpanTable, Tag};
    use blaze_own::{SharedAlloc, Vec as OwnVec};
    use blaze_remote::store_bundle::{StoreBundleMeta, pack_store_bundle};

    use crate::bootstrap_stream::{
        BootstrapArgs, ExpectedDigest, RELEASE_CURRENT_REL, StoreBundleLimits, ValidatedHome,
        segment_id_of, store_segment_rel_path,
    };

    use super::*;

    struct TempHome(PathBuf);

    impl TempHome {
        fn new(tag: &str) -> Self {
            let mut dir = std::env::temp_dir();
            let pid = std::process::id();
            let mut leaf = std::string::String::from("blaze-launcher-boot-");
            leaf.push_str(tag);
            leaf.push('-');
            let pid_hex = blaze_hex::encode_u64(u64::from(pid));
            leaf.push_str(core::str::from_utf8(&pid_hex).unwrap_or("0"));
            dir.push(leaf);
            if fs::remove_dir_all(&dir).is_err() {
                // Directory did not exist yet.
            }
            fs::create_dir_all(&dir).expect("create temp home");
            Self(dir)
        }
    }

    impl Drop for TempHome {
        fn drop(&mut self) {
            if fs::remove_dir_all(&self.0).is_err() {
                // Best-effort temp cleanup.
            }
        }
    }

    #[test]
    fn e2e_driver_streams_bzex01_to_disk_skips_cached_and_rejects_corrupt() {
        let alloc = SharedAlloc::global();
        let home = TempHome::new("e2e");
        let home_str = home.0.to_str().expect("utf8 temp path");

        let mut spans = OwnVec::with_capacity_in(8192, alloc);
        for i in 0..2048u32 {
            spans.extend_from_slice(&(i.saturating_mul(16)).to_le_bytes());
        }
        let key1 = ContentId::of("driver test key 1", b"k1");
        let key2 = ContentId::of("driver test key 2", b"k2");
        let mut seg1 = std::vec::Vec::new_in(alloc);
        seal_segment(
            Namespace::PUBLIC,
            &[(RecordRef { key: key1, tag: SpanTable::TAG }, spans.as_slice())],
            &mut seg1,
        )
        .expect("seal seg1");
        let mut seg2 = std::vec::Vec::new_in(alloc);
        seal_segment(
            Namespace::PUBLIC,
            &[(RecordRef { key: key2, tag: Tag(5) }, b"driver e2e segment two")],
            &mut seg2,
        )
        .expect("seal seg2");

        let meta = StoreBundleMeta {
            namespace: Namespace::PUBLIC,
            toolchain: "nightly-2026-12-11",
            target: "aarch64-apple-darwin",
            cfg: "release",
        };
        let mut bundle = OwnVec::new_in(alloc);
        let summary = pack_store_bundle(meta, &[&seg1, &seg2], &mut bundle, alloc).expect("pack");
        let sha256 = blaze_sha256::digest(bundle.as_slice());

        let args = BootstrapArgs {
            expected_digest: ExpectedDigest::Both { blake3: summary.digest, sha256 },
            home: ValidatedHome::try_new(home_str).expect("home"),
            limits: StoreBundleLimits::DEFAULT,
        };

        // 1. Fresh install writes both verified BLPS segments + immutable release + current pointer.
        let r1 = run_bootstrap_reader(&args, bundle.as_slice(), alloc).expect("fresh bootstrap");
        assert_eq!(r1.segments_written, 2);
        assert_eq!(r1.segments_reused, 0);
        assert_eq!(r1.bytes_written, summary.total_raw_bytes);

        let d1 = check_segment(&seg1).expect("d1").digest;
        let p1 = store_segment_rel_path(segment_id_of(d1), alloc).expect("p1");
        let disk_seg1 = fs::read(home.0.join(p1.as_str())).expect("read seg1 from disk");
        assert_eq!(disk_seg1.as_slice(), seg1.as_slice());

        let cur = fs::read_to_string(home.0.join(RELEASE_CURRENT_REL)).expect("read current");
        let dig_hex = blaze_hex::encode_array::<32, 64>(&summary.digest.0);
        let mut expected_rel = std::string::String::from("releases/");
        expected_rel.push_str(core::str::from_utf8(&dig_hex).unwrap_or(""));
        assert_eq!(cur.trim(), expected_rel.as_str());
        assert!(home.0.join(&expected_rel).join("manifest.txt").is_file());

        // 2. Second run against warm store writes 0 segment bytes and verifies existing immutable release!
        let r2 = run_bootstrap_reader(&args, bundle.as_slice(), alloc).expect("warm bootstrap");
        assert_eq!(r2.segments_written, 0);
        assert_eq!(r2.segments_reused, 2);
        assert_eq!(r2.bytes_written, 0);

        // An occupied store name must never be overwritten during publication.
        let occupied = TempHome::new("occupied");
        let path = occupied.0.join(p1.as_str());
        fs::create_dir_all(path.parent().expect("store directory")).expect("create store");
        fs::write(&path, seg2.as_slice()).expect("occupy segment path");
        let occupied_args = BootstrapArgs {
            expected_digest: ExpectedDigest::Both { blake3: summary.digest, sha256 },
            home: ValidatedHome::try_new(occupied.0.to_str().expect("utf8")).expect("home"),
            limits: StoreBundleLimits::DEFAULT,
        };
        assert!(run_bootstrap_reader(&occupied_args, bundle.as_slice(), alloc).is_err());
        assert_eq!(fs::read(&path).expect("original segment").as_slice(), seg2.as_slice());
        assert!(!occupied.0.join(RELEASE_CURRENT_REL).exists());

        // 3. Corrupted stream into a second fresh home fails loudly, leaves no current pointer,
        // and cleans up all private staging dirs!
        let bad_home = TempHome::new("corrupt");
        let bad_args = BootstrapArgs {
            expected_digest: ExpectedDigest::Both { blake3: summary.digest, sha256 },
            home: ValidatedHome::try_new(bad_home.0.to_str().expect("utf8")).expect("home"),
            limits: StoreBundleLimits::DEFAULT,
        };
        let mut corrupt = bundle.as_slice().to_vec();
        let last = corrupt.len() - 1;
        corrupt[last] ^= 0x01;
        assert!(run_bootstrap_reader(&bad_args, corrupt.as_slice(), alloc).is_err());
        assert!(!bad_home.0.join(RELEASE_CURRENT_REL).exists());
        if let Ok(entries) = fs::read_dir(bad_home.0.join("releases")) {
            assert_eq!(entries.count(), 0, "failed bootstrap must leave zero staging dirs behind");
        }

        // 4. Tampered existing immutable release directory MUST be refused loudly!
        let tampered_home = TempHome::new("tampered-rel");
        let rel_dir = tampered_home.0.join(&expected_rel);
        fs::create_dir_all(&rel_dir).expect("tampered rel dir");
        fs::write(rel_dir.join("manifest.txt"), b"forged-manifest\n").expect("forged manifest");
        let tampered_args = BootstrapArgs {
            expected_digest: ExpectedDigest::Both { blake3: summary.digest, sha256 },
            home: ValidatedHome::try_new(tampered_home.0.to_str().expect("utf8"))
                .expect("home"),
            limits: StoreBundleLimits::DEFAULT,
        };
        assert!(
            matches!(
                run_bootstrap_reader(&tampered_args, bundle.as_slice(), alloc),
                Err(DriverError::ExistingReleaseMismatch { .. })
            ),
            "tampered existing release directory MUST be refused loudly"
        );
        assert!(!tampered_home.0.join(RELEASE_CURRENT_REL).exists());

        // 5. Symlinked `releases` ancestor MUST be refused loudly on Unix!
        #[cfg(unix)]
        {
            let sym_home = TempHome::new("symlink");
            let outside = TempHome::new("outside");
            std::os::unix::fs::symlink(&outside.0, sym_home.0.join("releases"))
                .expect("plant symlink");
            let sym_args = BootstrapArgs {
                expected_digest: ExpectedDigest::Both { blake3: summary.digest, sha256 },
                home: ValidatedHome::try_new(sym_home.0.to_str().expect("utf8"))
                    .expect("home"),
                limits: StoreBundleLimits::DEFAULT,
            };
            assert!(
                matches!(
                    run_bootstrap_reader(&sym_args, bundle.as_slice(), alloc),
                    Err(DriverError::SymlinkRefused { .. })
                ),
                "symlinked ancestor MUST be refused loudly"
            );
        }
    }

    #[cfg(unix)]
    #[test]
    fn trailing_slash_symlink_home_and_leaf_symlink_reads_are_refused() {
        let root = TempHome::new("trailing-symlink");
        let real_home = root.0.join("real");
        let link_home = root.0.join("link");
        fs::create_dir_all(&real_home).expect("create real home");
        std::os::unix::fs::symlink(&real_home, &link_home).expect("create symlink home");

        let mut with_slash = std::string::String::from(link_home.to_str().expect("utf8"));
        with_slash.push('/');
        assert!(matches!(
            ensure_no_symlink_components(Path::new(&with_slash), "releases/current", "test"),
            Err(DriverError::SymlinkRefused { .. })
        ));
        let mut with_dot = with_slash;
        with_dot.push('.');
        assert!(matches!(
            ensure_no_symlink_components(Path::new(&with_dot), "releases/current", "test"),
            Err(DriverError::SymlinkRefused { .. })
        ));

        let real_file = real_home.join("seg");
        let link_file = real_home.join("seg-link");
        fs::write(&real_file, b"abcd").expect("write regular file");
        std::os::unix::fs::symlink(&real_file, &link_file).expect("symlink regular file");
        assert_eq!(read_regular_exact_len(&real_file, 4).expect("exact read"), b"abcd");
        assert!(read_regular_exact_len(&real_file, 3).is_err());
        assert!(read_regular_exact_len(&link_file, 4).is_err());
    }
}
