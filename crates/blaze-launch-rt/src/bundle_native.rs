//! Runtime extraction, BLAKE3 integrity verification, and `dlopen` loading for native libraries
//! embedded inside a `BZBA01` self-contained JIT bundle archive (`blaze build --bundle`).
//!
//! Works on a completely fresh machine with no `~/.blaze/store`:
//! - On Linux, prefers zero-disk in-memory loading via `memfd_create` (`MFD_CLOEXEC |
//!   MFD_ALLOW_SEALING | MFD_EXEC`) sealed immutable with `F_SEAL_SHRINK | F_SEAL_GROW |
//!   F_SEAL_WRITE | F_SEAL_SEAL` and opened via `/proc/self/fd/<fd>`, falling back to the
//!   content-addressed cache slot when kernel policy denies executable/sealed memfds or `/proc`
//!   is unavailable.
//! - On macOS (and Linux cache path), atomically materializes each embedded native library into a
//!   user-private (`0700`) content-addressed cache slot under
//!   `~/.blaze/cache/bundle-native/<digest>/<name>` (or `$BLAZE_HOME/cache/bundle-native/<digest>/<name>`),
//!   verifying the full 32-byte BLAKE3 content digest once on decode/unpack, writing to a unique
//!   temp file, tightening permissions to `0500` (owner read+exec only), and publishing atomically
//!   with exclusive rename (`RENAME_EXCL` / `RENAME_NOREPLACE`) so an already-`dlopen`'d vnode is
//!   never replaced in place. Cache hits verify ownership, regular-file kind, exact `0500` mode,
//!   exact length, and full BLAKE3 digest of the opened descriptor before `dlopen`.

use core::fmt;
use std::io::Write as _;
use core::sync::atomic::{AtomicU64, Ordering};

use blaze_launch::bundle_archive::{
    BundleArchiveView, MOST_EMBEDDED_NATIVE_BYTES, NativeArtifactKind, NativeArtifactView,
};
use blaze_launch::wire::RecordId;
use blaze_sys::posix::io::{CWD, OpenFlags, OwnedFd, mkdirat, openat, read, write};
use blaze_sys::posix::proc::{
    RenameFlags, S_IFDIR, S_IFMT, S_IFREG, Unlink, change_mode, make_dir_mode, rename_at_ex,
    stat_fd, unlink_at,
};
use blaze_sys::posix::thread::{geteuid, getpid};
use blaze_sys::posix::types::mode_t;
use blaze_sys::{Errno, Fd, Path};

use crate::native_lib::{DlNatives, PATH_MOST};
use crate::run_mode::RunModeError;

const MODE_PERM_MASK: mode_t = 0o777;
const MODE_PRIVATE_DIR: mode_t = 0o700;
const MODE_READ_EXEC_FILE: mode_t = 0o500;
/// Space reserved after the cache root for `/<64hex>/<128name>\0` (1 + 64 + 1 + 128 + 1 = 195).
const CACHE_TAIL_RESERVE: usize = 200;

static TMP_NONCE: AtomicU64 = AtomicU64::new(0);

/// Planted-bug control for deterministic verification tests (Rule 23 / Rule 43).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DigestCheck {
    /// Verify the full 32-byte BLAKE3 digest of every embedded native payload (production path).
    Verify,
    /// Planted bug: skip the BLAKE3 digest check to prove tamper tests fail without it.
    #[cfg(test)]
    PlantedSkip,
}

/// Outcome of materializing one embedded native library into its content-addressed cache slot.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MaterializeOutcome {
    /// First unpack: BLAKE3 verified, written to temp file, `fchmod(0o500)`, published atomically.
    Extracted,
    /// Already present with verified ownership, regular-file kind, `0500` mode, size, and BLAKE3.
    CacheHit,
}

/// Proof token (Rule 22) certifying that `entry` has already passed target-triple, bounds, kind,
/// and full 32-byte BLAKE3 integrity verification exactly once.
#[derive(Clone, Copy)]
pub struct VerifiedNative<'a> {
    entry: NativeArtifactView<'a>,
    check: DigestCheck,
}

impl<'a> VerifiedNative<'a> {
    /// Underlying validated archive entry view.
    pub const fn entry(&self) -> NativeArtifactView<'a> {
        self.entry
    }
}

/// Why an embedded bundle native library could not be verified, materialized, or opened.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BundleNativeError {
    /// Embedded native library target triple disagrees with this host.
    TargetMismatch { index: usize },
    /// Embedded native library payload bytes failed full 32-byte BLAKE3 integrity check.
    DigestMismatch { index: usize },
    /// Embedded native library payload is empty or exceeds the hard size cap.
    PayloadBounds { index: usize },
    /// Unlinked static archive (`.a`) cannot be `dlopen`'d directly at launch.
    UnlinkedStaticArchive { index: usize },
    /// Cache path exceeded [`PATH_MOST`], contained `..`, or contained an interior NUL byte.
    PathTooLong,
    /// Cache directory is not a regular user-owned `0700` directory (e.g. symlink or foreign uid).
    InsecureCacheDir,
    /// Existing cached file failed ownership, type, `0500` mode, size, or BLAKE3 validation.
    CacheCorrupt { index: usize },
    /// Underlying POSIX/Linux filesystem or memfd syscall failed.
    Io { op: &'static str, errno: i32 },
}

impl fmt::Display for BundleNativeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::TargetMismatch { index } => {
                write!(f, "embedded native library #{index} was built for a different target triple than this host")
            }
            Self::DigestMismatch { index } => {
                write!(f, "embedded native library #{index} failed BLAKE3 integrity verification (corrupted or tampered bundle)")
            }
            Self::PayloadBounds { index } => {
                write!(f, "embedded native library #{index} payload length is invalid or exceeds limit")
            }
            Self::UnlinkedStaticArchive { index } => {
                write!(f, "embedded native library #{index} is an unlinked static `.a` archive (must be linked into the BNL2 library)")
            }
            Self::PathTooLong => f.write_str("bundle native cache path exceeds PATH_MOST, contains `..`, or contains NUL"),
            Self::InsecureCacheDir => {
                f.write_str("bundle native cache directory is not a user-owned 0700 directory (refusing symlink or foreign ownership)")
            }
            Self::CacheCorrupt { index } => {
                write!(f, "cached file for embedded native library #{index} failed ownership, mode, size, or BLAKE3 check")
            }
            Self::Io { op, errno } => write!(f, "bundle native loader failed during {op} (errno {errno})"),
        }
    }
}

impl core::error::Error for BundleNativeError {}

/// Verified, opened native libraries ready for `BZEX01` symbol binding and `NativeLoad::start`.
pub struct OpenedBundleNatives {
    /// Opened `DlNatives` holding the primary `BNL2` handle (if any) and auxiliary `DynamicLib`
    /// handles in declared bundle order.
    pub natives: DlNatives,
    /// Archive entry index of the primary `Bnl2Dylib`, if present.
    pub primary_index: Option<usize>,
    /// `RecordId` of the primary `Bnl2Dylib`, if present.
    pub primary_record: Option<RecordId>,
}

/// Verifies target triple, payload bounds, kind, and full 32-byte BLAKE3 content digest of one
/// embedded native artifact once, returning a [`VerifiedNative`] proof token.
pub fn verify_native_entry<'a>(
    entry: NativeArtifactView<'a>,
    expected_target: &str,
    check: DigestCheck,
) -> Result<VerifiedNative<'a>, BundleNativeError> {
    let index = entry.index();
    if entry.target() != expected_target {
        return Err(BundleNativeError::TargetMismatch { index });
    }
    let payload = entry.payload();
    if payload.is_empty() || payload.len() > MOST_EMBEDDED_NATIVE_BYTES {
        return Err(BundleNativeError::PayloadBounds { index });
    }
    match entry.kind() {
        NativeArtifactKind::Bnl2Dylib | NativeArtifactKind::DynamicLib => {}
        NativeArtifactKind::StaticArchive => {
            return Err(BundleNativeError::UnlinkedStaticArchive { index });
        }
    }
    match check {
        DigestCheck::Verify => {
            if blaze_blake3::hash(payload) != entry.content_digest() {
                return Err(BundleNativeError::DigestMismatch { index });
            }
        }
        #[cfg(test)]
        DigestCheck::PlantedSkip => {}
    }
    Ok(VerifiedNative { entry, check })
}

fn trim_slashes(mut raw: &[u8]) -> &[u8] {
    while let Some(rest) = raw.strip_suffix(b"/") {
        if rest.is_empty() {
            break;
        }
        raw = rest;
    }
    raw
}

fn has_dotdot_segment(path: &[u8]) -> bool {
    path.split(|&b| b == b'/').any(|seg| seg == b"..")
}

/// Pure sans-IO cache root path resolution:
/// 1. `<BLAZE_HOME>/cache/bundle-native` when `BLAZE_HOME` is set and non-empty
/// 2. `<HOME>/.blaze/cache/bundle-native` when `HOME` is set and non-empty
/// 3. `<TMPDIR or /tmp>/blaze-bundle-native-<uid>` when neither home env var is present
pub fn resolve_cache_root(
    blaze_home: Option<&[u8]>,
    home: Option<&[u8]>,
    tmpdir: Option<&[u8]>,
    uid: u32,
    out: &mut [u8; PATH_MOST],
) -> Result<usize, BundleNativeError> {
    let mut len = 0usize;
    let max_root_len = PATH_MOST - CACHE_TAIL_RESERVE;
    let push = |out: &mut [u8; PATH_MOST], len: &mut usize, part: &[u8]| -> Result<(), BundleNativeError> {
        if part.contains(&0) {
            return Err(BundleNativeError::PathTooLong);
        }
        let end = len.checked_add(part.len()).ok_or(BundleNativeError::PathTooLong)?;
        if end > max_root_len {
            return Err(BundleNativeError::PathTooLong);
        }
        out.get_mut(*len..end).ok_or(BundleNativeError::PathTooLong)?.copy_from_slice(part);
        *len = end;
        Ok(())
    };

    if let Some(bh) = blaze_home.filter(|b| !b.is_empty()) {
        let base = trim_slashes(bh);
        if has_dotdot_segment(base) {
            return Err(BundleNativeError::PathTooLong);
        }
        push(out, &mut len, base)?;
        if base != b"/" {
            push(out, &mut len, b"/")?;
        }
        push(out, &mut len, blaze_paths::home::names::CACHE.as_bytes())?;
        push(out, &mut len, b"/")?;
        push(out, &mut len, blaze_paths::home::names::BUNDLE_NATIVE.as_bytes())?;
    } else if let Some(h) = home.filter(|b| !b.is_empty()) {
        let base = trim_slashes(h);
        if has_dotdot_segment(base) {
            return Err(BundleNativeError::PathTooLong);
        }
        push(out, &mut len, base)?;
        if base != b"/" {
            push(out, &mut len, b"/")?;
        }
        push(out, &mut len, blaze_paths::home::CACHE_BUNDLE_NATIVE.as_bytes())?;
    } else {
        let base = tmpdir.filter(|b| !b.is_empty()).map_or(b"/tmp".as_slice(), trim_slashes);
        if has_dotdot_segment(base) {
            return Err(BundleNativeError::PathTooLong);
        }
        push(out, &mut len, base)?;
        if base != b"/" {
            push(out, &mut len, b"/")?;
        }
        push(out, &mut len, b"blaze-bundle-native-")?;
        let mut digits = [0u8; 20];
        let mut dst = digits.as_mut_slice();
        write!(dst, "{uid}").map_err(|_| BundleNativeError::PathTooLong)?;
        let n = 20 - dst.len();
        push(out, &mut len, digits.get(..n).ok_or(BundleNativeError::PathTooLong)?)?;
    }
    Ok(len)
}

fn write_all(fd: Fd, mut bytes: &[u8]) -> Result<(), BundleNativeError> {
    while !bytes.is_empty() {
        match write(fd, bytes) {
            Ok(0) => {
                return Err(BundleNativeError::Io {
                    op: "write native library bytes",
                    errno: i32::from(Errno::Inval.raw()),
                });
            }
            Ok(n) => bytes = bytes.get(n..).ok_or(BundleNativeError::Io {
                op: "write native library byte count",
                errno: i32::from(Errno::Io.raw()),
            })?,
            Err(Errno::Intr) => continue,
            Err(err) => {
                return Err(BundleNativeError::Io {
                    op: "write native library bytes",
                    errno: i32::from(err.raw()),
                });
            }
        }
    }
    Ok(())
}

fn open_verified_private_dir(parent: Fd, rel: &[u8]) -> Result<OwnedFd, BundleNativeError> {
    let mut buf = [0u8; PATH_MOST];
    let path = Path::in_buffer(rel, &mut buf).map_err(|_| BundleNativeError::PathTooLong)?;
    match mkdirat(parent, path, u32::from(MODE_PRIVATE_DIR)) {
        Ok(()) | Err(Errno::Exist) => {}
        Err(err) => {
            return Err(BundleNativeError::Io {
                op: "mkdir bundle native cache dir",
                errno: i32::from(err.raw()),
            });
        }
    }
    let flags = OpenFlags::READ
        .with(OpenFlags::DIRECTORY)
        .with(OpenFlags::NO_FOLLOW)
        .with(OpenFlags::CLOSE_ON_EXEC);
    let dir = openat(parent, path, flags, 0).map_err(|err| {
        if err == Errno::NotDir || err == Errno::Loop {
            BundleNativeError::InsecureCacheDir
        } else {
            BundleNativeError::Io {
                op: "open bundle native cache dir",
                errno: i32::from(err.raw()),
            }
        }
    })?;
    let st = stat_fd(dir.fd()).map_err(|err| BundleNativeError::Io {
        op: "stat bundle native cache dir",
        errno: i32::from(err.raw()),
    })?;
    if (st.st_mode & S_IFMT) != S_IFDIR || st.st_uid != geteuid() {
        return Err(BundleNativeError::InsecureCacheDir);
    }
    if (st.st_mode & MODE_PERM_MASK) != MODE_PRIVATE_DIR {
        change_mode(dir.fd(), MODE_PRIVATE_DIR).map_err(|err| BundleNativeError::Io {
            op: "chmod bundle native cache dir",
            errno: i32::from(err.raw()),
        })?;
        let re = stat_fd(dir.fd()).map_err(|err| BundleNativeError::Io {
            op: "restat bundle native cache dir",
            errno: i32::from(err.raw()),
        })?;
        if (re.st_mode & MODE_PERM_MASK) != MODE_PRIVATE_DIR {
            return Err(BundleNativeError::InsecureCacheDir);
        }
    }
    Ok(dir)
}

fn ensure_cache_root_dir(cache_root: &[u8]) -> Result<OwnedFd, BundleNativeError> {
    if cache_root.is_empty() || has_dotdot_segment(cache_root) {
        return Err(BundleNativeError::PathTooLong);
    }
    let mut prefix = [0u8; PATH_MOST];
    // Create ancestor directories up to (and including) `cache_root`.
    for (i, &byte) in cache_root.iter().enumerate().skip(1) {
        if byte == b'/' {
            let ancestor = cache_root.get(..i).ok_or(BundleNativeError::PathTooLong)?;
            let p = Path::in_buffer(ancestor, &mut prefix)
                .map_err(|_| BundleNativeError::PathTooLong)?;
            match make_dir_mode(p, MODE_PRIVATE_DIR) {
                Ok(()) | Err(Errno::Exist | Errno::IsDir | Errno::Acces | Errno::Perm) => {}
                Err(err) => {
                    return Err(BundleNativeError::Io {
                        op: "mkdir ancestor dir",
                        errno: i32::from(err.raw()),
                    });
                }
            }
        }
    }
    open_verified_private_dir(CWD, cache_root)
}

fn verify_existing_cached_file(
    fd: Fd,
    expected_len: usize,
    expected_digest: [u8; 32],
    check: DigestCheck,
    index: usize,
) -> Result<(), BundleNativeError> {
    let st = stat_fd(fd).map_err(|err| BundleNativeError::Io {
        op: "stat cached native library",
        errno: i32::from(err.raw()),
    })?;
    let expected_size = crate::wide(expected_len);
    let actual_size = u64::try_from(st.st_size).map_err(|_| BundleNativeError::CacheCorrupt { index })?;
    if (st.st_mode & S_IFMT) != S_IFREG
        || st.st_uid != geteuid()
        || (st.st_mode & MODE_PERM_MASK) != MODE_READ_EXEC_FILE
        || actual_size != expected_size
    {
        return Err(BundleNativeError::CacheCorrupt { index });
    }
    match check {
        DigestCheck::Verify => {
            let mut hasher = blaze_blake3::Hasher::new();
            let mut buf = [0u8; 16 * 1024];
            let mut total: u64 = 0;
            loop {
                match read(fd, &mut buf) {
                    Ok(0) => break,
                    Ok(n) => {
                        let chunk = buf.get(..n).ok_or(BundleNativeError::CacheCorrupt { index })?;
                        total += crate::wide(n);
                        if total > expected_size {
                            return Err(BundleNativeError::CacheCorrupt { index });
                        }
                        hasher.update(chunk);
                    }
                    Err(Errno::Intr) => continue,
                    Err(err) => {
                        return Err(BundleNativeError::Io {
                            op: "read cached native library",
                            errno: i32::from(err.raw()),
                        });
                    }
                }
            }
            if total != expected_size || hasher.finalize() != expected_digest {
                return Err(BundleNativeError::CacheCorrupt { index });
            }
        }
        #[cfg(test)]
        DigestCheck::PlantedSkip => {}
    }
    Ok(())
}

/// Atomically extracts/materializes a pre-verified native entry into
/// `<cache_root>/<digest_hex>/<name>` with user-private (`0700`) directories and read+exec
/// (`0500`) file permissions, writing the full path (without NUL) into `out_path`.
pub fn materialize_verified_to_cache(
    cache_root: &[u8],
    verified: VerifiedNative<'_>,
    out_path: &mut [u8; PATH_MOST],
) -> Result<(usize, MaterializeOutcome), BundleNativeError> {
    let entry = verified.entry;
    let check = verified.check;

    let digest_hex: [u8; 64] = blaze_hex::encode_array(&entry.content_digest());
    let name_bytes = entry.name().as_bytes();
    let final_len = cache_root
        .len()
        .checked_add(1 + 64 + 1)
        .and_then(|n| n.checked_add(name_bytes.len()))
        .ok_or(BundleNativeError::PathTooLong)?;
    if final_len >= PATH_MOST {
        return Err(BundleNativeError::PathTooLong);
    }
    let mut dst = out_path.as_mut_slice();
    for part in [cache_root, b"/", &digest_hex, b"/", name_bytes, b"\0"] {
        dst.write_all(part).map_err(|_| BundleNativeError::PathTooLong)?;
    }

    let root_dir = ensure_cache_root_dir(cache_root)?;
    let slot_dir = open_verified_private_dir(root_dir.fd(), &digest_hex)?;

    let mut name_buf = [0u8; 256];
    let name_path = Path::in_buffer(name_bytes, &mut name_buf)
        .map_err(|_| BundleNativeError::PathTooLong)?;

    // Fast path: already materialized in the content-addressed cache slot.
    // Open with `O_NONBLOCK | O_NOFOLLOW` so a rogue FIFO or symlink cannot block or redirect.
    let read_flags = OpenFlags::READ
        .with(OpenFlags::NONBLOCK)
        .with(OpenFlags::NO_FOLLOW)
        .with(OpenFlags::CLOSE_ON_EXEC);
    match openat(slot_dir.fd(), name_path, read_flags, 0) {
        Ok(existing) => {
            verify_existing_cached_file(
                existing.fd(),
                entry.payload().len(),
                entry.content_digest(),
                check,
                entry.index(),
            )?;
            return Ok((final_len, MaterializeOutcome::CacheHit));
        }
        Err(Errno::NoEnt) => {}
        Err(Errno::Loop) => return Err(BundleNativeError::CacheCorrupt { index: entry.index() }),
        Err(err) => {
            return Err(BundleNativeError::Io {
                op: "probe cached native library",
                errno: i32::from(err.raw()),
            });
        }
    }

    // First unpack: write to a unique temp file in `slot_dir`, tighten mode to `0500`, and
    // publish atomically via exclusive rename so an already-dlopen'd vnode is never replaced.
    let pid = getpid();
    let seq = TMP_NONCE.fetch_add(1, Ordering::Relaxed);
    let mut tmp_name = [0u8; 64];
    let mut dst = tmp_name.as_mut_slice();
    write!(dst, ".tmp.{pid}.{seq}").map_err(|_| BundleNativeError::PathTooLong)?;
    let tmp_len = 64 - dst.len();
    let mut tmp_buf = [0u8; 128];
    let tmp_path = Path::in_buffer(tmp_name.get(..tmp_len).ok_or(BundleNativeError::PathTooLong)?, &mut tmp_buf)
        .map_err(|_| BundleNativeError::PathTooLong)?;

    let create_flags = OpenFlags::WRITE
        .with(OpenFlags::CREATE)
        .with(OpenFlags::EXCLUSIVE)
        .with(OpenFlags::NO_FOLLOW)
        .with(OpenFlags::CLOSE_ON_EXEC);
    let tmp_fd = openat(slot_dir.fd(), tmp_path, create_flags, u32::from(MODE_PRIVATE_DIR)).map_err(|err| {
        BundleNativeError::Io {
            op: "create temp native library file",
            errno: i32::from(err.raw()),
        }
    })?;

    // On failure, preserve the primary write, chmod or rename error even if
    // best-effort removal of the unpublished temporary file also fails.
    if let Err(err) = write_all(tmp_fd.fd(), entry.payload()) {
        drop(tmp_fd);
        let _ = unlink_at(slot_dir.fd(), tmp_path, Unlink::File);
        return Err(err);
    }
    if let Err(err) = change_mode(tmp_fd.fd(), MODE_READ_EXEC_FILE) {
        drop(tmp_fd);
        let _ = unlink_at(slot_dir.fd(), tmp_path, Unlink::File);
        return Err(BundleNativeError::Io {
            op: "fchmod temp native library file",
            errno: i32::from(err.raw()),
        });
    }
    drop(tmp_fd);

    match rename_at_ex(slot_dir.fd(), tmp_path, slot_dir.fd(), name_path, RenameFlags::EXCL) {
        Ok(()) => Ok((final_len, MaterializeOutcome::Extracted)),
        Err(Errno::Exist) => {
            // Another process won the race for this exact content-addressed `<digest>/<name>`.
            // Clean up immediately, but give errors opening or verifying the winner priority.
            let cleanup = unlink_at(slot_dir.fd(), tmp_path, Unlink::File);
            let existing = openat(slot_dir.fd(), name_path, read_flags, 0).map_err(|err| {
                BundleNativeError::Io {
                    op: "open concurrently published native library",
                    errno: i32::from(err.raw()),
                }
            })?;
            verify_existing_cached_file(
                existing.fd(),
                entry.payload().len(),
                entry.content_digest(),
                check,
                entry.index(),
            )?;
            match cleanup {
                Ok(()) | Err(Errno::NoEnt) => Ok((final_len, MaterializeOutcome::CacheHit)),
                Err(err) => Err(BundleNativeError::Io {
                    op: "remove redundant temp native library file",
                    errno: i32::from(err.raw()),
                }),
            }
        }
        Err(err) => {
            let _ = unlink_at(slot_dir.fd(), tmp_path, Unlink::File);
            Err(BundleNativeError::Io {
                op: "exclusive rename temp native library file",
                errno: i32::from(err.raw()),
            })
        }
    }
}

/// Convenience helper combining [`verify_native_entry`] and [`materialize_verified_to_cache`].
pub fn materialize_native_to_cache(
    cache_root: &[u8],
    entry: NativeArtifactView<'_>,
    expected_target: &str,
    check: DigestCheck,
    out_path: &mut [u8; PATH_MOST],
) -> Result<(usize, MaterializeOutcome), BundleNativeError> {
    let verified = verify_native_entry(entry, expected_target, check)?;
    materialize_verified_to_cache(cache_root, verified, out_path)
}

/// On Linux, attempts zero-disk in-memory loading via a sealed executable `memfd_create`.
/// Returns `Ok(None)` when kernel policy denies executable or sealed memfds, or `/proc/self/fd`
/// is unavailable, allowing the caller to use the user-private `0700` cache slot.
#[cfg(target_os = "linux")]
fn try_materialize_memfd(
    verified: VerifiedNative<'_>,
) -> Result<Option<OwnedFd>, BundleNativeError> {
    use blaze_sys::posix::io::{MemfdFlags, Seals, add_seals, memfd_create};
    use blaze_sys::posix::proc::stat_at;

    let entry = verified.entry;
    let mut name_buf = [0u8; 256];
    let name_path = Path::in_buffer(entry.name().as_bytes(), &mut name_buf)
        .map_err(|_| BundleNativeError::PathTooLong)?;

    let exec_flags = MemfdFlags::CLOSE_ON_EXEC
        .with(MemfdFlags::ALLOW_SEALING)
        .with(MemfdFlags::EXEC);
    let fd = match memfd_create(name_path, exec_flags) {
        Ok(fd) => fd,
        Err(Errno::Inval) => {
            // Pre-Linux-6.3 kernels do not recognize `MFD_EXEC`; retry without it.
            let legacy_flags = MemfdFlags::CLOSE_ON_EXEC.with(MemfdFlags::ALLOW_SEALING);
            match memfd_create(name_path, legacy_flags) {
                Ok(fd) => fd,
                Err(Errno::Perm | Errno::Acces | Errno::NoSys | Errno::Inval) => return Ok(None),
                Err(err) => {
                    return Err(BundleNativeError::Io {
                        op: "memfd_create",
                        errno: i32::from(err.raw()),
                    });
                }
            }
        }
        Err(Errno::Perm | Errno::Acces | Errno::NoSys) => return Ok(None),
        Err(err) => {
            return Err(BundleNativeError::Io {
                op: "memfd_create",
                errno: i32::from(err.raw()),
            });
        }
    };

    write_all(fd.fd(), entry.payload())?;
    let seals = Seals::SHRINK
        .with(Seals::GROW)
        .with(Seals::WRITE)
        .with(Seals::SEAL);
    if add_seals(fd.fd(), seals).is_err() {
        // Never pass an unsealed memfd to `dlopen`; fall back to the verified disk cache.
        return Ok(None);
    }
    // Verify `/proc/self/fd/<fd>` is mounted and visible before handing off to `dlopen`.
    let mut proc_buf = [0u8; 48];
    let path = crate::native_lib::format_proc_fd_path(fd.fd().raw(), &mut proc_buf)
        .ok_or(BundleNativeError::PathTooLong)?;
    let mut cbuf = [0u8; 64];
    let proc_path = Path::in_buffer(path, &mut cbuf)
        .map_err(|_| BundleNativeError::PathTooLong)?;
    if stat_at(CWD, proc_path, 0).is_err() {
        return Ok(None);
    }
    Ok(Some(fd))
}

fn cache_root_from_env(out: &mut [u8; PATH_MOST]) -> Result<usize, BundleNativeError> {
    use std::os::unix::ffi::OsStrExt as _;
    let blaze_home = std::env::var_os(blaze_paths::env_vars::BLAZE_HOME);
    let home = std::env::var_os(blaze_paths::env_vars::HOME);
    let tmpdir = std::env::var_os("TMPDIR");
    resolve_cache_root(
        blaze_home.as_ref().map(|v| v.as_os_str().as_bytes()),
        home.as_ref().map(|v| v.as_os_str().as_bytes()),
        tmpdir.as_ref().map(|v| v.as_os_str().as_bytes()),
        geteuid(),
        out,
    )
}

/// Verifies, materializes (or loads into a sealed Linux memfd), and `dlopen`s all native libraries
/// embedded in `archive` on the calling thread in exact declared order.
///
/// Every embedded native library's BLAKE3 digest is verified **once** upfront before any file is
/// written or opened, producing [`VerifiedNative`] proof tokens passed into extraction/loading.
pub fn load_bundle_natives(
    archive: &BundleArchiveView<'_>,
    expected_target: &str,
    check: DigestCheck,
) -> Result<Option<OpenedBundleNatives>, RunModeError> {
    let count = archive.native_count();
    if count == 0 {
        return Ok(None);
    }

    // Verify ALL embedded native entries upfront once (Rule 22: proof tokens).
    let mut verified_buf: [Option<VerifiedNative<'_>>; blaze_launch::bundle_archive::MOST_EMBEDDED_NATIVES] =
        [None; blaze_launch::bundle_archive::MOST_EMBEDDED_NATIVES];
    let verified_entries = verified_buf.get_mut(..count)
        .ok_or(RunModeError::BootImage { why: "BZBA01 native count exceeds capacity" })?;
    for (index, slot) in verified_entries.iter_mut().enumerate() {
        let entry = archive
            .native(index)
            .ok_or(RunModeError::BootImage { why: "BZBA01 native entry out of range" })?;
        *slot = Some(verify_native_entry(entry, expected_target, check).map_err(RunModeError::BundleNative)?);
    }

    let mut cache_root_buf = [0u8; PATH_MOST];
    let mut cache_root_len: Option<usize> = None;
    let mut natives = DlNatives::empty_for_bundle();
    let mut primary_index: Option<usize> = None;
    let mut primary_record: Option<RecordId> = None;

    for (index, &item) in verified_entries.iter().enumerate() {
        let Some(verified) = item else {
            return Err(RunModeError::BootImage { why: "BZBA01 verified native entry missing" });
        };
        let entry = verified.entry();
        let record = RecordId(entry.record_id());

        #[cfg(target_os = "linux")]
        if let Some(memfd) = try_materialize_memfd(verified).map_err(RunModeError::BundleNative)? {
            match entry.kind() {
                NativeArtifactKind::Bnl2Dylib => {
                    natives.open_memfd(memfd, record)?;
                    primary_index = Some(index);
                    primary_record = Some(record);
                }
                NativeArtifactKind::DynamicLib => {
                    natives.open_auxiliary_memfd(memfd, record)?;
                }
                NativeArtifactKind::StaticArchive => {
                    return Err(RunModeError::BundleNative(BundleNativeError::UnlinkedStaticArchive { index }));
                }
            }
            continue;
        }

        let root_len = match cache_root_len {
            Some(len) => len,
            None => {
                let len = cache_root_from_env(&mut cache_root_buf).map_err(RunModeError::BundleNative)?;
                cache_root_len = Some(len);
                len
            }
        };
        let mut file_path = [0u8; PATH_MOST];
        let (path_len, _) = materialize_verified_to_cache(
            cache_root_buf.get(..root_len).ok_or(RunModeError::BundleNative(BundleNativeError::PathTooLong))?,
            verified,
            &mut file_path,
        )
        .map_err(RunModeError::BundleNative)?;

        let path = file_path.get(..path_len)
            .ok_or(RunModeError::BundleNative(BundleNativeError::PathTooLong))?;
        match entry.kind() {
            NativeArtifactKind::Bnl2Dylib => {
                natives.open_path(path, record)?;
                primary_index = Some(index);
                primary_record = Some(record);
            }
            NativeArtifactKind::DynamicLib => {
                natives.open_auxiliary_path(path, record)?;
            }
            NativeArtifactKind::StaticArchive => {
                return Err(RunModeError::BundleNative(BundleNativeError::UnlinkedStaticArchive { index }));
            }
        }
    }

    Ok(Some(OpenedBundleNatives {
        natives,
        primary_index,
        primary_record,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_launch::bundle_archive::{NativeArtifactInput, encode_into, host_target_triple};
    use blaze_own::cap;

    use crate::guarded::guard;

    fn temp_dir_for(name: &str) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "blaze-bundle-native-test-{}-{}-{}",
            std::process::id(),
            TMP_NONCE.fetch_add(1, Ordering::Relaxed),
            name,
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create test temp dir");
        dir
    }

    #[test]
    fn resolve_cache_root_follows_blaze_home_then_home_then_tmpdir_and_rejects_dotdot() {
        let mut out = [0u8; PATH_MOST];
        let n1 = resolve_cache_root(Some(b"/custom/bh/"), Some(b"/home/alice"), Some(b"/var/tmp"), 501, &mut out)
            .expect("BLAZE_HOME precedence");
        assert_eq!(&out[..n1], b"/custom/bh/cache/bundle-native");

        let n2 = resolve_cache_root(None, Some(b"/home/alice/"), Some(b"/var/tmp"), 501, &mut out)
            .expect("HOME fallback");
        assert_eq!(&out[..n2], b"/home/alice/.blaze/cache/bundle-native");

        let n3 = resolve_cache_root(Some(b""), Some(b""), Some(b"/var/tmp/"), 501, &mut out)
            .expect("TMPDIR fallback");
        assert_eq!(&out[..n3], b"/var/tmp/blaze-bundle-native-501");

        let n4 = resolve_cache_root(None, None, None, 0, &mut out).expect("/tmp fallback");
        assert_eq!(&out[..n4], b"/tmp/blaze-bundle-native-0");

        assert_eq!(
            resolve_cache_root(Some(b"/custom/../escape"), None, None, 501, &mut out),
            Err(BundleNativeError::PathTooLong)
        );
    }

    #[test]
    fn round_trip_extract_verifies_permissions_cache_hit_substitution_and_planted_control() {
        use std::os::unix::ffi::OsStrExt as _;
        use std::os::unix::fs::PermissionsExt as _;

        let alloc = blaze_own::testing::heap().alloc();
        let target = host_target_triple();
        let boot = b"BZEX01\0\0synthetic-boot";
        let payload = b"\xcf\xfa\xed\xfesynthetic-native-payload-for-round-trip-extraction";
        let input = [NativeArtifactInput {
            record_id: [0x33; 32],
            kind: NativeArtifactKind::Bnl2Dylib,
            eager: true,
            name: "libsynthetic_native.dylib",
            target,
            words: &[[0x44; 32]],
            payload,
        }];
        let mut wire = guard(cap::Vec::new(), alloc);
        encode_into(boot, &input, &mut (&mut wire.get_mut().0, alloc)).expect("encode archive");

        let view = BundleArchiveView::decode(wire.as_slice()).expect("decode archive");
        let entry = view.native(0).expect("native entry");

        let dir = temp_dir_for("roundtrip");
        let cache_root = dir.join("cache/bundle-native");
        let mut extracted_path = [0u8; PATH_MOST];
        let (path_len, first) = materialize_native_to_cache(
            cache_root.as_os_str().as_bytes(),
            entry,
            target,
            DigestCheck::Verify,
            &mut extracted_path,
        )
        .expect("first unpack succeeds");
        assert_eq!(first, MaterializeOutcome::Extracted);

        let on_disk = std::path::Path::new(
            core::str::from_utf8(&extracted_path[..path_len]).expect("UTF-8 extracted path"),
        );
        assert_eq!(std::fs::read(on_disk).expect("read extracted"), payload);
        let file_mode = std::fs::metadata(on_disk).expect("stat file").permissions().mode() & 0o777;
        assert_eq!(file_mode, 0o500, "extracted native lib must be 0500 read+exec only");
        let slot_mode = std::fs::metadata(on_disk.parent().expect("slot dir"))
            .expect("stat slot dir")
            .permissions()
            .mode()
            & 0o777;
        assert_eq!(slot_mode, 0o700, "slot cache dir must be 0700 user-private");

        // Second unpack is an immediate cache hit with zero rewrite.
        let mut second_path = [0u8; PATH_MOST];
        let (second_len, second) = materialize_native_to_cache(
            cache_root.as_os_str().as_bytes(),
            entry,
            target,
            DigestCheck::Verify,
            &mut second_path,
        )
        .expect("second unpack hits cache");
        assert_eq!(second, MaterializeOutcome::CacheHit);
        assert_eq!(&extracted_path[..path_len], &second_path[..second_len]);

        // Same-length cached-file substitution attack: modifying the cached file (even restoring
        // exact length and 0500 mode) MUST be caught by cache-hit BLAKE3 verification.
        std::fs::set_permissions(on_disk, std::fs::Permissions::from_mode(0o700)).expect("chmod rw");
        let mut substituted = *payload;
        substituted[6] ^= 0x01;
        std::fs::write(on_disk, &substituted).expect("write substituted bytes");
        std::fs::set_permissions(on_disk, std::fs::Permissions::from_mode(0o500)).expect("restore 0500");
        assert_eq!(
            materialize_native_to_cache(
                cache_root.as_os_str().as_bytes(),
                entry,
                target,
                DigestCheck::Verify,
                &mut second_path,
            ),
            Err(BundleNativeError::CacheCorrupt { index: 0 }),
            "same-length cached-file substitution must be refused"
        );

        // Target triple mismatch refused loudly.
        let wrong_target = if target == "aarch64-apple-darwin" {
            "x86_64-unknown-linux-gnu"
        } else {
            "aarch64-apple-darwin"
        };
        assert_eq!(
            verify_native_entry(entry, wrong_target, DigestCheck::Verify).err(),
            Some(BundleNativeError::TargetMismatch { index: 0 })
        );

        // Tamper test + planted-bug control (Rule 23):
        // Flip 1 bit in the embedded native payload inside the archive.
        let mut tampered = with alloc = alloc { guard(wire.get().0.clone_in(), alloc) };
        let pos = tampered.as_slice()
            .windows(payload.len())
            .position(|w| w == payload)
            .expect("find payload in archive");
        tampered.as_mut_slice()[pos + 4] ^= 0x80;
        let bad_view = BundleArchiveView::decode(tampered.as_slice()).expect("decode tampered structure");
        let bad_entry = bad_view.native(0).expect("tampered entry");

        let tamper_dir = temp_dir_for("tamper");
        let tamper_root = tamper_dir.join("cache/bundle-native");
        let mut unused_path = [0u8; PATH_MOST];
        assert_eq!(
            materialize_native_to_cache(
                tamper_root.as_os_str().as_bytes(),
                bad_entry,
                target,
                DigestCheck::Verify,
                &mut unused_path,
            ),
            Err(BundleNativeError::DigestMismatch { index: 0 }),
            "tampered embedded native bytes must be rejected by BLAKE3 verification"
        );
        assert!(
            !tamper_root.exists(),
            "failed BLAKE3 verification must not create or write cache files"
        );

        // PLANTED-BUG CONTROL: skipping the BLAKE3 check lets the exact same corrupted bytes extract.
        let (planted_len, planted_outcome) = materialize_native_to_cache(
            tamper_root.as_os_str().as_bytes(),
            bad_entry,
            target,
            DigestCheck::PlantedSkip,
            &mut unused_path,
        )
        .expect("planted-bug control skips digest check");
        assert_eq!(planted_outcome, MaterializeOutcome::Extracted);
        let planted_path = std::path::Path::new(
            core::str::from_utf8(&unused_path[..planted_len]).expect("planted UTF-8 path"),
        );
        assert_ne!(
            std::fs::read(planted_path).expect("read planted file").as_slice(),
            payload,
            "planted-bug control must actually write the corrupted bytes when BLAKE3 check is disabled"
        );

        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&tamper_dir);
    }

    #[cfg(all(any(target_os = "macos", target_os = "linux"), target_arch = "aarch64"))]
    #[test]
    fn real_bnl2_embedded_native_round_trips_through_extract_dlopen_words_inits_and_call() {
        use std::os::unix::ffi::OsStrExt as _;

        use blaze_code::record::Symbol as CodeSymbol;
        #[cfg(target_os = "macos")]
        use blaze_export::native_dylib::write as write_bnl2;
        #[cfg(target_os = "linux")]
        use blaze_export::native_so::write as write_bnl2;
        use blaze_native::Platform;
        use blaze_native::image::{FixTo, Fixup, Image, Import, Placed, Region};
        use blaze_native::libraries::{Library, LibraryKind, Source, source};
        use blaze_run::SlotId;

        use crate::code_unwind::Step;
        use crate::native_lib::{self, NativeLoad, NativeWordSlot};
        use crate::run_mode::{Memory, Outside, Placing, Room, ThreadKey};

        const LIBRARY: RecordId = RecordId([0x6d; 32]);
        const IDENT: &str = "6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d6d";
        const RUST_WORD_SYM: [u8; 32] = [0xb1; 32];
        #[cfg(target_os = "macos")]
        const START: u64 = 0x4000;
        #[cfg(target_os = "macos")]
        const GOT_AT: u64 = 0x8000;
        #[cfg(target_os = "macos")]
        const DATA_AT: u64 = 0xC000;
        #[cfg(target_os = "linux")]
        const START: u64 = 0x1_0000;
        #[cfg(target_os = "linux")]
        const GOT_AT: u64 = 0x2_0000;
        #[cfg(target_os = "linux")]
        const DATA_AT: u64 = 0x3_0000;
        const WORDS_AT: u64 = DATA_AT + 0x30;
        const INITS_AT: u64 = DATA_AT + 0x38;
        const ZERO_AT: u64 = DATA_AT + 0x40;
        const MOV_W0_7: u32 = 0x5280_00E0;
        const MOV_W0_1337: u32 = 0x5282_66E0; // movz w0, #0x1337
        const STR_W0_X1: u32 = 0xB900_0020; // str w0, [x1]
        const RET: u32 = 0xd65f_03c0;

        fn adr_x1(pc_rel: i32) -> u32 {
            let imm = pc_rel.cast_unsigned();
            let immlo = imm & 0x3;
            let immhi = (imm >> 2) & 0x7_ffff;
            (immlo << 29) | (0b10000 << 24) | (immhi << 5) | 1
        }

        struct SlotsOnly;
        impl Memory for SlotsOnly {
            fn stub(&mut self, _slot: SlotId) -> Result<(), RunModeError> {
                Ok(())
            }
            fn word(&self, slot: SlotId) -> u64 {
                0x6000_0000 + 8 * u64::from(slot.0)
            }
            fn address_word(&self, slot: SlotId) -> u64 {
                0x6800_0000 + 8 * u64::from(slot.0)
            }
            fn thunk(&self, slot: SlotId) -> u64 {
                0x7000_0000 + 16 * u64::from(slot.0)
            }
            fn outside(&mut self, _record: RecordId, symbol: CodeSymbol, _name: &str, _weak: bool) -> Result<Outside, RunModeError> {
                Err(RunModeError::NoNativeLibrary { symbol })
            }
            fn reserve(&mut self, _len: usize, _align: usize) -> Result<u64, RunModeError> {
                Err(RunModeError::NotBuilt { what: "slots only" })
            }
            fn reserve_hot(&mut self, _len: usize, _align: usize) -> Result<u64, RunModeError> {
                Err(RunModeError::NotBuilt { what: "slots only" })
            }
            fn carry(&mut self, _step: Step, _placing: &Placing<'_>) -> Result<(), RunModeError> {
                Err(RunModeError::NotBuilt { what: "slots only" })
            }
            fn static_word(&self, index: u32) -> u64 {
                0x5800_0000 + 8 * u64::from(index)
            }
            fn reserve_data(&mut self, _len: usize, _align: usize) -> Result<u64, RunModeError> {
                Err(RunModeError::NotBuilt { what: "slots only" })
            }
            fn publish_static(&mut self, _index: u32, _at: u64, _bytes: &[u8], _room: Room) -> Result<(), RunModeError> {
                Err(RunModeError::NotBuilt { what: "slots only" })
            }
            fn thread_key(&mut self, _ender: u64) -> Result<ThreadKey, RunModeError> {
                Err(RunModeError::NotBuilt { what: "slots only" })
            }
            fn write(&mut self, _at: u64, _bytes: &[u8]) -> Result<(), RunModeError> {
                Err(RunModeError::NotBuilt { what: "slots only" })
            }
        }

        let alloc = blaze_own::testing::heap().alloc();
        let rows = [
            (Region::Text, START, 24, 2),
            (Region::Const, START + 24, 0, 0),
            (Region::EhFrame, START + 24, 0, 3),
            (Region::UnwindInfo, START + 24, 0, 2),
            (Region::Got, GOT_AT, 8, 3),
            (Region::Data, DATA_AT, 48, 3),
            (Region::Words, WORDS_AT, 8, 3),
            (Region::Inits, INITS_AT, 8, 3),
            (Region::ThreadVars, ZERO_AT, 0, 3),
            (Region::ThreadData, ZERO_AT, 0, 0),
            (Region::ThreadZero, ZERO_AT, 0, 0),
            (Region::Zero, ZERO_AT, 16, 3),
        ].map(|(region, at, len, align_log2)| Placed { region, at, len, align_log2 });
        let mut bytes = with alloc = alloc { cap::Vec::from_elem(0u8, usize::from_ne_bytes((ZERO_AT - START).to_ne_bytes())) };
        let put32 = |buf: &mut [u8], at: u64, v: u32| {
            let i = usize::from_ne_bytes((at - START).to_ne_bytes());
            buf[i..i + 4].copy_from_slice(&v.to_le_bytes());
        };
        let put64 = |buf: &mut [u8], at: u64, v: u64| {
            let i = usize::from_ne_bytes((at - START).to_ne_bytes());
            buf[i..i + 8].copy_from_slice(&v.to_le_bytes());
        };
        // c_seven at START: mov w0, #7; ret
        put32(&mut bytes, START, MOV_W0_7);
        put32(&mut bytes, START + 4, RET);
        // c_init at START + 8: adr x1, ZERO_AT; mov w0, #0x1337; str w0, [x1]; ret
        let init_to_zero = i32::try_from(ZERO_AT - (START + 8)).expect("adr offset fits");
        put32(&mut bytes, START + 8, adr_x1(init_to_zero));
        put32(&mut bytes, START + 12, MOV_W0_1337);
        put32(&mut bytes, START + 16, STR_W0_X1);
        put32(&mut bytes, START + 20, RET);

        put32(&mut bytes, DATA_AT, native_lib::MAGIC);
        put32(&mut bytes, DATA_AT + 4, 1);
        put32(&mut bytes, DATA_AT + 8, 1);
        put32(&mut bytes, DATA_AT + 12, 0);
        put64(&mut bytes, DATA_AT + 16, WORDS_AT);
        put64(&mut bytes, DATA_AT + 24, INITS_AT);
        put64(&mut bytes, DATA_AT + 32, ZERO_AT);
        put64(&mut bytes, DATA_AT + 40, ZERO_AT);

        let fixups = [
            Fixup { at: GOT_AT, to: FixTo::Import { index: 0, addend: 0 } },
            Fixup { at: INITS_AT, to: FixTo::rebase(START + 8) },
        ];
        #[cfg(target_os = "macos")]
        let (platform, puts, exports, word, libc) = {
            let Ok(Source::Stub(at)) = source(Platform::MacosArm64, Library { kind: LibraryKind::Dylib, name: "c" }) else {
                panic!("macOS libc stub");
            };
            let stub = b"--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64e-macos ]\ninstall-name: '/usr/lib/libSystem.B.dylib'\n...\n";
            (
                Platform::MacosArm64,
                b"_puts".as_slice(),
                [(b"___blaze_native_v1".as_slice(), DATA_AT), (b"_c_init".as_slice(), START + 8), (b"_c_seven".as_slice(), START)],
                b"_rust_word".as_slice(),
                at.linked(stub).expect("libc linked"),
            )
        };
        #[cfg(target_os = "linux")]
        let (platform, puts, exports, word, libc) = {
            let Ok(Source::Linked(linked)) = source(Platform::LinuxArm64, Library { kind: LibraryKind::Dylib, name: "c" }) else {
                panic!("linux libc");
            };
            (
                Platform::LinuxArm64,
                b"puts".as_slice(),
                [(b"__blaze_native_v1".as_slice(), DATA_AT), (b"c_init".as_slice(), START + 8), (b"c_seven".as_slice(), START)],
                b"rust_word".as_slice(),
                linked,
            )
        };

        let image = with alloc = alloc {
            let mut regions = cap::Vec::new();
            regions.extend_from_iter(rows);
            guard(Image {
                platform,
                regions,
                bytes,
                file_start: START,
                end: ZERO_AT + 16,
                fixups: cap::Vec::from_slice(&fixups),
                tls: cap::Vec::new(),
                imports: cap::Vec::from_slice(&[Import { name: puts, weak: false }]),
                exports: cap::Vec::from_slice(&exports),
                words: cap::Vec::from_slice(&[word]),
                inits: 1,
                descriptor_at: DATA_AT,
                libraries: cap::Vec::from_slice(&[libc]),
                unwind: cap::Vec::new(),
                frames: cap::Vec::new(),
                eh_pointers: cap::Vec::new(),
            }, alloc)
        };
        let mut bnl2_file = guard(cap::Vec::new(), alloc);
        with alloc = alloc { write_bnl2(&image.get().0, IDENT, &mut bnl2_file.get_mut().0) }.expect("write synthetic BNL2");

        let target = host_target_triple();
        let archive_name = if cfg!(target_os = "macos") {
            "libbundle_test_bnl2.dylib"
        } else {
            "libbundle_test_bnl2.so"
        };
        let inputs = [NativeArtifactInput {
            record_id: LIBRARY.0,
            kind: NativeArtifactKind::Bnl2Dylib,
            eager: true,
            name: archive_name,
            target,
            words: &[RUST_WORD_SYM],
            payload: bnl2_file.as_slice(),
        }];
        let mut archive_bytes = guard(cap::Vec::new(), alloc);
        encode_into(b"BZEX01\0\0placeholder", &inputs, &mut (&mut archive_bytes.get_mut().0, alloc)).expect("encode BZBA01");

        let view = BundleArchiveView::decode(archive_bytes.as_slice()).expect("decode BZBA01");
        let entry = view.native(0).expect("bnl2 entry");
        let dir = temp_dir_for("real-dlopen");
        let cache_root = dir.join("cache/bundle-native");
        let mut out_path = [0u8; PATH_MOST];
        let (path_len, outcome) = materialize_native_to_cache(
            cache_root.as_os_str().as_bytes(),
            entry,
            target,
            DigestCheck::Verify,
            &mut out_path,
        )
        .expect("materialize BNL2");
        assert_eq!(outcome, MaterializeOutcome::Extracted);

        let mut natives = DlNatives::empty_for_bundle();
        natives.open_path(&out_path[..path_len], LIBRARY).expect("dlopen materialized BNL2");
        let word_slots = [NativeWordSlot { slot: SlotId(1), is_new: false }];
        // Reject invalid tables and even a malformed final row before any write.
        struct BadCell<'a> { image: &'a mut DlNatives, word_at: u64, cell_at: u64 }
        impl native_lib::Natives for BadCell<'_> {
            fn open(&mut self, _: RecordId) -> Result<u64, native_lib::NativeError> {
                Ok(0x1000)
            }
            fn descriptor(&mut self, record: RecordId) -> Result<native_lib::Descriptor, native_lib::NativeError> {
                let mut d = native_lib::Natives::descriptor(self.image, record)?;
                d.word_at = self.word_at;
                d.pointers = 2;
                d.pointer_at = 0x100;
                d.init_at = 0x180;
                Ok(d)
            }
            fn pointer_row(&mut self, address: u64) -> native_lib::PointerRow {
                let at = if address == 0x1100 { 0x300 } else { self.cell_at };
                native_lib::PointerRow { at, word: 0, pad: 0 }
            }
            fn write_word(&mut self, address: u64, _: u64) {
                panic!("write at {address:#x} before validation completed");
            }
            fn lookup(&mut self, _: &str) -> Option<u64> {
                unreachable!("no bindings during native load")
            }
        }
        for (word_at, cell_at) in [
            (0x80, u64::MAX), (0x80, 0x110), (0x108, 0x200), (0x180, 0x200),
            (0x80, 0x179), (0x80, 0x87),
        ] {
            let mut bad = BadCell { image: &mut natives, word_at, cell_at };
            assert!(matches!(
                NativeLoad::start(LIBRARY, &word_slots, &mut bad, &mut SlotsOnly),
                Err(RunModeError::Native(native_lib::NativeError::Range { .. }))
            ));
        }
        let loaded = NativeLoad::start(LIBRARY, &word_slots, &mut natives, &mut SlotsOnly)
            .expect("NativeLoad::start reuses pre-opened handle and fills word 0");
        assert_eq!((loaded.record, loaded.inits), (LIBRARY, 1));
        let zero = core::ptr::with_exposed_provenance::<u32>(usize::from_ne_bytes((loaded.base + ZERO_AT).to_ne_bytes()));
        // SAFETY: ZERO_AT starts the fixture's 16-byte zero region at an
        // eight-byte boundary. The image remains loaded and no initializer runs
        // concurrently with this four-byte read.
        let before_init = unsafe { zero.read_volatile() };
        assert_eq!(before_init, 0, "initializer must not have executed during dlopen");
        native_lib::run_inits(loaded).expect("run_inits succeeds");
        // SAFETY: c_init has returned, so we can reread the same live aligned
        // cell after its 32-bit store.
        let after_init = unsafe { zero.read_volatile() };
        assert_eq!(after_init, 0x1337, "rebased C initializer must execute and write sentinel");

        let word = core::ptr::with_exposed_provenance::<u64>(usize::from_ne_bytes((loaded.base + WORDS_AT).to_ne_bytes()));
        // SAFETY: WORDS_AT names the fixture's eight-byte aligned slot.
        // NativeLoad::start initialized it and the test still owns the image.
        let written_word = unsafe { word.read() };
        assert_eq!(written_word, 0x7000_0010, "word 0 must hold slot 1's entry thunk");

        let addr = native_lib::bind(Some(&mut natives), LIBRARY, CodeSymbol([0x77; 32]), "c_seven", false)
            .expect("dlsym c_seven through bundle native handle");
        assert_ne!(addr, 0);
        let entry = core::ptr::with_exposed_provenance::<()>(usize::from_ne_bytes(addr.to_ne_bytes()));
        // SAFETY: the live image exports c_seven at the fixture's executable
        // entry. It takes no arguments and returns an i32 in w0 per the C ABI.
        let c_seven: extern "C" fn() -> i32 = unsafe { core::mem::transmute(entry) };
        assert_eq!(c_seven(), 7);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn native_pointer_cell_in_packed_data_preserves_neighbors() {
        let mut storage = [0xa5a5_a5a5_a5a5_a5a5u64; 2];
        let cell = crate::wide(storage.as_mut_ptr().expose_provenance()) + 1;
        let value = 0x1234_5678_aabb_ccddu64;
        // SAFETY: storage is exclusively owned, and the packed eight-byte cell at
        // byte offset one fits in its sixteen initialized bytes.
        unsafe { crate::native_lib::write_native_cell(cell, value) };
        let mut expected = [0xa5u8; 16];
        expected[1..9].copy_from_slice(&value.to_ne_bytes());
        assert_eq!(storage[0].to_ne_bytes(), expected[..8]);
        assert_eq!(storage[1].to_ne_bytes(), expected[8..]);
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn invalid_initializer_ranges_are_refused_before_reading() {
        use crate::native_lib::{Loaded, NativeError, run_inits};
        for inits_at in [0, 0x1001, u64::MAX - 7] {
            let loaded = Loaded { record: RecordId([0; 32]), base: 0, inits_at, inits: 2 };
            assert!(matches!(run_inits(loaded), Err(crate::run_mode::RunModeError::Native(NativeError::Range { .. }))));
        }
    }
}
