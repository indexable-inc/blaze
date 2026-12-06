//! Content-addressed immutable Blaze binary snapshots under `blaze_paths::home::BINS`
//! (`~/.blaze/bins/<16-hex-blake3>/` holding `blaze`, `blaze-launcher`, `blaze-fact-shim`),
//! with atomic `current` (`blaze_paths::home::BINS_CURRENT`) and `previous`
//! (`blaze_paths::home::BINS_PREVIOUS`) symlinks for 0 ms upgrades and rollbacks.
//!
//! Invariants:
//! - Snapshots are immutable: once `<16-hex>/` exists, `promote_snapshot` NEVER overwrites it.
//! - Symlink updates (`current`, `previous`) are atomic via sibling temp symlink + `rename`.
//! - Re-promoting the already-active `current` hash is idempotent and NEVER clobbers `previous`.
//! - `list_retained_hashes` always preserves `current`, `previous`, and the `K` most recent
//!   snapshots so `blaze gc` never evicts active binaries or rollback targets.

use core::fmt;
use core::sync::atomic::{AtomicU64, Ordering};

use blaze_own::Alloc;
use blaze_own::cap::String as CapString;
use crate::guarded::{Guarded, guard};

/// Number of recent binary snapshots retained by default in addition to `current` and `previous`.
pub(crate) const DEFAULT_KEEP_RECENT: usize = 5;

/// Hex length of a snapshot directory name (first 8 bytes of BLAKE3 digest = 16 lowercase hex).
pub(crate) const SNAPSHOT_HASH_HEX_LEN: usize = 16;

/// Binary file names stored inside each immutable snapshot directory.
pub(crate) const BLAZE_BIN: &str = blaze_paths::BLAZE_BIN;
#[allow(dead_code, reason = "CAS binary shelf promotion API; used by install/upgrade tooling and tests")]
pub(crate) const LAUNCHER_BIN: &str = blaze_paths::LAUNCHER_BIN;
#[allow(dead_code, reason = "CAS binary shelf promotion API; used by install/upgrade tooling and tests")]
pub(crate) const FACT_SHIM_BIN: &str = blaze_paths::FACT_SHIM_BIN;

/// Upper bound on directory entries inspected inside `~/.blaze/bins/` (Rule 18).
const MAX_SNAPSHOTS_SCAN: usize = 4096;

#[allow(dead_code, reason = "used by promote_snapshot and atomic_replace_symlink")]
static TEMP_SEQ: AtomicU64 = AtomicU64::new(1);

/// Why a CAS binary shelf operation failed (Rule 3 & Rule 19: names step, path, and OS cause).
#[derive(Debug)]
#[allow(dead_code, reason = "variants used by promote_snapshot / rollback_snapshot CLI and tests")]
pub(crate) enum BinShelfError {
    Io {
        what: &'static str,
        path: std::string::String,
        source: std::io::Error,
    },
    NotADir {
        path: std::string::String,
    },
    MissingPrevious {
        bins_dir: std::string::String,
    },
    InvalidSnapshotTarget {
        link: &'static str,
        target: std::string::String,
    },
    MissingSnapshotDir {
        hash: std::string::String,
        dir: std::string::String,
    },
    #[cfg(not(unix))]
    UnsupportedPlatform,
}

impl fmt::Display for BinShelfError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BinShelfError::Io { what, path, source } => write!(f, "bin shelf {what} `{path}`: {source}"),
            BinShelfError::NotADir { path } => write!(f, "bin shelf snapshot path `{path}` exists and is not a directory"),
            BinShelfError::MissingPrevious { bins_dir } => {
                write!(f, "bin shelf rollback: no `{}` symlink under `{bins_dir}`", blaze_paths::home::names::BINS_PREVIOUS)
            }
            BinShelfError::InvalidSnapshotTarget { link, target } => {
                write!(f, "bin shelf symlink `{link}` points to `{target}`, not a 16-hex snapshot hash")
            }
            BinShelfError::MissingSnapshotDir { hash, dir } => {
                write!(f, "bin shelf snapshot `{hash}` is missing or incomplete at `{dir}`")
            }
            #[cfg(not(unix))]
            BinShelfError::UnsupportedPlatform => f.write_str("bin shelf symlinks require a Unix platform"),
        }
    }
}

impl core::error::Error for BinShelfError {}

fn io_err(what: &'static str, path: &std::path::Path, source: std::io::Error) -> BinShelfError {
    BinShelfError::Io {
        what,
        path: path.display().to_string(),
        source,
    }
}

/// Outcome of [`promote_snapshot`].
#[derive(Clone, PartialEq, Eq, Debug)]
#[allow(dead_code, reason = "CAS binary shelf promotion API; used by install/upgrade tooling and tests")]
pub(crate) struct PromoteOutcome {
    pub(crate) hash: [u8; SNAPSHOT_HASH_HEX_LEN],
    pub(crate) snapshot_dir: std::path::PathBuf,
    pub(crate) already_present: bool,
    pub(crate) previous_hash: Option<[u8; SNAPSHOT_HASH_HEX_LEN]>,
}

#[allow(dead_code, reason = "CAS binary shelf promotion API; used by install/upgrade tooling and tests")]
impl PromoteOutcome {
    pub(crate) fn hash_str(&self) -> &str {
        core::str::from_utf8(&self.hash).expect("snapshot hash is lowercase ASCII hex")
    }

    pub(crate) fn previous_str(&self) -> Option<&str> {
        self.previous_hash
            .as_ref()
            .map(|h| core::str::from_utf8(h).expect("snapshot hash is lowercase ASCII hex"))
    }
}

/// Outcome of [`rollback_snapshot`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[allow(dead_code, reason = "CAS binary shelf rollback API; used by install/upgrade tooling and tests")]
pub(crate) struct RollbackOutcome {
    pub(crate) restored_hash: [u8; SNAPSHOT_HASH_HEX_LEN],
    pub(crate) previous_current: Option<[u8; SNAPSHOT_HASH_HEX_LEN]>,
}

#[allow(dead_code, reason = "CAS binary shelf rollback API; used by install/upgrade tooling and tests")]
impl RollbackOutcome {
    pub(crate) fn restored_str(&self) -> &str {
        core::str::from_utf8(&self.restored_hash).expect("snapshot hash is lowercase ASCII hex")
    }
}

/// Computes the 16-lowercase-hex BLAKE3 snapshot identifier for `bytes`.
pub(crate) fn snapshot_hash_of_bytes(bytes: &[u8]) -> [u8; SNAPSHOT_HASH_HEX_LEN] {
    let digest = blaze_blake3::hash(bytes);
    let mut prefix = [0u8; 8];
    prefix.copy_from_slice(&digest[..8]);
    blaze_hex::encode_array::<8, SNAPSHOT_HASH_HEX_LEN>(&prefix)
}

/// Returns `true` iff `name` is a valid 16-lowercase-hex snapshot hash directory name.
pub(crate) fn is_snapshot_hash_name(name: &str) -> bool {
    name.len() == SNAPSHOT_HASH_HEX_LEN && blaze_hex::decode_lower_array::<8>(name.as_bytes()).is_ok()
}

fn parse_hash_name(name: &str) -> Option<[u8; SNAPSHOT_HASH_HEX_LEN]> {
    if !is_snapshot_hash_name(name) {
        return None;
    }
    let mut out = [0u8; SNAPSHOT_HASH_HEX_LEN];
    out.copy_from_slice(name.as_bytes());
    Some(out)
}

/// Returns `<home_dir>/.blaze/bins`.
pub(crate) fn bins_dir_of(home_dir: &std::path::Path) -> std::path::PathBuf {
    home_dir.join(blaze_paths::home::BINS)
}

/// Reads the 16-hex snapshot target of `<bins_dir>/<link_name>`, returning `Ok(None)` if absent.
fn read_link_hash(
    bins_dir: &std::path::Path,
    link_name: &'static str,
) -> Result<Option<[u8; SNAPSHOT_HASH_HEX_LEN]>, BinShelfError> {
    let link_path = bins_dir.join(link_name);
    let target = match std::fs::read_link(&link_path) {
        Ok(target) => target,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(err) => return Err(io_err("reading symlink", &link_path, err)),
    };
    let target_str = target.to_string_lossy();
    let trimmed = target_str.trim_end_matches('/');
    let leaf = trimmed.rsplit('/').next().unwrap_or(trimmed);
    let Some(parsed) = parse_hash_name(leaf) else {
        return Err(BinShelfError::InvalidSnapshotTarget {
            link: link_name,
            target: target_str.into_owned(),
        });
    };
    Ok(Some(parsed))
}

/// Atomically points `<bins_dir>/<link_name>` at relative target `target_hash` via sibling temp
/// symlink + `rename`.
#[allow(dead_code, reason = "CAS binary shelf promotion/rollback API")]
fn atomic_replace_symlink(
    bins_dir: &std::path::Path,
    link_name: &'static str,
    target_hash: &str,
) -> Result<(), BinShelfError> {
    #[cfg(unix)]
    {
        let pid = std::process::id();
        let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp_path = bins_dir.join(std::format!(".{link_name}.{pid}.{seq}.tmp"));
        let dst_path = bins_dir.join(link_name);
        let _ = std::fs::remove_file(&tmp_path);
        std::os::unix::fs::symlink(target_hash, &tmp_path).map_err(|e| io_err("creating temp symlink", &tmp_path, e))?;
        if let Err(err) = std::fs::rename(&tmp_path, &dst_path) {
            let _ = std::fs::remove_file(&tmp_path);
            return Err(io_err("atomically replacing symlink", &dst_path, err));
        }
        Ok(())
    }
    #[cfg(not(unix))]
    {
        let _ = (bins_dir, link_name, target_hash);
        Err(BinShelfError::UnsupportedPlatform)
    }
}

#[allow(dead_code, reason = "CAS binary shelf promotion API")]
fn write_immutable_bin(
    dir: &std::path::Path,
    name: &str,
    bytes: &[u8],
) -> Result<(), BinShelfError> {
    let dst = dir.join(name);
    std::fs::write(&dst, bytes).map_err(|e| io_err("writing binary", &dst, e))?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        // Read-only executable (`0o555`) inside a `0o755` directory: immutable to accidental
        // writes while still removable by `blaze gc` when evicted past retention.
        std::fs::set_permissions(&dst, std::fs::Permissions::from_mode(0o555))
            .map_err(|e| io_err("setting immutable executable mode", &dst, e))?;
    }
    Ok(())
}

/// Promotes `blaze_bin` (and optional `launcher_bin`, `fact_shim_bin`) into an immutable
/// content-addressed snapshot `<home_dir>/.blaze/bins/<16-hex-blake3>/`, atomically shifting
/// `current` -> `previous` and pointing `current` -> `<hash>`.
///
/// Zero-overwrite: if `<hash>/` already exists, its files are untouched.
/// Idempotent: if `current` already points at `<hash>`, `previous` is preserved untouched.
#[allow(dead_code, reason = "CAS binary shelf promotion API; used by install/upgrade tooling and tests")]
pub(crate) fn promote_snapshot(
    home_dir: &std::path::Path,
    blaze_bin: &std::path::Path,
    launcher_bin: Option<&std::path::Path>,
    fact_shim_bin: Option<&std::path::Path>,
) -> Result<PromoteOutcome, BinShelfError> {
    let blaze_bytes = std::fs::read(blaze_bin).map_err(|e| io_err("reading blaze binary", blaze_bin, e))?;
    let hash = snapshot_hash_of_bytes(&blaze_bytes);
    let hash_str = core::str::from_utf8(&hash).expect("snapshot hash is ASCII hex");

    let bins_dir = bins_dir_of(home_dir);
    std::fs::create_dir_all(&bins_dir).map_err(|e| io_err("creating bins shelf", &bins_dir, e))?;
    let snap_dir = bins_dir.join(hash_str);

    let already_present = match std::fs::symlink_metadata(&snap_dir) {
        Ok(meta) if meta.is_dir() => true,
        Ok(_) => return Err(BinShelfError::NotADir { path: snap_dir.display().to_string() }),
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
            let launcher_bytes = match launcher_bin {
                Some(path) => Some(std::fs::read(path).map_err(|e| io_err("reading launcher binary", path, e))?),
                None => None,
            };
            let shim_bytes = match fact_shim_bin {
                Some(path) => Some(std::fs::read(path).map_err(|e| io_err("reading fact-shim binary", path, e))?),
                None => None,
            };

            let pid = std::process::id();
            let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let stage_dir = bins_dir.join(std::format!(".{hash_str}.{pid}.{seq}.tmp"));
            std::fs::create_dir(&stage_dir).map_err(|e| io_err("creating staging dir", &stage_dir, e))?;

            let write_all = || -> Result<(), BinShelfError> {
                write_immutable_bin(&stage_dir, BLAZE_BIN, &blaze_bytes)?;
                if let Some(bytes) = launcher_bytes.as_deref() {
                    write_immutable_bin(&stage_dir, LAUNCHER_BIN, bytes)?;
                }
                if let Some(bytes) = shim_bytes.as_deref() {
                    write_immutable_bin(&stage_dir, FACT_SHIM_BIN, bytes)?;
                }
                Ok(())
            };
            if let Err(err) = write_all() {
                let _ = std::fs::remove_dir_all(&stage_dir);
                return Err(err);
            }

            match std::fs::rename(&stage_dir, &snap_dir) {
                Ok(()) => false,
                Err(err) => {
                    let _ = std::fs::remove_dir_all(&stage_dir);
                    if std::fs::symlink_metadata(&snap_dir).is_ok_and(|m| m.is_dir()) {
                        true
                    } else {
                        return Err(io_err("publishing immutable snapshot dir", &snap_dir, err));
                    }
                }
            }
        }
        Err(err) => return Err(io_err("statting snapshot dir", &snap_dir, err)),
    };

    let current_before = read_link_hash(&bins_dir, blaze_paths::home::names::BINS_CURRENT)?;
    let previous_before = read_link_hash(&bins_dir, blaze_paths::home::names::BINS_PREVIOUS)?;

    if current_before == Some(hash) {
        return Ok(PromoteOutcome {
            hash,
            snapshot_dir: snap_dir,
            already_present,
            previous_hash: previous_before,
        });
    }

    if let Some(prev) = current_before {
        let prev_str = core::str::from_utf8(&prev).expect("snapshot hash is ASCII hex");
        atomic_replace_symlink(&bins_dir, blaze_paths::home::names::BINS_PREVIOUS, prev_str)?;
    }
    atomic_replace_symlink(&bins_dir, blaze_paths::home::names::BINS_CURRENT, hash_str)?;

    Ok(PromoteOutcome {
        hash,
        snapshot_dir: snap_dir,
        already_present,
        previous_hash: current_before,
    })
}

/// Atomically swaps `previous` -> `current` (0 ms rollback to the last known-good compiler).
/// If `current` existed and differed from `previous`, `previous` is updated to the old `current`.
#[allow(dead_code, reason = "CAS binary shelf rollback API; used by install/upgrade tooling and tests")]
pub(crate) fn rollback_snapshot(home_dir: &std::path::Path) -> Result<RollbackOutcome, BinShelfError> {
    let bins_dir = bins_dir_of(home_dir);
    let Some(prev_hash) = read_link_hash(&bins_dir, blaze_paths::home::names::BINS_PREVIOUS)? else {
        return Err(BinShelfError::MissingPrevious { bins_dir: bins_dir.display().to_string() });
    };
    let prev_str = core::str::from_utf8(&prev_hash).expect("snapshot hash is ASCII hex");
    let target_dir = bins_dir.join(prev_str);
    if !target_dir.is_dir() || !target_dir.join(BLAZE_BIN).is_file() {
        return Err(BinShelfError::MissingSnapshotDir {
            hash: std::string::String::from(prev_str),
            dir: target_dir.display().to_string(),
        });
    }

    let old_current = read_link_hash(&bins_dir, blaze_paths::home::names::BINS_CURRENT)?;
    atomic_replace_symlink(&bins_dir, blaze_paths::home::names::BINS_CURRENT, prev_str)?;
    if let Some(old) = old_current
        && old != prev_hash
    {
        let old_str = core::str::from_utf8(&old).expect("snapshot hash is ASCII hex");
        atomic_replace_symlink(&bins_dir, blaze_paths::home::names::BINS_PREVIOUS, old_str)?;
    }
    Ok(RollbackOutcome {
        restored_hash: prev_hash,
        previous_current: old_current,
    })
}

/// Returns the sorted, deduplicated set of 16-hex snapshot hashes retained as GC roots under
/// `<home_dir>/.blaze/bins`: always includes `current`, `previous`, and the `keep_recent` most
/// recently modified snapshots so `blaze gc` never evicts rollback targets.
pub(crate) fn list_retained_hashes(
    home_dir: &std::path::Path,
    keep_recent: usize,
) -> Result<std::vec::Vec<std::string::String>, BinShelfError> {
    let bins_dir = bins_dir_of(home_dir);
    let read_dir = match std::fs::read_dir(&bins_dir) {
        Ok(rd) => rd,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(std::vec::Vec::new()),
        Err(err) => return Err(io_err("listing bins shelf", &bins_dir, err)),
    };

    let mut retained: std::vec::Vec<std::string::String> = std::vec::Vec::new();
    if let Some(cur) = read_link_hash(&bins_dir, blaze_paths::home::names::BINS_CURRENT)? {
        retained.push(std::string::String::from(core::str::from_utf8(&cur).expect("ASCII hex")));
    }
    if let Some(prev) = read_link_hash(&bins_dir, blaze_paths::home::names::BINS_PREVIOUS)? {
        retained.push(std::string::String::from(core::str::from_utf8(&prev).expect("ASCII hex")));
    }

    let mut snapshots: std::vec::Vec<(u128, std::string::String)> = std::vec::Vec::new();
    let mut seen = 0usize;
    for entry in read_dir {
        if seen >= MAX_SNAPSHOTS_SCAN {
            break;
        }
        seen += 1;
        let entry = entry.map_err(|e| io_err("reading bins shelf entry", &bins_dir, e))?;
        let name_os = entry.file_name();
        let Some(name) = name_os.to_str() else {
            continue;
        };
        if !is_snapshot_hash_name(name) {
            continue;
        }
        let meta = match std::fs::symlink_metadata(entry.path()) {
            Ok(meta) => meta,
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => continue,
            Err(err) => return Err(io_err("statting snapshot dir", &entry.path(), err)),
        };
        if !meta.is_dir() {
            continue;
        }
        let mtime_ns = meta
            .modified()
            .ok()
            .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
            .map_or(0u128, |d| d.as_nanos());
        snapshots.push((mtime_ns, std::string::String::from(name)));
    }

    // Newest first, deterministic reverse-lexicographic tie-break by hash name.
    snapshots.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| b.1.cmp(&a.1)));
    for (_, name) in snapshots.into_iter().take(keep_recent) {
        retained.push(name);
    }

    retained.sort();
    retained.dedup();
    Ok(retained)
}

/// Resolves `blaze_exe` to its canonical immutable CAS shelf binary path whenever available:
/// 1. Resolves any symlinks (e.g. `~/.blaze/bins/current/blaze` -> `~/.blaze/bins/<16-hex>/blaze`)
///    and relative paths (e.g. `target/release/blaze`) via `std::fs::canonicalize`.
/// 2. If the canonical path is NOT already under `<store_home>/.blaze/bins/<16-hex>/blaze`, checks
///    whether a matching immutable snapshot exists at `<store_home>/.blaze/bins/<hash(blaze_exe)>/blaze`
///    and pins to that immutable CAS path so upgrading `blaze` never breaks older `--jit` binaries.
/// 3. Falls back cleanly to the canonical absolute path (or `blaze_exe` unchanged if not on disk,
///    such as in simulated unit tests).
pub(crate) fn resolve_canonical_blaze<'a>(
    blaze_exe: &str,
    store_home: &str,
    alloc: Alloc<'a>,
) -> Guarded<'a, CapString> {
    let copy = |text: &str| with alloc = alloc { guard(CapString::from_str(text), alloc) };
    let exe_path = std::path::Path::new(blaze_exe);
    let canonical = std::fs::canonicalize(exe_path).ok();
    let active_path = canonical.as_deref().unwrap_or(exe_path);

    let bins_dir = bins_dir_of(std::path::Path::new(store_home));
    let canonical_bins = std::fs::canonicalize(&bins_dir).unwrap_or(bins_dir);

    // Already inside `<store_home>/.blaze/bins/<16-hex>/blaze` -> immutable CAS path!
    if let Ok(rel) = active_path.strip_prefix(&canonical_bins) {
        let mut comps = rel.components();
        if let (Some(std::path::Component::Normal(hash_os)), Some(std::path::Component::Normal(leaf_os)), None) =
            (comps.next(), comps.next(), comps.next())
            && hash_os.to_str().is_some_and(is_snapshot_hash_name)
            && leaf_os == BLAZE_BIN
            && let Some(s) = active_path.to_str()
        {
            return copy(s);
        }
    }

    // If `active_path` exists as a regular file and an identical immutable CAS snapshot exists
    // under `<store_home>/.blaze/bins/<hash>/blaze`, pin to the immutable snapshot.
    if let Ok(bytes) = std::fs::read(active_path) {
        let hash = snapshot_hash_of_bytes(&bytes);
        let hash_str = core::str::from_utf8(&hash).expect("ASCII hex");
        let cas_bin = canonical_bins.join(hash_str).join(BLAZE_BIN);
        if cas_bin.is_file()
            && let Some(s) = cas_bin.to_str()
        {
            return copy(s);
        }
    }

    if let Some(ref canon) = canonical
        && let Some(s) = canon.to_str()
    {
        return copy(s);
    }
    copy(blaze_exe)
}

#[cfg(all(test, unix))]
mod tests {
    use core::time::Duration;

    use super::*;

    fn write_bin(dir: &std::path::Path, name: &str, bytes: &[u8]) -> std::path::PathBuf {
        let p = dir.join(name);
        std::fs::write(&p, bytes).expect("write test binary");
        p
    }

    #[test]
    fn promote_creates_immutable_snapshot_and_is_idempotent_with_zero_overwrite() {
        let base = blaze_core::temp::TempDir::for_test("blaze-bin-shelf-promote-");
        let home = base.join("home");
        let stage = base.join("stage");
        std::fs::create_dir_all(&home).expect("mkdir home");
        std::fs::create_dir_all(&stage).expect("mkdir stage");

        let blaze_v1 = write_bin(&stage, "blaze", b"blaze-binary-v1-payload");
        let launcher_v1 = write_bin(&stage, "blaze-launcher", b"launcher-v1");
        let shim_v1 = write_bin(&stage, "blaze-fact-shim", b"shim-v1");

        let p1 = promote_snapshot(&home, &blaze_v1, Some(&launcher_v1), Some(&shim_v1))
            .expect("initial promote");
        assert!(!p1.already_present);
        assert_eq!(p1.previous_hash, None);
        assert_eq!(p1.hash_str().len(), SNAPSHOT_HASH_HEX_LEN);
        assert!(p1.snapshot_dir.join(BLAZE_BIN).is_file());
        assert!(p1.snapshot_dir.join(LAUNCHER_BIN).is_file());
        assert!(p1.snapshot_dir.join(FACT_SHIM_BIN).is_file());
        assert_eq!(
            std::fs::read_link(home.join(blaze_paths::home::BINS_CURRENT)).expect("current link"),
            std::path::PathBuf::from(p1.hash_str())
        );
        assert!(std::fs::read_link(home.join(blaze_paths::home::BINS_PREVIOUS)).is_err());

        // Re-promoting identical `blaze` binary with different launcher bytes must NOT overwrite
        // the immutable snapshot directory and must NOT clobber `previous`.
        let launcher_tamper = write_bin(&stage, "blaze-launcher-other", b"tampered-launcher");
        let p1_again = promote_snapshot(&home, &blaze_v1, Some(&launcher_tamper), Some(&shim_v1))
            .expect("idempotent re-promote");
        assert!(p1_again.already_present);
        assert_eq!(p1_again.hash, p1.hash);
        assert_eq!(p1_again.previous_hash, None);
        assert_eq!(
            std::fs::read(p1.snapshot_dir.join(LAUNCHER_BIN)).expect("read immutable launcher"),
            b"launcher-v1",
            "existing immutable snapshot must never be overwritten"
        );
    }

    #[test]
    fn promote_v2_shifts_v1_to_previous_and_rollback_restores_v1() {
        let base = blaze_core::temp::TempDir::for_test("blaze-bin-shelf-rollback-");
        let home = base.join("home");
        let stage = base.join("stage");
        std::fs::create_dir_all(&home).expect("mkdir home");
        std::fs::create_dir_all(&stage).expect("mkdir stage");

        let b1 = write_bin(&stage, "blaze-1", b"compiler-v1");
        let l1 = write_bin(&stage, "launcher-1", b"launcher-v1");
        let b2 = write_bin(&stage, "blaze-2", b"compiler-v2");
        let l2 = write_bin(&stage, "launcher-2", b"launcher-v2");

        // Rollback before any previous exists must fail cleanly.
        assert!(matches!(rollback_snapshot(&home), Err(BinShelfError::MissingPrevious { .. })));

        let p1 = promote_snapshot(&home, &b1, Some(&l1), None).expect("promote v1");
        let p2 = promote_snapshot(&home, &b2, Some(&l2), None).expect("promote v2");
        assert_ne!(p1.hash, p2.hash);
        assert_eq!(p2.previous_hash, Some(p1.hash));
        assert_eq!(
            std::fs::read_link(home.join(blaze_paths::home::BINS_CURRENT)).expect("current"),
            std::path::PathBuf::from(p2.hash_str())
        );
        assert_eq!(
            std::fs::read_link(home.join(blaze_paths::home::BINS_PREVIOUS)).expect("previous"),
            std::path::PathBuf::from(p1.hash_str())
        );

        // Re-promoting v2 must preserve `previous == v1`!
        let p2_dup = promote_snapshot(&home, &b2, Some(&l2), None).expect("re-promote v2");
        assert!(p2_dup.already_present);
        assert_eq!(p2_dup.previous_hash, Some(p1.hash));
        assert_eq!(
            std::fs::read_link(home.join(blaze_paths::home::BINS_PREVIOUS)).expect("previous preserved"),
            std::path::PathBuf::from(p1.hash_str())
        );

        // Rollback atomically restores v1 as `current` and shifts v2 to `previous`.
        let rolled = rollback_snapshot(&home).expect("rollback to v1");
        assert_eq!(rolled.restored_hash, p1.hash);
        assert_eq!(rolled.previous_current, Some(p2.hash));
        assert_eq!(
            std::fs::read_link(home.join(blaze_paths::home::BINS_CURRENT)).expect("current after rollback"),
            std::path::PathBuf::from(p1.hash_str())
        );
        assert_eq!(
            std::fs::read_link(home.join(blaze_paths::home::BINS_PREVIOUS)).expect("previous after rollback"),
            std::path::PathBuf::from(p2.hash_str())
        );
    }

    #[test]
    fn list_retained_hashes_keeps_current_previous_and_last_k() {
        let base = blaze_core::temp::TempDir::for_test("blaze-bin-shelf-retain-");
        let home = base.join("home");
        let stage = base.join("stage");
        std::fs::create_dir_all(&home).expect("mkdir home");
        std::fs::create_dir_all(&stage).expect("mkdir stage");

        // Promote 8 distinct snapshots spaced in time so mtime ordering is strict.
        let mut hashes: std::vec::Vec<std::string::String> = std::vec::Vec::new();
        for i in 0..8u8 {
            let bin = write_bin(&stage, &std::format!("blaze-{i}"), &std::format!("blaze-version-{i}").into_bytes());
            let out = promote_snapshot(&home, &bin, None, None).expect("promote");
            hashes.push(std::string::String::from(out.hash_str()));
            if i < 7 {
                std::thread::sleep(Duration::from_millis(15));
            }
        }

        // Point `previous` manually back at oldest snapshot `hashes[0]` while `current` is `hashes[7]`,
        // proving retention keeps `current` + `previous` EVEN WHEN `previous` is outside the top K!
        let bins_dir = bins_dir_of(&home);
        atomic_replace_symlink(&bins_dir, blaze_paths::home::names::BINS_PREVIOUS, &hashes[0])
            .expect("pin old previous");

        let retained = list_retained_hashes(&home, DEFAULT_KEEP_RECENT).expect("list retained");
        // Must retain: hashes[0] (`previous`), plus last 5 = hashes[3..=7] (which includes `current` = hashes[7]).
        assert!(retained.contains(&hashes[0]), "previous rollback target must be retained");
        for h in &hashes[3..8] {
            assert!(retained.contains(h), "recent snapshot {h} must be retained");
        }
        assert!(!retained.contains(&hashes[1]), "evictable old snapshot 1 should not be retained");
        assert!(!retained.contains(&hashes[2]), "evictable old snapshot 2 should not be retained");
        assert_eq!(retained.len(), 6, "previous(1) + last 5 recent (including current) = 6");
    }

    #[test]
    fn resolve_canonical_blaze_pins_current_symlink_and_mutable_copy_to_immutable_cas_hash() {
        let base = blaze_core::temp::TempDir::for_test("blaze-bin-shelf-canon-");
        let home = base.join("home");
        let mutable_dir = base.join("target/release");
        std::fs::create_dir_all(&home).expect("mkdir home");
        std::fs::create_dir_all(&mutable_dir).expect("mkdir target/release");

        let mutable_blaze = write_bin(&mutable_dir, "blaze", b"canonical-blaze-bytes");
        let promoted = promote_snapshot(&home, &mutable_blaze, None, None).expect("promote");
        let expected = std::fs::canonicalize(promoted.snapshot_dir.join(BLAZE_BIN))
            .expect("canonical snapshot blaze");

        let alloc = blaze_own::testing::heap().alloc();
        let home_str = home.to_str().expect("utf8 home");

        // 1. Symlink path (`~/.blaze/bins/current/blaze`) resolves to immutable `~/.blaze/bins/<hash>/blaze`.
        let current_bin = home.join(blaze_paths::home::BINS_CURRENT).join(BLAZE_BIN);
        let from_current = resolve_canonical_blaze(current_bin.to_str().expect("utf8"), home_str, alloc);
        assert_eq!(from_current.0.as_str(), expected.to_str().expect("utf8"));

        // 2. Mutable `target/release/blaze` whose bytes match an active CAS snapshot also resolves
        //    to the immutable `~/.blaze/bins/<hash>/blaze` path!
        let from_mutable = resolve_canonical_blaze(mutable_blaze.to_str().expect("utf8"), home_str, alloc);
        assert_eq!(from_mutable.0.as_str(), expected.to_str().expect("utf8"));
    }
}
