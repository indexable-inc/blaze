//! `blaze sysroot pack` & `blaze sysroot fetch`: streaming `BZEX01` (`BZWC01`-backed) pre-indexed
//! `std`/`bstd` sysroot store bundles + pinned toolchain shelf straight into `~/.blaze/store` and
//! `~/.blaze/toolchain`.
//!
//! Replaces slow `.tar.xz` archives and 5,000-file APFS/ext4 untar storms with ONE content-addressed
//! `BZEX01` wire stream served from plain public R2 (`https://blaze-releases.ix.dev/sysroot/<pin>/sysroot-<target>.bzex01`):
//! The stream decoder authenticates the manifest prefix before dispatching segments.
//! Workers verify each decoded BLPS extent while the driver hashes wire bytes for
//! optional SHA-256 pins. Installation commits only after the exact stream length,
//! pins and every extent have been verified.

use core::fmt;
use core::sync::atomic::{AtomicBool, Ordering};
use core::time::Duration;
use std::io::{Read as _, Write as _};
use std::path::{Path, PathBuf};

use blaze_cas::Key as CasKey;
use blaze_cas::plain::{Lent, LentError, Namespace, seal_segment};
use blaze_cli_spec::blaze_app::BLAZE_APP;
use blaze_core::Driver;
use blaze_core::chan;
use blaze_ids::ContentId;
use blaze_ids::extent::ExtentId;
use blaze_keyed::exec::RecordRef;
use blaze_keyed::kind::{ReservedTag, Tag, TagReach, reach_of};
use blaze_keyed::store::StoreError;
use blaze_own::{Alloc, Heap, SharedAlloc, Vec as OwnVec};
use blaze_remote::store_bundle::{
    BundleDirEntry, EXECUTABLE_PAGE_TAG, StoreBundleError, StoreBundleExpect, StoreBundleHeader, StoreBundleLimits,
    StoreBundleMeta, StoreBundleSummary, StreamBundleDecoder, pack_startup_store_bundle,
    pack_store_bundle, verify_stream_segment,
};
#[cfg(any(feature = "fetch", test))]
use blaze_remote::store_bundle::{
    BundlePrefix, RangePullPlan, bundle_prefix_len, inspect_store_bundle,
    parse_bundle_prefix_checked, plan_missing_segment_ranges, validate_bundle_header,
    verify_and_decode_range_segment,
};
use blaze_sha256::Sha256;
use blaze_toolchain::{ToolchainId, ToolchainView};
use bstd::args::Args;
use bstd::cli::{ParseOutcome, format_help_with_path_into, parse_in};
use bstd::clock::Clock;
use bstd::cx::Cx;
use bstd::entry::Status;
use bstd::env::Env;
use bstd::fs::Fs;
use bstd::host::Host;
use bstd::out::Out;
use bstd::rng::Rng;

use crate::CliError;
use crate::engine_check::global;
use crate::graph::TargetTriple;
use crate::store::plain_place::StoreAlloc;
use crate::store::roots::{RootError, RootName, keep_toolchain};
use crate::store::{HomeRoot, open_for_command};

/// Default public R2 base URL serving `sysroot/<pin>/sysroot-<target>.bzex01` bundles.
pub(crate) const DEFAULT_RELEASES_BASE: &str = "https://blaze-releases.ix.dev";

/// Target uncompressed `BLPS` segment size when packing sysroot records (~2 MiB per segment so
/// streaming download overlaps with multi-core `BZWC01` decode & BLAKE3 verification).
const SYSROOT_SEGMENT_TARGET_BYTES: usize = 2 * 1024 * 1024;

/// Maximum wire bytes accepted by HTTPS streaming (raw limit + framing headroom so valid bundles
/// that pass `--file` never hit HTTP `TooBig`).
#[cfg(feature = "fetch")]
const MAX_BUNDLE_WIRE_BYTES: u64 = StoreBundleLimits::DEFAULT.max_total_raw_bytes + (64 << 20);

/// Streaming file read buffer size (64 KiB).
const FILE_STREAM_CHUNK_BYTES: usize = 64 * 1024;

/// Maximum parallel segment decode/verify workers.
const MAX_DECODE_WORKERS: usize = 8;

/// Initial HTTP `Range: bytes=0-..` probe size for `BZEX01` prefix discovery.
#[cfg(any(feature = "fetch", test))]
const RANGE_PROBE_BYTES: u64 = 64 * 1024;

/// Maximum cached gap bridged when coalescing adjacent missing `BZWC01` segments into one HTTP
/// `Range:` slice (trades up to 64 KiB of cached gap to eliminate an extra WAN round trip).
#[cfg(any(feature = "fetch", test))]
const RANGE_COALESCE_GAP_BYTES: u64 = 64 * 1024;

/// Local CAS membership record domain tying a `BZEX01` segment's canonical extent ID to the
/// local keys & shelf files installed from it (enables HTTP `Range:` partial-segment diffing).
const SEGMENT_MEMBERSHIP_DOMAIN: &str = "blaze sysroot extent membership 1";

/// Local CAS record domain pairing a verified `BZEX01` bundle BLAKE3 digest with its full-stream
/// SHA-256 so repeated `--sha256`/`--digest` runs on an already-
/// installed bundle skip redundant downloads without weakening verification.
const BUNDLE_SHA256_DOMAIN: &str = "blaze sysroot graph sha256 1";

/// Per-chunk network read timeout for streaming HTTPS sysroot fetch.
#[cfg(feature = "fetch")]
const HTTP_CHUNK_TIMEOUT: Duration = Duration::from_secs(60);

/// Total HTTP client idle/connect timeout for streaming HTTPS sysroot fetch.
#[cfg(feature = "fetch")]
const HTTP_CLIENT_TIMEOUT: Duration = Duration::from_secs(60);

/// Bounded wait for a parallel decode worker send/receive step.
const WORKER_RESULT_TIMEOUT: Duration = Duration::from_secs(120);

/// User-Agent sent when streaming public sysroot bundles from R2.
#[cfg(feature = "fetch")]
const SYSROOT_USER_AGENT: &str = "blaze-sysroot-stream/1";

/// Embedded toolchain shelf file envelope inside `BZEX01`: `b"BZSH01" || file_id(32) || bytes`.
const SHELF_RECORD_MAGIC: [u8; 6] = *b"BZSH01";
const SHELF_KEY_DOMAIN: &str = "blaze sysroot shelf file v1";

/// Embedded code-pointer envelope inside `BZEX01`: `b"BZPT01" || ptr_key(32) || target_key(32)`.
const PTR_RECORD_MAGIC: [u8; 6] = *b"BZPT01";
const PTR_KEY_DOMAIN: &str = "blaze sysroot code pointer v1";

// A distinct opaque tag lets us recognize a directory even with damaged magic,
// including in a segment reused by an HTTP range fetch.
pub(crate) const SHARD_DIRECTORY_TAG: Tag = Tag(0x7ffd);
// blaze_cas::plain::extent::EXTENT_TAG is private to CAS. The outer BLPS
// envelope depends on placement and must never be copied into a normal put.
const CAS_EXTENT_TAG: Tag = Tag(0x425a);

/// Why `sysroot_stream.rs` explicitly ignores a non-fatal cleanup or formatting error.
#[derive(Clone, Copy)]
enum SysrootIgnore {
    HelpFormat,
    CleanupPartFile,
    #[cfg(feature = "fetch")]
    ProgressLine,
    CancelWakeup,
    #[cfg(unix)]
    SymlinkExists,
    SupersededPumpError,
}

impl bstd::error::Why for SysrootIgnore {
    fn id(self) -> &'static str {
        match self {
            SysrootIgnore::HelpFormat => "formatting `blaze sysroot --help` into an in-memory string cannot fail",
            SysrootIgnore::CleanupPartFile => "best-effort removal of a temporary `.part` file after a write error",
            #[cfg(feature = "fetch")]
            SysrootIgnore::ProgressLine => "progress lines on stderr are informational and must not abort a verified fetch",
            SysrootIgnore::CancelWakeup => "worker channel already closed after an earlier decode failure",
            #[cfg(unix)]
            SysrootIgnore::SymlinkExists => "v2/toolchain compatibility symlink already exists",
            SysrootIgnore::SupersededPumpError => {
                "superseded-pump-error: worker timeout or decode failure already diagnosed the streaming abort, superseding the pump's secondary error"
            }
        }
    }
}

/// Typed refusal for `blaze sysroot pack` and `blaze sysroot fetch`.
#[derive(Debug)]
pub enum SysrootError {
    NoToolchainRecords { root: RootName, target: &'static str },
    EmptyBundle,
    WalkStore { root: RootName, why: LentError },
    WalkMissing { root: RootName, key: CasKey },
    WalkNotIndexed { root: RootName, key: CasKey },
    GlobalShard(&'static str),
    ReadExtent(blaze_cas::plain::ExtentError),
    ShelfInvalid { digest: [u8; 32], what: &'static str },
    SealSegment(StoreError),
    Bundle(StoreBundleError),
    Sha256Mismatch { expected: [u8; 32], actual: [u8; 32] },
    InvalidReleasesUrl { url: std::string::String },
    #[cfg(feature = "fetch")]
    InvalidFetchUrl { url: std::string::String },
    InvalidHexDigest { flag: &'static str, text: std::string::String },
    Io { action: &'static str, path: std::string::String, why: std::io::Error },
    #[cfg(any(feature = "fetch", test))]
    Http { url: std::string::String, detail: std::string::String },
    #[cfg(feature = "fetch")]
    HttpStatus { url: std::string::String, status: u16 },
    #[cfg(not(feature = "fetch"))]
    FetchFeatureDisabled,
    WorkerWait { what: &'static str, within: Duration },
    StorePut(LentError),
    StoreRoot(RootError),
    StoreCommit(LentError),
}

impl fmt::Display for SysrootError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NoToolchainRecords { root, target } => write!(
                f,
                "no pinned sysroot records under `{}` in ~/.blaze/store; run `blaze warm-toolchain --target {target}` first",
                root.as_str()
            ),
            Self::EmptyBundle => {
                write!(f, "sysroot BZEX01 bundle contains zero segments/records; refusing empty install")
            }
            Self::WalkStore { root, why } => write!(f, "reading sysroot root `{}`: {why}", root.as_str()),
            Self::WalkMissing { root, key } => write!(
                f,
                "sysroot root `{}` references missing record {}",
                root.as_str(),
                blaze_hex::Hex(&key.0.0)
            ),
            Self::WalkNotIndexed { root, key } => write!(
                f,
                "sysroot root `{}` points at non-index record {}",
                root.as_str(),
                blaze_hex::Hex(&key.0.0)
            ),
            Self::GlobalShard(what) => write!(f, "sysroot global shard: {what}"),
            Self::ReadExtent(why) => write!(f, "reading sysroot shard extent: {why}"),
            Self::ShelfInvalid { digest, what } => write!(
                f,
                "sysroot toolchain shelf blob {} invalid: {what}",
                blaze_hex::Hex(digest)
            ),
            Self::SealSegment(err) => write!(f, "sealing sysroot BLPS segment: {err}"),
            Self::Bundle(err) => write!(f, "sysroot BZEX01 bundle: {err}"),
            Self::Sha256Mismatch { expected, actual } => write!(
                f,
                "sysroot BZEX01 SHA-256 mismatch: expected {}, got {}",
                blaze_hex::Hex(expected),
                blaze_hex::Hex(actual)
            ),
            Self::InvalidReleasesUrl { url } => {
                write!(f, "BLAZE_RELEASES={url:?} must start with `https://`")
            }
            #[cfg(feature = "fetch")]
            Self::InvalidFetchUrl { url } => {
                write!(f, "sysroot fetch URL {url:?} must start with `https://`")
            }
            Self::InvalidHexDigest { flag, text } => {
                write!(f, "invalid `{flag}` {text:?}: expected 64 lowercase hexadecimal characters")
            }
            Self::Io { action, path, why } => write!(f, "{action} `{path}`: {why}"),
            #[cfg(any(feature = "fetch", test))]
            Self::Http { url, detail } => write!(f, "streaming sysroot from {url}: {detail}"),
            #[cfg(feature = "fetch")]
            Self::HttpStatus { url, status } => {
                write!(f, "streaming sysroot from {url}: HTTP {status} (expected 200 OK)")
            }
            #[cfg(not(feature = "fetch"))]
            Self::FetchFeatureDisabled => {
                write!(f, "HTTPS sysroot streaming requires blaze built with the `fetch` feature (pass `--file <path>` offline)")
            }
            Self::WorkerWait { what, within } => {
                write!(f, "timed out waiting for {what} after {within:?}")
            }
            Self::StorePut(err) => write!(f, "staging verified sysroot record into ~/.blaze/store: {err}"),
            Self::StoreRoot(err) => write!(f, "pinning sysroot toolchain root in ~/.blaze/store: {err}"),
            Self::StoreCommit(err) => write!(f, "committing verified sysroot generation into ~/.blaze/store: {err}"),
        }
    }
}

impl core::error::Error for SysrootError {}

/// Canonical public R2 URL for the pinned sysroot `BZEX01` bundle.
pub(crate) fn default_sysroot_url(releases_base: &str, toolchain: ToolchainId, target: TargetTriple) -> std::string::String {
    let base = releases_base.trim_end_matches('/');
    let pin = toolchain.hex();
    format!("{base}/sysroot/{}/sysroot-{}.bzex01", pin.as_str(), target.as_str())
}

/// Parses a 64-character lowercase hexadecimal digest into `[u8; 32]`.
pub(crate) fn parse_hex_32(flag: &'static str, text: &str) -> Result<[u8; 32], SysrootError> {
    let bytes = text.as_bytes();
    if bytes.len() != 64 {
        return Err(SysrootError::InvalidHexDigest { flag, text: text.to_owned() });
    }
    let nibble = |b: u8| -> Option<u8> {
        match b {
            b'0'..=b'9' => Some(b - b'0'),
            b'a'..=b'f' => Some(b - b'a' + 10),
            _ => None,
        }
    };
    let mut out = [0u8; 32];
    for (slot, pair) in out.iter_mut().zip(bytes.chunks_exact(2)) {
        let Some(hi) = nibble(pair[0]) else {
            return Err(SysrootError::InvalidHexDigest { flag, text: text.to_owned() });
        };
        let Some(lo) = nibble(pair[1]) else {
            return Err(SysrootError::InvalidHexDigest { flag, text: text.to_owned() });
        };
        *slot = (hi << 4) | lo;
    }
    Ok(out)
}

fn shelf_record_key(file_id: &[u8; 32]) -> ContentId {
    ContentId::of(SHELF_KEY_DOMAIN, file_id)
}

fn pointer_record_key(ptr_key: &[u8; 32]) -> ContentId {
    ContentId::of(PTR_KEY_DOMAIN, ptr_key)
}

fn segment_membership_key(seg_digest: &ExtentId) -> CasKey {
    CasKey(ContentId::of(SEGMENT_MEMBERSHIP_DOMAIN, &seg_digest.0))
}

fn bundle_sha256_key(bundle_digest: &ContentId) -> CasKey {
    CasKey(ContentId::of(BUNDLE_SHA256_DOMAIN, &bundle_digest.0))
}

fn is_segment_membership_record(key: CasKey, tag: Tag, bytes: &[u8]) -> bool {
    if tag != ReservedTag::Drive.tag() || bytes.len() < 44 {
        return false;
    }
    let mut dig = [0u8; 32];
    dig.copy_from_slice(&bytes[0..32]);
    key == segment_membership_key(&ExtentId(dig))
}

fn is_bundle_sha256_record(key: CasKey, tag: Tag, bytes: &[u8]) -> bool {
    if tag != ReservedTag::Drive.tag() || bytes.len() != 64 {
        return false;
    }
    let mut dig = [0u8; 32];
    dig.copy_from_slice(&bytes[0..32]);
    key == bundle_sha256_key(&ContentId(dig))
}

fn encode_segment_membership(
    seg_digest: ExtentId,
    cas_keys: &[CasKey],
    pointers: &[(CasKey, CasKey)],
    shelf_ids: &[[u8; 32]],
) -> std::vec::Vec<u8> {
    let total_bytes = 44 + cas_keys.len() * 32 + pointers.len() * 64 + shelf_ids.len() * 32;
    let mut buf = std::vec::Vec::with_capacity(total_bytes);
    buf.extend_from_slice(&seg_digest.0);
    buf.extend_from_slice(&(cas_keys.len() as u32).to_le_bytes());
    buf.extend_from_slice(&(pointers.len() as u32).to_le_bytes());
    buf.extend_from_slice(&(shelf_ids.len() as u32).to_le_bytes());
    for k in cas_keys {
        buf.extend_from_slice(&k.0.0);
    }
    for (ptr_key, tgt_key) in pointers {
        buf.extend_from_slice(&ptr_key.0.0);
        buf.extend_from_slice(&tgt_key.0.0);
    }
    for id in shelf_ids {
        buf.extend_from_slice(id);
    }
    buf
}

#[cfg(any(feature = "fetch", test))]
fn decode_segment_membership(
    seg_digest: &ExtentId,
    bytes: &[u8],
) -> Option<(std::vec::Vec<CasKey>, std::vec::Vec<(CasKey, CasKey)>, std::vec::Vec<[u8; 32]>)> {
    if bytes.len() < 44 || bytes[0..32] != seg_digest.0 {
        return None;
    }
    let cas_count = u32::from_le_bytes([bytes[32], bytes[33], bytes[34], bytes[35]]) as usize;
    let ptr_count = u32::from_le_bytes([bytes[36], bytes[37], bytes[38], bytes[39]]) as usize;
    let shelf_count = u32::from_le_bytes([bytes[40], bytes[41], bytes[42], bytes[43]]) as usize;
    if cas_count == 0 && ptr_count == 0 && shelf_count == 0 {
        return None;
    }
    let expected_len = cas_count
        .checked_mul(32)?
        .checked_add(ptr_count.checked_mul(64)?)?
        .checked_add(shelf_count.checked_mul(32)?)?
        .checked_add(44)?;
    if bytes.len() != expected_len {
        return None;
    }
    let mut cas_keys = std::vec::Vec::with_capacity(cas_count);
    let mut cursor = 44usize;
    for _ in 0..cas_count {
        cas_keys.push(key_of(&bytes[cursor..cursor + 32]));
        cursor += 32;
    }
    let mut pointers = std::vec::Vec::with_capacity(ptr_count);
    for _ in 0..ptr_count {
        let ptr_key = key_of(&bytes[cursor..cursor + 32]);
        let tgt_key = key_of(&bytes[cursor + 32..cursor + 64]);
        pointers.push((ptr_key, tgt_key));
        cursor += 64;
    }
    let mut shelf_ids = std::vec::Vec::with_capacity(shelf_count);
    for _ in 0..shelf_count {
        let mut id = [0u8; 32];
        id.copy_from_slice(&bytes[cursor..cursor + 32]);
        shelf_ids.push(id);
        cursor += 32;
    }
    Some((cas_keys, pointers, shelf_ids))
}

fn shelf_file_verified_on_disk(dir: &Path, toolchain: ToolchainId, file_id: &[u8; 32]) -> bool {
    let name = format!("{}", blaze_hex::Hex(file_id));
    let path = dir.join(name);
    let Ok(bytes) = std::fs::read(&path) else {
        return false;
    };
    if *file_id == toolchain.0 {
        ToolchainView::open(&bytes, toolchain).is_ok()
    } else {
        blaze_toolchain::shelf::pack_digest(&bytes) == Some(*file_id)
    }
}

/// Checks whether a `BZEX01` segment (identified by its canonical extent ID) is
/// completely live in `lent` (and `shelf_dir` for any embedded shelf files), returning the keys
/// that must be pinned under `tool.<toolchain>` when skipping its download via HTTP `Range:`.
#[cfg(any(feature = "fetch", test))]
fn local_segment_cached_keys<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    toolchain: ToolchainId,
    seg_digest: &ExtentId,
    shelf_dir: Option<&Path>,
) -> Result<Option<std::vec::Vec<CasKey>>, SysrootError> {
    let root = RootName::toolchain(toolchain);
    let read_error = |why| SysrootError::WalkStore { root, why };
    let receipt_key = segment_membership_key(seg_digest);
    let Some(rec) = lent.get(&receipt_key).map_err(read_error)? else {
        return Ok(None);
    };
    if rec.tag != ReservedTag::Drive.tag() {
        return Err(SysrootError::GlobalShard("wrong segment receipt tag"));
    }
    let (mut cas_keys, pointers, shelf_ids) = decode_segment_membership(seg_digest, rec.bytes)
        .ok_or(SysrootError::GlobalShard("malformed segment receipt"))?;
    for key in &cas_keys {
        if lent.tag_of(key).map_err(read_error)?.is_none() {
            return Err(SysrootError::WalkMissing { root, key: *key });
        }
    }
    for (ptr_key, tgt_key) in &pointers {
        let pointed = lent.pointed(ReservedTag::Code.tag(), ptr_key).map_err(read_error)?;
        // A subsequent install can legitimately retarget a mutable code pointer.
        if pointed != Some(*tgt_key) {
            return Ok(None);
        }
        cas_keys.push(*ptr_key);
        cas_keys.push(*tgt_key);
    }
    if let Some(dir) = shelf_dir {
        for file_id in &shelf_ids {
            if !shelf_file_verified_on_disk(dir, toolchain, file_id) {
                return Ok(None);
            }
        }
    }
    cas_keys.push(receipt_key);
    Ok(Some(cas_keys))
}

#[cfg(any(feature = "fetch", test))]
fn bundle_verified_receipt_matches<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    toolchain: ToolchainId,
    bundle_digest: &ContentId,
    want_sha256: [u8; 32],
) -> Result<bool, SysrootError> {
    let key = bundle_sha256_key(bundle_digest);
    let root = RootName::toolchain(toolchain);
    match lent.get(&key).map_err(|why| SysrootError::WalkStore { root, why })? {
        Some(rec) => {
            if rec.tag != ReservedTag::Drive.tag()
                || rec.bytes.len() != 64
                || rec.bytes[0..32] != bundle_digest.0
            {
                return Err(SysrootError::GlobalShard("malformed bundle SHA-256 receipt"));
            }
            Ok(rec.bytes[32..64] == want_sha256)
        }
        None => Ok(false),
    }
}

#[cfg(any(feature = "fetch", test))]
fn store_has_existing_segments<D: Driver>(lent: &Lent<D, StoreAlloc>) -> bool {
    lent.total_bytes() > 0 || lent.generation() > 0 || !lent.roots().is_empty()
}

fn key_of(slice: &[u8]) -> CasKey {
    let mut arr = [0u8; 32];
    arr.copy_from_slice(slice);
    CasKey(ContentId(arr))
}

/// Symlink-safe atomic file writer: creates a unique sibling temporary file using `O_CREAT | O_EXCL`
/// (`create_new(true)` so pre-existing symlinks in shared directories are never followed), syncs,
/// and renames atomically into `dst`.
fn write_atomic_exclusive(dst: &Path, bytes: &[u8]) -> Result<(), SysrootError> {
    if let Some(parent) = dst.parent().filter(|p| !p.as_os_str().is_empty()) {
        std::fs::create_dir_all(parent).map_err(|why| SysrootError::Io {
            action: "creating directory",
            path: parent.display().to_string(),
            why,
        })?;
    }
    let pid = std::process::id();
    let mut created: Option<(PathBuf, std::fs::File)> = None;
    for attempt in 0u32..32 {
        let mut part_os = dst.as_os_str().to_os_string();
        part_os.push(format!(".{pid}.{attempt}.part"));
        let candidate = PathBuf::from(part_os);
        match std::fs::OpenOptions::new().write(true).create_new(true).open(&candidate) {
            Ok(file) => {
                created = Some((candidate, file));
                break;
            }
            Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(why) => {
                return Err(SysrootError::Io {
                    action: "creating temporary file",
                    path: candidate.display().to_string(),
                    why,
                });
            }
        }
    }
    let Some((part_path, mut file)) = created else {
        return Err(SysrootError::Io {
            action: "creating unique temporary file",
            path: dst.display().to_string(),
            why: std::io::Error::new(std::io::ErrorKind::AlreadyExists, "exhausted temp attempts"),
        });
    };
    let write_res = (|| -> Result<(), std::io::Error> {
        file.write_all(bytes)?;
        file.sync_all()?;
        Ok(())
    })();
    drop(file);
    if let Err(why) = write_res {
        if let Err(rm_err) = std::fs::remove_file(&part_path) {
            bstd::error::ignored(rm_err, SysrootIgnore::CleanupPartFile);
        }
        return Err(SysrootError::Io {
            action: "writing temporary file",
            path: part_path.display().to_string(),
            why,
        });
    }
    std::fs::rename(&part_path, dst).map_err(|why| {
        if let Err(rm_err) = std::fs::remove_file(&part_path) {
            bstd::error::ignored(rm_err, SysrootIgnore::CleanupPartFile);
        }
        SysrootError::Io {
            action: "renaming file into place",
            path: dst.display().to_string(),
            why,
        }
    })
}

/// Owned verified record extracted from one decoded `BZWC01` segment so worker threads can verify in
/// parallel and hand verified payloads back to the single atomic store commit.
struct VerifiedRecord {
    key: ContentId,
    tag: Tag,
    payload: std::vec::Vec<u8>,
}

struct VerifiedSegmentBatch {
    index: u32,
    extent: ExtentId,
    records: std::vec::Vec<VerifiedRecord>,
}

/// Result summary returned by [`pack_sysroot_from_lent`].
#[derive(Clone, Copy, Debug)]
pub(crate) struct PackReport {
    pub summary: StoreBundleSummary,
    pub record_count: usize,
    pub shelf_files: usize,
}

/// Result summary returned by [`fetch_sysroot_file_into_lent`] / [`fetch_sysroot_https_into_lent`].
#[derive(Clone, Copy, Debug)]
pub(crate) struct FetchReport {
    imported_shards: Option<ContentId>,
    pub header: StoreBundleHeader,
    pub records_installed: usize,
    pub shelf_files_installed: usize,
    pub wire_bytes: u64,
    pub bytes_saved_via_range: u64,
    pub segments_fetched: u32,
    pub segments_cached: u32,
}

/// Walks every record reachable from `tool.<toolchain>` in `lent` (deduplicated, preserving code
/// pointers via `BZPT01`), optionally embeds the verified pinned toolchain shelf (`BZSH01`) from
/// `shelf_dir`, partitions into ~2 MiB canonical `BLPS` segments, packs into one deterministic
/// `BZEX01` bundle, and atomically writes `out_path`.
pub(crate) fn pack_sysroot_from_lent<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    toolchain: ToolchainId,
    target: TargetTriple,
    cfg: &str,
    shelf_dir: Option<&Path>,
    out_path: &Path,
    alloc: Alloc<'static>,
) -> Result<PackReport, SysrootError> {
    let root = RootName::toolchain(toolchain);
    let Some(at) = lent.root_named(root.as_str()) else {
        return Err(SysrootError::NoToolchainRecords { root, target: target.as_str() });
    };
    let Some(indexes) = lent.get(&at).map_err(|why| SysrootError::WalkStore { root, why })? else {
        return Err(SysrootError::WalkMissing { root, key: at });
    };
    if reach_of(indexes.tag) != TagReach::Indexes || !indexes.bytes.len().is_multiple_of(32) {
        return Err(SysrootError::WalkNotIndexed { root, key: at });
    }

    let mut owned_envelopes: std::vec::Vec<(RecordRef, std::vec::Vec<u8>)> = std::vec::Vec::new();
    let mut borrowed_records: std::vec::Vec<(RecordRef, &[u8])> = std::vec::Vec::new();

    let mut indexed_keys = std::vec::Vec::new();
    let mut has_shard_pins = false;
    for index in indexes.bytes.chunks_exact(32).map(key_of) {
        let Some(keys) = lent.get(&index).map_err(|why| SysrootError::WalkStore { root, why })? else {
            return Err(SysrootError::WalkMissing { root, key: index });
        };
        if reach_of(keys.tag) != TagReach::IndexKeys || !keys.bytes.len().is_multiple_of(32) {
            return Err(SysrootError::WalkNotIndexed { root, key: index });
        }
        for key in keys.bytes.chunks_exact(32).map(key_of) {
            // Select by the index, even for a damaged record whose payload
            // no longer identifies it as a shard. Export validates active slots.
            indexed_keys.push(key);
            match lent.get(&key) {
                Ok(Some(record)) => {
                    if record.tag == CAS_EXTENT_TAG {
                        let extent = lent.get_extent(key).map_err(SysrootError::ReadExtent)?
                            .ok_or(SysrootError::WalkMissing { root, key })?;
                        if !global::is_shard_extent(extent.spec) || !extent.verify_bytes() {
                            return Err(SysrootError::GlobalShard("unsupported or corrupt toolchain extent"));
                        }
                        has_shard_pins = true;
                        continue;
                    }
                    if record.tag == ReservedTag::Drive.tag()
                        && global::is_head_shard(record.bytes).map_err(SysrootError::GlobalShard)?
                    {
                        has_shard_pins = true;
                        continue;
                    }
                    if record.tag == SHARD_DIRECTORY_TAG || global::is_directory(record.bytes) {
                        // Historical imports remain pinned but must still have a valid envelope.
                        validate_directory(key.0, record.tag, record.bytes)?;
                        has_shard_pins = true;
                        continue;
                    }
                    if record.tag == ReservedTag::Pointer.tag()
                        || is_segment_membership_record(key, record.tag, record.bytes)
                        || is_bundle_sha256_record(key, record.tag, record.bytes)
                    {
                        continue;
                    }
                    borrowed_records.push((RecordRef { key: key.0, tag: record.tag }, record.bytes));
                }
                Ok(None) => return Err(SysrootError::WalkMissing { root, key }),
                Err(LentError::PointerTag { .. }) => {
                    match lent.pointed(ReservedTag::Code.tag(), &key) {
                        Ok(Some(target_key)) => {
                            let Some(record) = lent
                                .get(&target_key)
                                .map_err(|why| SysrootError::WalkStore { root, why })?
                            else {
                                return Err(SysrootError::WalkMissing { root, key: target_key });
                            };
                            if record.tag != ReservedTag::Pointer.tag() {
                                borrowed_records.push((
                                    RecordRef { key: target_key.0, tag: record.tag },
                                    record.bytes,
                                ));
                            }
                            let mut env = std::vec::Vec::with_capacity(6 + 32 + 32);
                            env.extend_from_slice(&PTR_RECORD_MAGIC);
                            env.extend_from_slice(&key.0.0);
                            env.extend_from_slice(&target_key.0.0);
                            owned_envelopes.push((
                                RecordRef {
                                    key: pointer_record_key(&key.0.0),
                                    tag: ReservedTag::Drive.tag(),
                                },
                                env,
                            ));
                        }
                        Ok(None) => return Err(SysrootError::WalkMissing { root, key }),
                        Err(why) => return Err(SysrootError::WalkStore { root, why }),
                    }
                }
                Err(why) => return Err(SysrootError::WalkStore { root, why }),
            }
        }
    }

    // Intersect the current directory with this toolchain's pins. Neither older
    // retained generations nor another toolchain's records belong in the bundle.
    indexed_keys.sort_unstable();
    indexed_keys.dedup();
    let (shards, directory) = global::export_toolchain(lent, &indexed_keys).map_err(SysrootError::GlobalShard)?;
    if has_shard_pins && directory.is_empty() {
        return Err(SysrootError::GlobalShard("no active directory for pinned toolchain shards"));
    }
    if !directory.is_empty() {
        owned_envelopes.push((
            RecordRef { key: global::transport_key(&directory), tag: SHARD_DIRECTORY_TAG },
            directory,
        ));
    }
    for (key, bytes) in shards {
        borrowed_records.push((RecordRef { key, tag: ReservedTag::Drive.tag() }, bytes));
    }

    // Embed the pinned toolchain shelf (manifest + referenced source pack blobs) when present on
    // disk so brand-new installs work 100% offline with zero tar/xz and zero loose `.rs` files.
    let mut shelf_files = 0usize;
    if let Some(dir) = shelf_dir {
        let pin_hex = toolchain.hex();
        let manifest_path = dir.join(pin_hex.as_str());
        if manifest_path.is_file() {
            let manifest_bytes = std::fs::read(&manifest_path).map_err(|why| SysrootError::Io {
                action: "reading pinned toolchain manifest",
                path: manifest_path.display().to_string(),
                why,
            })?;
            let view = ToolchainView::open(&manifest_bytes, toolchain).map_err(|_| {
                SysrootError::ShelfInvalid {
                    digest: toolchain.0,
                    what: "manifest failed ToolchainView::open",
                }
            })?;
            let mut pack_ids: std::vec::Vec<[u8; 32]> = view.crates().map(|c| c.pack).collect();
            pack_ids.sort_unstable();
            pack_ids.dedup();

            let mut manifest_env = std::vec::Vec::with_capacity(6 + 32 + manifest_bytes.len());
            manifest_env.extend_from_slice(&SHELF_RECORD_MAGIC);
            manifest_env.extend_from_slice(&toolchain.0);
            manifest_env.extend_from_slice(&manifest_bytes);
            owned_envelopes.push((
                RecordRef { key: shelf_record_key(&toolchain.0), tag: ReservedTag::Drive.tag() },
                manifest_env,
            ));
            shelf_files += 1;

            for pack_id in pack_ids {
                let pack_hex = format!("{}", blaze_hex::Hex(&pack_id));
                let pack_path = dir.join(&pack_hex);
                let pack_bytes = std::fs::read(&pack_path).map_err(|why| SysrootError::Io {
                    action: "reading pinned toolchain shelf pack",
                    path: pack_path.display().to_string(),
                    why,
                })?;
                if blaze_toolchain::shelf::pack_digest(&pack_bytes) != Some(pack_id) {
                    return Err(SysrootError::ShelfInvalid {
                        digest: pack_id,
                        what: "shelf pack BLAKE3 footer disagrees with manifest digest",
                    });
                }
                let mut pack_env = std::vec::Vec::with_capacity(6 + 32 + pack_bytes.len());
                pack_env.extend_from_slice(&SHELF_RECORD_MAGIC);
                pack_env.extend_from_slice(&pack_id);
                pack_env.extend_from_slice(&pack_bytes);
                owned_envelopes.push((
                    RecordRef { key: shelf_record_key(&pack_id), tag: ReservedTag::Drive.tag() },
                    pack_env,
                ));
                shelf_files += 1;
            }
        }
    }

    let mut raw_records: std::vec::Vec<(RecordRef, &[u8])> =
        std::vec::Vec::with_capacity(borrowed_records.len() + owned_envelopes.len());
    raw_records.extend_from_slice(&borrowed_records);
    for (rec_ref, bytes) in &owned_envelopes {
        raw_records.push((*rec_ref, bytes.as_slice()));
    }

    // Canonical ascending key order + deduplication (Rule 25: deterministic output).
    raw_records.sort_by_key(|(r, _)| r.key);
    for ((a, left), (b, right)) in raw_records.iter().zip(raw_records.iter().skip(1)) {
        if a.key == b.key && (a.tag != b.tag || left != right) {
            return Err(SysrootError::GlobalShard("conflicting records under a single bundle key"));
        }
    }
    raw_records.dedup_by_key(|(r, _)| r.key);
    if raw_records.is_empty() {
        return Err(SysrootError::NoToolchainRecords { root, target: target.as_str() });
    }

    // The shelf manifest identifies the source packs. Keep it and executable pages ahead
    // of cold records, preserving key order (big-endian page numbers) within each group.
    let manifest_key = shelf_record_key(&toolchain.0);
    let startup = |record: &RecordRef| {
        (shelf_files != 0 && record.key == manifest_key)
            || record.tag == EXECUTABLE_PAGE_TAG
    };
    raw_records.sort_by_key(|(record, _)| !startup(record));
    let startup_end = raw_records.partition_point(|(record, _)| startup(record));
    let mut startup_segments = 0u32;

    // Partition into ~2 MiB canonical `BLPS` segments so streaming consumers decode & verify
    // segments in parallel across cores as soon as each segment arrives.
    let mut segments_owned: std::vec::Vec<std::vec::Vec<u8, Alloc<'static>>> = std::vec::Vec::new();
    let mut start = 0usize;
    while start < raw_records.len() {
        let mut end = start;
        let mut bytes_acc = 0usize;
        let limit = if start < startup_end { startup_end } else { raw_records.len() };
        while end < limit {
            let rec_size = raw_records[end].1.len().saturating_add(64);
            if end > start && bytes_acc.saturating_add(rec_size) > SYSROOT_SEGMENT_TARGET_BYTES {
                break;
            }
            bytes_acc = bytes_acc.saturating_add(rec_size);
            end += 1;
        }
        let mut seg_bytes = std::vec::Vec::new_in(alloc);
        seal_segment(Namespace::PUBLIC, &raw_records[start..end], &mut seg_bytes)
            .map_err(SysrootError::SealSegment)?;
        segments_owned.push(seg_bytes);
        if end == startup_end {
            startup_segments = u32::try_from(segments_owned.len()).map_err(|_| {
                SysrootError::Bundle(StoreBundleError::TooLarge {
                    what: "startup segment count",
                    len: segments_owned.len() as u64,
                    most: u64::from(u32::MAX),
                })
            })?;
        }
        start = end;
    }

    let seg_slices: std::vec::Vec<&[u8]> = segments_owned.iter().map(|s| s.as_slice()).collect();
    let pin_hex = toolchain.hex();
    let meta = StoreBundleMeta {
        namespace: Namespace::PUBLIC,
        toolchain: pin_hex.as_str(),
        target: target.as_str(),
        cfg,
    };
    let mut bundle_bytes = OwnVec::new_in(alloc);
    let summary = if startup_segments == 0 {
        pack_store_bundle(meta, &seg_slices, &mut bundle_bytes, alloc)
    } else {
        pack_startup_store_bundle(meta, &seg_slices, startup_segments, &mut bundle_bytes, alloc)
    }
    .map_err(SysrootError::Bundle)?;
    if summary.total_raw_bytes > StoreBundleLimits::DEFAULT.max_total_raw_bytes {
        return Err(SysrootError::Bundle(StoreBundleError::TooLarge {
            what: "bundle total raw bytes",
            len: summary.total_raw_bytes,
            most: StoreBundleLimits::DEFAULT.max_total_raw_bytes,
        }));
    }

    write_atomic_exclusive(out_path, bundle_bytes.as_slice())?;
    Ok(PackReport { summary, record_count: raw_records.len(), shelf_files })
}

/// Drives a streaming byte source through [`StreamBundleDecoder`] with parallel multi-core
/// `BZWC01` segment decoding, `BLPS` BLAKE3 verification, and optional streaming SHA-256
/// authentication, returning verified segments ONLY AFTER every check passes.
fn stream_decode_parallel<F>(
    expected: StoreBundleExpect<'_>,
    expected_sha256: Option<[u8; 32]>,
    workers: usize,
    shared: SharedAlloc<'static>,
    mut pump_source: F,
) -> Result<(StoreBundleHeader, u64, [u8; 32], std::vec::Vec<VerifiedSegmentBatch>), SysrootError>
where
    F: FnMut(
        &mut StreamBundleDecoder<SharedAlloc<'static>>,
        &mut Sha256,
        &mut dyn FnMut(BundleDirEntry, OwnVec<u8, SharedAlloc<'static>>) -> Result<(), &'static str>,
    ) -> Result<(), SysrootError>,
{
    let worker_count = workers.clamp(1, MAX_DECODE_WORKERS);
    let mut decoder = StreamBundleDecoder::new_checked(Some(expected), StoreBundleLimits::DEFAULT, shared)
        .map_err(SysrootError::Bundle)?;
    let mut sha256 = Sha256::new();

    let (work_tx, work_rx) = chan::bounded::<(BundleDirEntry, OwnVec<u8, SharedAlloc<'static>>)>(worker_count * 2);
    let (done_tx, done_rx) = chan::unbounded::<Result<VerifiedSegmentBatch, StoreBundleError>>();
    let abort = AtomicBool::new(false);

    std::thread::scope(|scope| {
        for _ in 0..worker_count {
            let rx = work_rx.clone();
            let tx = done_tx.clone();
            let abort_ref = &abort;
            scope.spawn(move || {
                while let Ok((meta, wire)) = rx.recv() {
                    if abort_ref.load(Ordering::Acquire) {
                        continue;
                    }
                    let result = verify_stream_segment(wire.as_slice(), meta, shared).map(|verified| {
                        let mut records = std::vec::Vec::with_capacity(verified.len());
                        for (key, tag, payload) in verified.iter() {
                            records.push(VerifiedRecord { key, tag, payload: payload.to_vec() });
                        }
                        VerifiedSegmentBatch { index: meta.index, extent: meta.extent.id, records }
                    });
                    if result.is_err() {
                        abort_ref.store(true, Ordering::Release);
                    }
                    if let Err(send_err) = tx.send(result) {
                        bstd::error::ignored(send_err, SysrootIgnore::CancelWakeup);
                        break;
                    }
                }
            });
        }
        drop(work_rx);
        drop(done_tx);

        let mut dispatched: usize = 0;
        let mut received: usize = 0;
        let mut batches = std::vec::Vec::new();
        let mut first_worker_err: Option<StoreBundleError> = None;
        let mut send_timed_out = false;

        let mut send_fn = |meta: BundleDirEntry, wire: OwnVec<u8, SharedAlloc<'static>>| -> Result<(), &'static str> {
            // Drain ready worker results incrementally to avoid unbounded queue growth.
            while let Ok(item) = done_rx.try_recv() {
                received = received.saturating_add(1);
                match item {
                    Ok(batch) => batches.push(batch),
                    Err(err) => {
                        if first_worker_err.is_none() {
                            first_worker_err = Some(err);
                        }
                    }
                }
            }
            if abort.load(Ordering::Acquire) || first_worker_err.is_some() {
                return Err("segment verification aborted");
            }
            match work_tx.send_timeout((meta, wire), WORKER_RESULT_TIMEOUT) {
                Ok(()) => {
                    dispatched = dispatched.saturating_add(1);
                    Ok(())
                }
                Err(chan::SendTimeoutError::Timeout(_)) => {
                    send_timed_out = true;
                    abort.store(true, Ordering::Release);
                    Err("sysroot segment verification worker queue timed out")
                }
                Err(chan::SendTimeoutError::Disconnected(_)) => Err("decode worker channel closed"),
            }
        };

        let pump_res = pump_source(&mut decoder, &mut sha256, &mut send_fn);
        drop(send_fn);
        drop(work_tx);

        while received < dispatched {
            match done_rx.recv_timeout_named("sysroot segment verification worker", WORKER_RESULT_TIMEOUT) {
                Ok(Ok(batch)) => {
                    received = received.saturating_add(1);
                    batches.push(batch);
                }
                Ok(Err(err)) => {
                    received = received.saturating_add(1);
                    if first_worker_err.is_none() {
                        first_worker_err = Some(err);
                    }
                }
                Err(chan::RecvTimeoutError::Timeout) => {
                    abort.store(true, Ordering::Release);
                    match pump_res {
                        Ok(()) => {}
                        Err(pump_err) => {
                            bstd::error::ignored(pump_err, SysrootIgnore::SupersededPumpError);
                        }
                    }
                    return Err(SysrootError::WorkerWait {
                        what: "sysroot segment verification worker",
                        within: WORKER_RESULT_TIMEOUT,
                    });
                }
                Err(chan::RecvTimeoutError::Disconnected) => break,
            }
        }

        if send_timed_out {
            match pump_res {
                Ok(()) => {}
                Err(pump_err) => {
                    bstd::error::ignored(pump_err, SysrootIgnore::SupersededPumpError);
                }
            }
            return Err(SysrootError::WorkerWait {
                what: "sysroot segment verification worker queue",
                within: WORKER_RESULT_TIMEOUT,
            });
        }
        if let Some(err) = first_worker_err {
            match pump_res {
                Ok(()) => {}
                Err(pump_err) => {
                    bstd::error::ignored(pump_err, SysrootIgnore::SupersededPumpError);
                }
            }
            return Err(SysrootError::Bundle(err));
        }
        pump_res?;

        let wire_bytes = decoder.bytes_fed();
        let header = decoder.finish().map_err(SysrootError::Bundle)?;
        let actual_sha = sha256.finish();
        if let Some(want_sha) = expected_sha256
            && actual_sha != want_sha
        {
            return Err(SysrootError::Sha256Mismatch { expected: want_sha, actual: actual_sha });
        }
        if header.segment_count == 0 {
            return Err(SysrootError::EmptyBundle);
        }
        if batches.len() != header.segment_count as usize {
            return Err(SysrootError::Bundle(StoreBundleError::Malformed {
                what: "verified segment count disagrees with bundle header",
                at: wire_bytes,
            }));
        }
        batches.sort_unstable_by_key(|b| b.index);
        Ok((header, wire_bytes, actual_sha, batches))
    })
}

/// Decodes and verifies a list of range-fetched `(BundleDirEntry, wire_bytes)` segments in
/// parallel across worker threads using [`verify_and_decode_range_segment`].
///
/// Rejects the entire pull if ANY segment fails BLAKE3 digest or structural verification before
/// returning any records to the store commit step (Rule 74).
#[cfg(any(feature = "fetch", test))]
fn verify_range_segments_parallel(
    items: std::vec::Vec<(BundleDirEntry, std::vec::Vec<u8>)>,
    workers: usize,
    shared: SharedAlloc<'static>,
) -> Result<std::vec::Vec<VerifiedSegmentBatch>, SysrootError> {
    if items.is_empty() {
        return Ok(std::vec::Vec::new());
    }
    let worker_count = workers.clamp(1, MAX_DECODE_WORKERS).min(items.len());
    let total = items.len();
    let (work_tx, work_rx) = chan::bounded::<(BundleDirEntry, std::vec::Vec<u8>)>(worker_count * 2);
    let (done_tx, done_rx) = chan::unbounded::<Result<VerifiedSegmentBatch, StoreBundleError>>();
    let abort = AtomicBool::new(false);

    std::thread::scope(|scope| {
        for _ in 0..worker_count {
            let rx = work_rx.clone();
            let tx = done_tx.clone();
            let abort_ref = &abort;
            scope.spawn(move || {
                while let Ok((entry, wire)) = rx.recv() {
                    if abort_ref.load(Ordering::Acquire) {
                        continue;
                    }
                    let result =
                        verify_and_decode_range_segment(entry, &wire, StoreBundleLimits::DEFAULT, shared).map(
                            |verified| {
                                let mut records = std::vec::Vec::with_capacity(verified.len());
                                for (key, tag, payload) in verified.iter() {
                                    records.push(VerifiedRecord { key, tag, payload: payload.to_vec() });
                                }
                                VerifiedSegmentBatch { index: entry.index, extent: entry.extent.id, records }
                            },
                        );
                    if result.is_err() {
                        abort_ref.store(true, Ordering::Release);
                    }
                    if let Err(send_err) = tx.send(result) {
                        bstd::error::ignored(send_err, SysrootIgnore::CancelWakeup);
                        break;
                    }
                }
            });
        }
        drop(work_rx);
        drop(done_tx);

        let mut dispatched = 0usize;
        let mut received = 0usize;
        let mut batches = std::vec::Vec::with_capacity(total);
        let mut first_err: Option<StoreBundleError> = None;

        for item in items {
            while let Ok(done) = done_rx.try_recv() {
                received = received.saturating_add(1);
                match done {
                    Ok(batch) => batches.push(batch),
                    Err(err) => {
                        if first_err.is_none() {
                            first_err = Some(err);
                        }
                    }
                }
            }
            if abort.load(Ordering::Acquire) || first_err.is_some() {
                break;
            }
            match work_tx.send_timeout(item, WORKER_RESULT_TIMEOUT) {
                Ok(()) => dispatched = dispatched.saturating_add(1),
                Err(chan::SendTimeoutError::Timeout(_)) => {
                    abort.store(true, Ordering::Release);
                    return Err(SysrootError::WorkerWait {
                        what: "sysroot range segment verification worker queue",
                        within: WORKER_RESULT_TIMEOUT,
                    });
                }
                Err(chan::SendTimeoutError::Disconnected(_)) => break,
            }
        }
        drop(work_tx);

        while received < dispatched {
            match done_rx.recv_timeout_named("sysroot range segment verification worker", WORKER_RESULT_TIMEOUT) {
                Ok(Ok(batch)) => {
                    received = received.saturating_add(1);
                    batches.push(batch);
                }
                Ok(Err(err)) => {
                    received = received.saturating_add(1);
                    if first_err.is_none() {
                        first_err = Some(err);
                    }
                }
                Err(chan::RecvTimeoutError::Timeout) => {
                    abort.store(true, Ordering::Release);
                    return Err(SysrootError::WorkerWait {
                        what: "sysroot range segment verification worker",
                        within: WORKER_RESULT_TIMEOUT,
                    });
                }
                Err(chan::RecvTimeoutError::Disconnected) => break,
            }
        }

        if let Some(err) = first_err {
            return Err(SysrootError::Bundle(err));
        }
        if batches.len() != total {
            return Err(SysrootError::Bundle(StoreBundleError::Malformed {
                what: "verified range segment count disagrees with missing plan",
                at: total as u64,
            }));
        }
        batches.sort_unstable_by_key(|b| b.index);
        Ok(batches)
    })
}

/// Metadata passed to [`commit_verified_sysroot`] summarizing transfer accounting and cached keys.
struct CommitSummary<'a> {
    header: StoreBundleHeader,
    wire_bytes: u64,
    bytes_saved_via_range: u64,
    segments_fetched: u32,
    segments_cached: u32,
    verified_bundle_receipt: Option<[u8; 32]>,
    cached_pin_keys: &'a [CasKey],
}

fn validate_directory(key: ContentId, tag: Tag, bytes: &[u8]) -> Result<(), SysrootError> {
    if tag != SHARD_DIRECTORY_TAG || !global::is_directory(bytes) || key != global::transport_key(bytes) {
        return Err(SysrootError::GlobalShard("invalid directory tag, magic or content key"));
    }
    Ok(())
}

#[derive(Default)]
struct ShardRecords<'a> {
    directory: Option<&'a [u8]>,
    heads: std::vec::Vec<CasKey>,
}

impl<'a> ShardRecords<'a> {
    fn observe(&mut self, key: ContentId, tag: Tag, bytes: &'a [u8]) -> Result<(), SysrootError> {
        if tag == CAS_EXTENT_TAG {
            return Err(SysrootError::GlobalShard("raw local CAS extent in a portable bundle"));
        }
        if tag == SHARD_DIRECTORY_TAG || global::is_directory(bytes) {
            validate_directory(key, tag, bytes)?;
            if self.directory.replace(bytes).is_some() {
                return Err(SysrootError::GlobalShard("multiple toolchain shard directories in one bundle"));
            }
        } else if global::is_head_shard(bytes).map_err(SysrootError::GlobalShard)? {
            if tag != ReservedTag::Drive.tag() {
                return Err(SysrootError::GlobalShard("wrong toolchain shard record tag"));
            }
            self.heads.push(CasKey(key));
        }
        Ok(())
    }
}

/// Atomically installs verified shelf blobs (`BZSH01`), code pointers (`BZPT01`), CAS records,
/// and per-segment membership receipts into `Namespace::LOCAL` of `lent`, pins under
/// `tool.<toolchain>`, and commits in ONE flip.
fn commit_verified_sysroot<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    toolchain: ToolchainId,
    shelf_dir: Option<&Path>,
    v2_toolchain_link: Option<&Path>,
    summary: CommitSummary<'_>,
    batches: &[VerifiedSegmentBatch],
) -> Result<FetchReport, SysrootError> {
    let mut installed_keys = std::vec::Vec::new();
    let mut pointers: std::vec::Vec<(CasKey, CasKey)> = std::vec::Vec::new();
    let mut shelf_blobs: std::vec::Vec<([u8; 32], &[u8])> = std::vec::Vec::new();
    let mut segment_receipts: std::vec::Vec<(CasKey, std::vec::Vec<u8>)> =
        std::vec::Vec::with_capacity(batches.len());

    // A range pull can fetch a shard while the segment with its directory is
    // already local, or vice versa. Only receipts for this bundle count.
    let mut shards = ShardRecords::default();
    let root = RootName::toolchain(toolchain);
    for key in summary.cached_pin_keys {
        match lent.get(key) {
            Ok(Some(held)) => shards.observe(key.0, held.tag, held.bytes)?,
            Err(LentError::PointerTag { .. }) => {}
            Ok(None) => return Err(SysrootError::WalkMissing { root, key: *key }),
            Err(why) => return Err(SysrootError::WalkStore { root, why }),
        }
    }

    // Stage ordinary records privately. No root is published until the entire
    // directory and every record it references have been verified.
    for batch in batches {
        let mut seg_cas_keys = std::vec::Vec::with_capacity(batch.records.len());
        let mut seg_pointers: std::vec::Vec<(CasKey, CasKey)> = std::vec::Vec::new();
        let mut seg_shelf_ids = std::vec::Vec::new();
        for rec in &batch.records {
            let cas_key = CasKey(rec.key);
            shards.observe(rec.key, rec.tag, &rec.payload)?;
            // Never allow untrusted bundle payloads to spoof local segment or bundle receipts.
            if is_segment_membership_record(cas_key, rec.tag, &rec.payload)
                || is_bundle_sha256_record(cas_key, rec.tag, &rec.payload)
            {
                return Err(SysrootError::Bundle(StoreBundleError::Malformed {
                    what: "bundle contains reserved local sysroot receipt record",
                    at: u64::from(batch.index),
                }));
            }
            if rec.tag == ReservedTag::Drive.tag()
                && rec.payload.len() >= 38
                && rec.payload[0..6] == SHELF_RECORD_MAGIC
            {
                let mut file_id = [0u8; 32];
                file_id.copy_from_slice(&rec.payload[6..38]);
                if rec.key == shelf_record_key(&file_id) {
                    let body = &rec.payload[38..];
                    if file_id == toolchain.0 {
                        ToolchainView::open(body, toolchain).map_err(|_| {
                            SysrootError::ShelfInvalid {
                                digest: file_id,
                                what: "embedded toolchain manifest failed ToolchainView::open",
                            }
                        })?;
                    } else if blaze_toolchain::shelf::pack_digest(body) != Some(file_id) {
                        return Err(SysrootError::ShelfInvalid {
                            digest: file_id,
                            what: "embedded shelf pack BLAKE3 footer mismatch",
                        });
                    }
                    shelf_blobs.push((file_id, body));
                    seg_shelf_ids.push(file_id);
                    continue;
                }
            }
            if rec.tag == ReservedTag::Drive.tag()
                && rec.payload.len() == 70
                && rec.payload[0..6] == PTR_RECORD_MAGIC
            {
                let mut ptr_raw = [0u8; 32];
                let mut tgt_raw = [0u8; 32];
                ptr_raw.copy_from_slice(&rec.payload[6..38]);
                tgt_raw.copy_from_slice(&rec.payload[38..70]);
                if rec.key == pointer_record_key(&ptr_raw) {
                    let ptr_key = CasKey(ContentId(ptr_raw));
                    let tgt_key = CasKey(ContentId(tgt_raw));
                    pointers.push((ptr_key, tgt_key));
                    seg_pointers.push((ptr_key, tgt_key));
                    continue;
                }
            }
            // Always file fetched sysroot records under `Namespace::LOCAL`: never admit fetched
            // network bytes into `Namespace::PUBLIC` even on a `publish`-featured binary.
            lent.put(&cas_key, Namespace::LOCAL, rec.tag, &rec.payload)
                .map_err(SysrootError::StorePut)?;
            installed_keys.push(cas_key);
            seg_cas_keys.push(cas_key);
        }
        seg_cas_keys.sort_unstable();
        seg_cas_keys.dedup();
        seg_pointers.sort_unstable();
        seg_pointers.dedup();
        seg_shelf_ids.sort_unstable();
        seg_shelf_ids.dedup();
        if !seg_cas_keys.is_empty() || !seg_pointers.is_empty() || !seg_shelf_ids.is_empty() {
            let receipt_key = segment_membership_key(&batch.extent);
            let receipt_bytes = encode_segment_membership(batch.extent, &seg_cas_keys, &seg_pointers, &seg_shelf_ids);
            segment_receipts.push((receipt_key, receipt_bytes));
        }
    }

    installed_keys.extend_from_slice(summary.cached_pin_keys);
    // Validate the graph before installing pointers, writing receipts or
    // touching the shelf. A locally generated receipt cannot supply a shard.
    let imported = match shards.directory {
        Some(bytes) => {
            shards.heads.sort_unstable();
            shards.heads.dedup();
            Some(global::import_toolchain(lent, bytes, &shards.heads).map_err(SysrootError::GlobalShard)?)
        }
        None if shards.heads.is_empty() => None,
        None => return Err(SysrootError::GlobalShard("missing directory for toolchain shards")),
    };

    for (ptr_key, tgt_key) in pointers {
        lent.point(ReservedTag::Code.tag(), &ptr_key, &tgt_key)
            .map_err(SysrootError::StorePut)?;
        installed_keys.push(ptr_key);
        installed_keys.push(tgt_key);
    }

    for (receipt_key, receipt_bytes) in &segment_receipts {
        lent.put(receipt_key, Namespace::LOCAL, ReservedTag::Drive.tag(), receipt_bytes)
            .map_err(SysrootError::StorePut)?;
        installed_keys.push(*receipt_key);
    }

    if let Some(sha) = summary.verified_bundle_receipt {
        let sha_key = bundle_sha256_key(&summary.header.digest);
        let mut sha_payload = [0u8; 64];
        sha_payload[0..32].copy_from_slice(&summary.header.digest.0);
        sha_payload[32..64].copy_from_slice(&sha);
        lent.put(&sha_key, Namespace::LOCAL, ReservedTag::Drive.tag(), &sha_payload)
            .map_err(SysrootError::StorePut)?;
        installed_keys.push(sha_key);
    }

    if installed_keys.is_empty() && shelf_blobs.is_empty() {
        return Err(SysrootError::EmptyBundle);
    }

    let mut shelf_files_installed = 0usize;
    if let Some(dir) = shelf_dir
        && !shelf_blobs.is_empty()
    {
        for (file_id, body) in shelf_blobs {
            let name = format!("{}", blaze_hex::Hex(&file_id));
            let dst = dir.join(name);
            if !shelf_file_verified_on_disk(dir, toolchain, &file_id) {
                write_atomic_exclusive(&dst, body)?;
            }
            shelf_files_installed += 1;
        }
        #[cfg(not(unix))]
        let _ = v2_toolchain_link;
        #[cfg(unix)]
        if let Some(link_path) = v2_toolchain_link
            && !link_path.try_exists().map_err(|why| SysrootError::Io {
                action: "checking toolchain link", path: link_path.display().to_string(), why,
            })?
        {
            if let Some(parent) = link_path.parent() {
                std::fs::create_dir_all(parent).map_err(|why| SysrootError::Io {
                    action: "creating toolchain link directory", path: parent.display().to_string(), why,
                })?;
            }
            if let Err(err) = std::os::unix::fs::symlink(dir, link_path) {
                if err.kind() != std::io::ErrorKind::AlreadyExists
                    || !std::fs::read_link(link_path).is_ok_and(|target| target == dir)
                {
                    return Err(SysrootError::Io {
                        action: "creating toolchain link", path: link_path.display().to_string(), why: err,
                    });
                }
                bstd::error::ignored(err, SysrootIgnore::SymlinkExists);
            }
        }
    }

    if !installed_keys.is_empty() {
        if let Some(imported) = imported {
            imported.publish(lent).map_err(SysrootError::GlobalShard)?;
        }
        installed_keys.sort_unstable();
        installed_keys.dedup();
        let _root = keep_toolchain(lent, toolchain, &installed_keys, &[])
            .map_err(SysrootError::StoreRoot)?
            .ok_or(SysrootError::GlobalShard("missing toolchain root for installed records"))?;
        let _committed = lent.commit().map_err(SysrootError::StoreCommit)?;
    }

    Ok(FetchReport {
        imported_shards: shards.directory.map(global::transport_key),
        header: summary.header,
        records_installed: installed_keys.len(),
        shelf_files_installed,
        wire_bytes: summary.wire_bytes,
        bytes_saved_via_range: summary.bytes_saved_via_range,
        segments_fetched: summary.segments_fetched,
        segments_cached: summary.segments_cached,
    })
}

/// Streams a local `.bzex01` bundle file through [`StreamBundleDecoder`] + parallel `BZWC01`
/// workers and commits atomically into `lent` + optional `shelf_dir`.
#[expect(clippy::too_many_arguments, reason = "explicit file stream inputs and verified expectations")]
pub(crate) fn fetch_sysroot_file_into_lent<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    toolchain: ToolchainId,
    target: TargetTriple,
    cfg: &str,
    expected_digest: Option<ContentId>,
    expected_sha256: Option<[u8; 32]>,
    shelf_dir: Option<&Path>,
    v2_toolchain_link: Option<&Path>,
    path: &Path,
    workers: usize,
    heap: &'static Heap,
) -> Result<FetchReport, SysrootError> {
    let pin_hex = toolchain.hex();
    let expect = StoreBundleExpect {
        digest: expected_digest,
        meta: Some(StoreBundleMeta {
            namespace: Namespace::PUBLIC,
            toolchain: pin_hex.as_str(),
            target: target.as_str(),
            cfg,
        }),
    };
    let mut file = std::fs::File::open(path).map_err(|why| SysrootError::Io {
        action: "opening sysroot bundle",
        path: path.display().to_string(),
        why,
    })?;
    let path_str = path.display().to_string();
    let (header, wire_bytes, actual_sha, batches) = stream_decode_parallel(
        expect,
        expected_sha256,
        workers,
        heap.shared(),
        |decoder, sha256, on_raw| {
            let mut buf = [0u8; FILE_STREAM_CHUNK_BYTES];
            loop {
                let n = file.read(&mut buf).map_err(|why| SysrootError::Io {
                    action: "reading sysroot bundle",
                    path: path_str.clone(),
                    why,
                })?;
                if n == 0 {
                    break;
                }
                sha256.update(&buf[..n]);
                decoder
                    .feed_raw_segments(&buf[..n], &mut *on_raw)
                    .map_err(SysrootError::Bundle)?;
            }
            Ok(())
        },
    )?;
    let segments_fetched = header.segment_count;
    commit_verified_sysroot(
        lent,
        toolchain,
        shelf_dir,
        v2_toolchain_link,
        CommitSummary {
            header,
            wire_bytes,
            bytes_saved_via_range: 0,
            segments_fetched,
            segments_cached: 0,
            verified_bundle_receipt: Some(actual_sha),
            cached_pin_keys: &[],
        },
        &batches,
    )
}

/// Response from a byte-range fetch operation: either `206 Partial Content` with exact slice bytes
/// or `200 OK` when the origin does not honor HTTP `Range:` requests.
#[cfg(any(feature = "fetch", test))]
enum RangeResponse<S> {
    Partial {
        bytes: std::vec::Vec<u8>,
        etag: Option<std::string::String>,
        total_len: Option<u64>,
    },
    FullStream(S),
}

/// Parsed HTTP `Content-Range: bytes <first>-<last>/<total|*>` header.
#[cfg(any(feature = "fetch", test))]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct ParsedContentRange {
    first: u64,
    last: u64,
    total: Option<u64>,
}

/// Parses and validates an HTTP `Content-Range: bytes <first>-<last>/<total|*>` header.
#[cfg(any(feature = "fetch", test))]
fn parse_content_range(value: &str) -> Option<ParsedContentRange> {
    let rest = value.trim().strip_prefix("bytes ")?;
    let (span, total_str) = rest.split_once('/')?;
    let (first_str, last_str) = span.split_once('-')?;
    let first = first_str.trim().parse::<u64>().ok()?;
    let last = last_str.trim().parse::<u64>().ok()?;
    if last < first {
        return None;
    }
    let total = if total_str.trim() == "*" {
        None
    } else {
        let t = total_str.trim().parse::<u64>().ok()?;
        if last >= t {
            return None;
        }
        Some(t)
    };
    Some(ParsedContentRange { first, last, total })
}

/// Plans missing segments against `lent` + `shelf_dir` using [`plan_missing_segment_ranges`],
/// also collecting local `CasKey`s of every cached segment so they are pinned under
/// `tool.<toolchain>` in the final atomic commit.
#[cfg(any(feature = "fetch", test))]
fn plan_missing_against_store<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    toolchain: ToolchainId,
    shelf_dir: Option<&Path>,
    prefix: &BundlePrefix<SharedAlloc<'static>>,
    shared: SharedAlloc<'static>,
) -> Result<(RangePullPlan<SharedAlloc<'static>>, std::vec::Vec<CasKey>), SysrootError> {
    let mut cached_pin_keys = std::vec::Vec::new();
    // The range planner accepts a boolean probe. Stop consulting the store at
    // the first failed read and propagate that failure before issuing requests.
    let mut failure = None;
    let plan = plan_missing_segment_ranges(
        prefix.entries.as_slice(),
        |entry| {
            if failure.is_some() {
                return false;
            }
            match local_segment_cached_keys(lent, toolchain, &entry.extent.id, shelf_dir) {
                Ok(Some(keys)) => {
                    cached_pin_keys.extend_from_slice(&keys);
                    true
                }
                Ok(None) => false,
                Err(why) => {
                    failure = Some(why);
                    false
                }
            }
        },
        RANGE_COALESCE_GAP_BYTES,
        shared,
    )
    .map_err(SysrootError::Bundle)?;
    if let Some(why) = failure {
        return Err(why);
    }
    Ok((plan, cached_pin_keys))
}

#[cfg(any(feature = "fetch", test))]
fn etag_consistent(probe_etag: &Option<std::string::String>, follow_etag: &Option<std::string::String>) -> bool {
    match (probe_etag, follow_etag) {
        (Some(a), Some(b)) => a == b,
        (Some(_), None) => false,
        (None, _) => true,
    }
}

/// Shared range-pull orchestrator wired to both live HTTPS (`blaze_http::driver::Handle`) and
/// deterministic range-transport tests:
/// 1. On an empty store, skips the probe RTT and runs a single-GET stream directly.
/// 2. On a warm store, probes the `BZEX01` prefix (`0..RANGE_PROBE_BYTES`) via HTTP `Range:`:
///    - If the server returns `200 OK`, streams that exact response directly (zero wasted bytes).
///    - If `206 Partial Content`, validates the header + limits BEFORE any follow-up directory
///      fetch, diffs against local store segments via [`plan_missing_segment_ranges`], fetches
///      ONLY missing coalesced `Range:` slices, verifies each `BZWC01` segment via
///      [`verify_and_decode_range_segment`], and commits atomically while reporting exact
///      `bytes_saved_via_range`.
#[cfg(any(feature = "fetch", test))]
#[expect(clippy::too_many_arguments, reason = "explicit range/stream callbacks and verified bundle expectations")]
fn fetch_sysroot_with_range_probe<D, S, FRange, FFull, FStream>(
    lent: &Lent<D, StoreAlloc>,
    toolchain: ToolchainId,
    target: TargetTriple,
    cfg: &str,
    expected_digest: Option<ContentId>,
    expected_sha256: Option<[u8; 32]>,
    shelf_dir: Option<&Path>,
    v2_toolchain_link: Option<&Path>,
    workers: usize,
    shared: SharedAlloc<'static>,
    url_label: &str,
    mut on_range_plan: impl FnMut(&StoreBundleHeader, &RangePullPlan<SharedAlloc<'static>>),
    mut fetch_range: FRange,
    mut open_full: FFull,
    mut stream_full: FStream,
) -> Result<FetchReport, SysrootError>
where
    D: Driver,
    FRange: FnMut(u64, u64) -> Result<RangeResponse<S>, SysrootError>,
    FFull: FnMut() -> Result<S, SysrootError>,
    FStream: FnMut(
        S,
        &mut StreamBundleDecoder<SharedAlloc<'static>>,
        &mut Sha256,
        &mut dyn FnMut(BundleDirEntry, OwnVec<u8, SharedAlloc<'static>>) -> Result<(), &'static str>,
    ) -> Result<(), SysrootError>,
{
    let pin_hex = toolchain.hex();
    let expect = StoreBundleExpect {
        digest: expected_digest,
        meta: Some(StoreBundleMeta {
            namespace: Namespace::PUBLIC,
            toolchain: pin_hex.as_str(),
            target: target.as_str(),
            cfg,
        }),
    };

    let mut run_full_stream = |stream: S| -> Result<FetchReport, SysrootError> {
        let mut stream_opt = Some(stream);
        let (header, wire_bytes, actual_sha, batches) = stream_decode_parallel(
            expect,
            expected_sha256,
            workers,
            shared,
            |decoder, sha256, on_raw| {
                let s = stream_opt.take().ok_or_else(|| SysrootError::Http {
                    url: url_label.to_owned(),
                    detail: "full stream already consumed".to_owned(),
                })?;
                stream_full(s, decoder, sha256, on_raw)
            },
        )?;
        let segments_fetched = header.segment_count;
        commit_verified_sysroot(
            lent,
            toolchain,
            shelf_dir,
            v2_toolchain_link,
            CommitSummary {
                header,
                wire_bytes,
                bytes_saved_via_range: 0,
                segments_fetched,
                segments_cached: 0,
                verified_bundle_receipt: Some(actual_sha),
                cached_pin_keys: &[],
            },
            &batches,
        )
    };

    // Cold / empty store: skip Range probe RTT and stream in one GET.
    if !store_has_existing_segments(lent) {
        let stream = open_full()?;
        return run_full_stream(stream);
    }

    // Warm store: probe the BZEX01 leading header + segment directory via HTTP Range.
    let (mut probe_buf, probe_etag, mut probe_total_len) = match fetch_range(0, RANGE_PROBE_BYTES)? {
        RangeResponse::FullStream(stream) => return run_full_stream(stream),
        RangeResponse::Partial { bytes, etag, total_len } => (bytes, etag, total_len),
    };
    let mut wire_bytes_fetched = probe_buf.len() as u64;

    // Validate the fixed header, coordinates, digest pin, and limits BEFORE any follow-up fetch!
    let probe_hdr = inspect_store_bundle(&probe_buf).map_err(SysrootError::Bundle)?;
    validate_bundle_header(&probe_hdr, Some(expect), StoreBundleLimits::DEFAULT).map_err(SysrootError::Bundle)?;
    let dir_end = bundle_prefix_len(&probe_hdr).map_err(SysrootError::Bundle)?;
    if (probe_buf.len() as u64) < dir_end {
        let tail_start = probe_buf.len() as u64;
        match fetch_range(tail_start, dir_end)? {
            RangeResponse::FullStream(stream) => return run_full_stream(stream),
            RangeResponse::Partial { bytes, etag, total_len } => {
                if !etag_consistent(&probe_etag, &etag) {
                    return Err(SysrootError::Http {
                        url: url_label.to_owned(),
                        detail: "BZEX01 bundle ETag changed or disappeared while fetching segment directory".to_owned(),
                    });
                }
                if let (Some(a), Some(b)) = (probe_total_len, total_len)
                    && a != b
                {
                    return Err(SysrootError::Http {
                        url: url_label.to_owned(),
                        detail: "BZEX01 bundle total length changed while fetching segment directory".to_owned(),
                    });
                }
                if probe_total_len.is_none() {
                    probe_total_len = total_len;
                }
                let need = dir_end.saturating_sub(tail_start);
                if (bytes.len() as u64) != need {
                    return Err(SysrootError::Bundle(StoreBundleError::Malformed {
                        what: "bundle directory range response length mismatch",
                        at: (probe_buf.len() + bytes.len()) as u64,
                    }));
                }
                wire_bytes_fetched = wire_bytes_fetched.saturating_add(bytes.len() as u64);
                probe_buf.extend_from_slice(&bytes);
            }
        }
    }

    let prefix = parse_bundle_prefix_checked(&probe_buf, Some(expect), StoreBundleLimits::DEFAULT, shared)
        .map_err(SysrootError::Bundle)?;
    if prefix.header.segment_count == 0 {
        return Err(SysrootError::EmptyBundle);
    }
    if let Some(reported_total) = probe_total_len
        && reported_total != prefix.total_wire_bytes
    {
        return Err(SysrootError::Bundle(StoreBundleError::Malformed {
            what: "HTTP Content-Range total length disagrees with BZEX01 directory total_wire_bytes",
            at: reported_total,
        }));
    }

    let (plan, cached_pin_keys) = plan_missing_against_store(lent, toolchain, shelf_dir, &prefix, shared)?;

    // The verified graph root already pins every raw extent. Only an additional
    // wire SHA-256 pin needs a receipt for a previously verified complete stream.
    if let Some(sha) = expected_sha256
        && (plan.missing_segments != 0 || !bundle_verified_receipt_matches(lent, toolchain, &prefix.header.digest, sha)?)
    {
        return run_full_stream(open_full()?);
    }

    on_range_plan(&prefix.header, &plan);

    if plan.missing_segments == 0 {
        return commit_verified_sysroot(
            lent,
            toolchain,
            shelf_dir,
            v2_toolchain_link,
            CommitSummary {
                header: prefix.header,
                wire_bytes: wire_bytes_fetched,
                bytes_saved_via_range: plan.bytes_saved_via_range,
                segments_fetched: 0,
                segments_cached: plan.cached_segments,
                verified_bundle_receipt: None,
                cached_pin_keys: &cached_pin_keys,
            },
            &[],
        );
    }

    let mut to_verify: std::vec::Vec<(BundleDirEntry, std::vec::Vec<u8>)> =
        std::vec::Vec::with_capacity(plan.missing_segments as usize);
    for range in plan.ranges.as_slice() {
        let expected_len = range.byte_len();
        let fetched_slice: std::vec::Vec<u8> = if range.end_offset <= probe_buf.len() as u64 {
            probe_buf[range.start_offset as usize..range.end_offset as usize].to_vec()
        } else {
            match fetch_range(range.start_offset, range.end_offset)? {
                RangeResponse::FullStream(stream) => return run_full_stream(stream),
                RangeResponse::Partial { bytes, etag, total_len } => {
                    if !etag_consistent(&probe_etag, &etag) {
                        return Err(SysrootError::Http {
                            url: url_label.to_owned(),
                            detail: "BZEX01 bundle ETag changed or disappeared during partial segment range pull"
                                .to_owned(),
                        });
                    }
                    if let Some(t) = total_len
                        && t != prefix.total_wire_bytes
                    {
                        return Err(SysrootError::Http {
                            url: url_label.to_owned(),
                            detail: format!(
                                "BZEX01 bundle total length changed during range pull ({t} != {})",
                                prefix.total_wire_bytes
                            ),
                        });
                    }
                    if bytes.len() as u64 != expected_len {
                        return Err(SysrootError::Http {
                            url: url_label.to_owned(),
                            detail: format!(
                                "HTTP 206 range {}..{} returned {} bytes, expected {}",
                                range.start_offset,
                                range.end_offset,
                                bytes.len(),
                                expected_len
                            ),
                        });
                    }
                    wire_bytes_fetched = wire_bytes_fetched.saturating_add(bytes.len() as u64);
                    bytes
                }
            }
        };

        for &seg_idx in range.segment_indices.as_slice() {
            let entry = prefix.entries.as_slice()[seg_idx];
            let rel_start = usize::try_from(entry.wire_offset.saturating_sub(range.start_offset)).map_err(|_| {
                SysrootError::Bundle(StoreBundleError::Malformed {
                    what: "range segment relative offset overflow",
                    at: entry.wire_offset,
                })
            })?;
            let seg_len = usize::try_from(entry.wire_len).map_err(|_| {
                SysrootError::Bundle(StoreBundleError::TooLarge {
                    what: "segment wire length",
                    len: entry.wire_len,
                    most: u64::try_from(usize::MAX).unwrap_or(u64::MAX),
                })
            })?;
            let Some(rel_end) = rel_start.checked_add(seg_len) else {
                return Err(SysrootError::Bundle(StoreBundleError::Malformed {
                    what: "range segment relative end overflow",
                    at: entry.wire_offset,
                }));
            };
            let Some(seg_bytes) = fetched_slice.get(rel_start..rel_end) else {
                return Err(SysrootError::Bundle(StoreBundleError::Malformed {
                    what: "range response shorter than directory segment slice",
                    at: entry.wire_offset,
                }));
            };
            to_verify.push((entry, seg_bytes.to_vec()));
        }
    }

    let batches = verify_range_segments_parallel(to_verify, workers, shared)?;
    commit_verified_sysroot(
        lent,
        toolchain,
        shelf_dir,
        v2_toolchain_link,
        CommitSummary {
            header: prefix.header,
            wire_bytes: wire_bytes_fetched,
            bytes_saved_via_range: plan.bytes_saved_via_range,
            segments_fetched: plan.missing_segments,
            segments_cached: plan.cached_segments,
            verified_bundle_receipt: None,
            cached_pin_keys: &cached_pin_keys,
        },
        &batches,
    )
}

/// Streams a `BZEX01` sysroot bundle over HTTPS from `url`:
/// - On a warm `~/.blaze/store`, probes the `BZEX01` prefix via HTTP `Range:`, diffs against local
///   segments, pulls ONLY missing coalesced `Range:` slices, and verifies each `BZWC01` segment's
///   canonical `BLPS` BLAKE3 digest via [`verify_and_decode_range_segment`].
/// - On an empty store or if the server answers `200 OK` instead of `206 Partial Content`, falls
///   back cleanly to a single-GET streaming decode through [`StreamBundleDecoder`].
#[cfg(feature = "fetch")]
#[expect(clippy::too_many_arguments, reason = "explicit streaming capabilities and verified metadata expectations")]
fn fetch_sysroot_https_into_lent<D: Driver>(
    cx: &Cx,
    lent: &Lent<D, StoreAlloc>,
    toolchain: ToolchainId,
    target: TargetTriple,
    cfg: &str,
    expected_digest: Option<ContentId>,
    expected_sha256: Option<[u8; 32]>,
    shelf_dir: Option<&Path>,
    v2_toolchain_link: Option<&Path>,
    url: &str,
    workers: usize,
    quiet: bool,
    err_out: &Out,
    heap: &'static Heap,
) -> Result<FetchReport, SysrootError> {
    if !url.starts_with("https://") {
        return Err(SysrootError::InvalidFetchUrl { url: url.to_owned() });
    }
    let shared = heap.shared();
    let places = blaze_http::roots::Places { cert_file: None, cert_dir: None };
    let tls = blaze_http::roots::system(places, heap.alloc()).map_err(|e| SysrootError::Http {
        url: url.to_owned(),
        detail: format!("TLS roots: {e}"),
    })?;
    let config = blaze_http::Config::new(blaze_http::ConfigOpts {
        tls,
        user_agent: SYSROOT_USER_AGENT,
        timeout: HTTP_CLIENT_TIMEOUT,
        alloc: shared,
    });
    let handle = blaze_http::driver::Handle::spawn(blaze_http::Client::new(config), 4).map_err(|e| {
        SysrootError::Http { url: url.to_owned(), detail: format!("HTTP driver spawn: {e}") }
    })?;

    let build_request = |range: Option<blaze_http::Range>, most: u64| blaze_http::Request {
        method: blaze_http::Method::Get,
        url: blaze_own::String::from_str_in(url, shared),
        range,
        headers: OwnVec::new_in(shared),
        body: OwnVec::new_in(shared),
        gzip: false,
        most,
        https_only: true,
    };

    let pump_http_answer = |mut answer: blaze_http::driver::Answer,
                            already_head_200: bool,
                            decoder: &mut StreamBundleDecoder<SharedAlloc<'static>>,
                            sha256: &mut Sha256,
                            on_raw: &mut dyn FnMut(
                                BundleDirEntry,
                                OwnVec<u8, SharedAlloc<'static>>,
                            ) -> Result<(), &'static str>|
     -> Result<(), SysrootError> {
        let mut saw_head = already_head_200;
        let mut announced_dir = false;
        loop {
            let next = answer.next(HTTP_CHUNK_TIMEOUT).map_err(|e| SysrootError::Http {
                url: url.to_owned(),
                detail: format!("{e}"),
            })?;
            let Some(event) = next else {
                return Err(SysrootError::Http {
                    url: url.to_owned(),
                    detail: "HTTP driver stopped before stream completed".to_owned(),
                });
            };
            match event {
                blaze_http::Event::Head { status, .. } => {
                    saw_head = true;
                    if status != 200 {
                        return Err(SysrootError::HttpStatus { url: url.to_owned(), status });
                    }
                }
                blaze_http::Event::Body { bytes, .. } => {
                    if !saw_head {
                        return Err(SysrootError::Http {
                            url: url.to_owned(),
                            detail: "received body chunk before HTTP response head".to_owned(),
                        });
                    }
                    sha256.update(bytes.as_slice());
                    let progress = decoder
                        .feed_raw_segments(bytes.as_slice(), &mut *on_raw)
                        .map_err(SysrootError::Bundle)?;
                    if !quiet && !announced_dir && progress.directory_ready {
                        announced_dir = true;
                        if let (Some(hdr), Some(total_wire)) = (decoder.header(), progress.total_wire_bytes) {
                            let wire_mib = total_wire as f64 / (1024.0 * 1024.0);
                            let raw_mib = hdr.total_raw_bytes as f64 / (1024.0 * 1024.0);
                            if let Err(out_err) = err_out.line(
                                cx,
                                format_args!(
                                    "sysroot: streaming {} ({} segments, {:.1} MiB wire -> {:.1} MiB store)...",
                                    hdr.target.as_str(),
                                    hdr.segment_count,
                                    wire_mib,
                                    raw_mib,
                                ),
                            ) {
                                bstd::error::ignored(out_err, SysrootIgnore::ProgressLine);
                            }
                        }
                    }
                }
                blaze_http::Event::Done { .. } => break,
                blaze_http::Event::Failed { error, .. } => {
                    return Err(SysrootError::Http {
                        url: url.to_owned(),
                        detail: format!("{error}"),
                    });
                }
            }
        }
        Ok(())
    };

    fetch_sysroot_with_range_probe(
        lent,
        toolchain,
        target,
        cfg,
        expected_digest,
        expected_sha256,
        shelf_dir,
        v2_toolchain_link,
        workers,
        shared,
        url,
        |hdr, plan| {
            if !quiet {
                let fetch_mib = plan.range_fetch_bytes as f64 / (1024.0 * 1024.0);
                let saved_mib = plan.bytes_saved_via_range as f64 / (1024.0 * 1024.0);
                if let Err(out_err) = err_out.line(
                    cx,
                    format_args!(
                        "sysroot: range pull {} ({}/{} segments missing, {:.1} MiB fetch, {:.1} MiB saved via range)...",
                        hdr.target.as_str(),
                        plan.missing_segments,
                        hdr.segment_count,
                        fetch_mib,
                        saved_mib,
                    ),
                ) {
                    bstd::error::ignored(out_err, SysrootIgnore::ProgressLine);
                }
            }
        },
        |start, end| {
            if end <= start {
                return Err(SysrootError::Bundle(StoreBundleError::Malformed {
                    what: "empty HTTP range requested",
                    at: start,
                }));
            }
            let len = end.saturating_sub(start);
            let range = blaze_http::Range { first: start, last: Some(end.saturating_sub(1)) };
            // Allow up to MAX_BUNDLE_WIRE_BYTES so a server replying `200 OK` instead of `206`
            // streams cleanly without hitting `TooBig`!
            let mut answer = handle.ask(build_request(Some(range), MAX_BUNDLE_WIRE_BYTES));
            let first = answer.next(HTTP_CHUNK_TIMEOUT).map_err(|e| SysrootError::Http {
                url: url.to_owned(),
                detail: format!("{e}"),
            })?;
            let Some(event) = first else {
                return Err(SysrootError::Http {
                    url: url.to_owned(),
                    detail: "HTTP driver stopped before range response head".to_owned(),
                });
            };
            let (status, headers) = match event {
                blaze_http::Event::Head { status, headers, .. } => (status, headers),
                blaze_http::Event::Failed { error, .. } => {
                    return Err(SysrootError::Http { url: url.to_owned(), detail: format!("{error}") });
                }
                _ => {
                    return Err(SysrootError::Http {
                        url: url.to_owned(),
                        detail: "unexpected HTTP event before response head".to_owned(),
                    });
                }
            };
            if status == 200 {
                return Ok(RangeResponse::FullStream((answer, true)));
            }
            if status != 206 {
                return Err(SysrootError::HttpStatus { url: url.to_owned(), status });
            }
            let mut etag: Option<std::string::String> = None;
            let mut content_range: Option<ParsedContentRange> = None;
            for (k, v) in headers.as_slice() {
                if k.as_str() == "etag" && !v.as_str().is_empty() {
                    etag = Some(v.as_str().to_owned());
                } else if k.as_str() == "content-range" {
                    let parsed = parse_content_range(v.as_str()).ok_or_else(|| SysrootError::Http {
                        url: url.to_owned(),
                        detail: format!("invalid HTTP 206 Content-Range header {:?}", v.as_str()),
                    })?;
                    if parsed.first != start {
                        return Err(SysrootError::Http {
                            url: url.to_owned(),
                            detail: format!(
                                "HTTP 206 Content-Range {:?} disagrees with requested offset {start}",
                                v.as_str()
                            ),
                        });
                    }
                    content_range = Some(parsed);
                }
            }
            let Some(cr) = content_range else {
                return Err(SysrootError::Http {
                    url: url.to_owned(),
                    detail: "HTTP 206 Partial Content response missing required Content-Range header".to_owned(),
                });
            };
            let declared_span = cr
                .last
                .checked_sub(cr.first)
                .and_then(|d| d.checked_add(1))
                .ok_or_else(|| SysrootError::Http {
                    url: url.to_owned(),
                    detail: "HTTP 206 Content-Range span overflow".to_owned(),
                })?;
            if declared_span > len {
                return Err(SysrootError::Http {
                    url: url.to_owned(),
                    detail: format!("HTTP 206 Content-Range span {declared_span} exceeded requested {len} bytes"),
                });
            }
            let cap = usize::try_from(declared_span.min(4 * 1024 * 1024)).unwrap_or(64 * 1024);
            let mut body = std::vec::Vec::with_capacity(cap);
            loop {
                let next = answer.next(HTTP_CHUNK_TIMEOUT).map_err(|e| SysrootError::Http {
                    url: url.to_owned(),
                    detail: format!("{e}"),
                })?;
                let Some(ev) = next else {
                    return Err(SysrootError::Http {
                        url: url.to_owned(),
                        detail: "HTTP driver stopped before range body completed".to_owned(),
                    });
                };
                match ev {
                    blaze_http::Event::Body { bytes, .. } => {
                        let next_len = (body.len() as u64).saturating_add(bytes.len() as u64);
                        if next_len > declared_span {
                            return Err(SysrootError::Http {
                                url: url.to_owned(),
                                detail: format!("HTTP 206 range body exceeded Content-Range span {declared_span} bytes"),
                            });
                        }
                        body.extend_from_slice(bytes.as_slice());
                    }
                    blaze_http::Event::Done { .. } => break,
                    blaze_http::Event::Failed { error, .. } => {
                        return Err(SysrootError::Http { url: url.to_owned(), detail: format!("{error}") });
                    }
                    blaze_http::Event::Head { .. } => {}
                }
            }
            if body.len() as u64 != declared_span {
                return Err(SysrootError::Http {
                    url: url.to_owned(),
                    detail: format!(
                        "HTTP 206 range body truncated: received {} bytes, Content-Range declared {declared_span}",
                        body.len()
                    ),
                });
            }
            Ok(RangeResponse::Partial { bytes: body, etag, total_len: cr.total })
        },
        || Ok((handle.ask(build_request(None, MAX_BUNDLE_WIRE_BYTES)), false)),
        |(answer, already_head_200), decoder, sha256, on_raw| {
            pump_http_answer(answer, already_head_200, decoder, sha256, on_raw)
        },
    )
}

#[cfg(not(feature = "fetch"))]
#[expect(clippy::too_many_arguments, reason = "matches fetch-enabled signature")]
fn fetch_sysroot_https_into_lent<D: Driver>(
    _cx: &Cx,
    _lent: &Lent<D, StoreAlloc>,
    _toolchain: ToolchainId,
    _target: TargetTriple,
    _cfg: &str,
    _expected_digest: Option<ContentId>,
    _expected_sha256: Option<[u8; 32]>,
    _shelf_dir: Option<&Path>,
    _v2_toolchain_link: Option<&Path>,
    _url: &str,
    _workers: usize,
    _quiet: bool,
    _err_out: &Out,
    _heap: &'static Heap,
) -> Result<FetchReport, SysrootError> {
    Err(SysrootError::FetchFeatureDisabled)
}

fn shelf_paths(home_root: Option<HomeRoot<'_>>, frame: &bstd::mem::Frame) -> (Option<PathBuf>, Option<PathBuf>) {
    let Some(root) = home_root else {
        return (None, None);
    };
    let shelf = PathBuf::from(root.format_subpath("toolchain", frame).as_str());
    let v2_link = PathBuf::from(root.format_subpath("v2/toolchain", frame).as_str());
    (Some(shelf), Some(v2_link))
}

/// Entry point for `blaze sysroot pack|fetch`.
#[expect(clippy::too_many_arguments, reason = "top-level CLI command edge taking explicit capabilities")]
pub(crate) fn run(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&Env>,
    host: &Host,
    clock: &Clock,
    rng: &mut Rng,
    out: &Out,
    err: &Out,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    let frame = cx.frame();
    let mut argv = OwnVec::with_capacity_in(args.len(), frame);
    argv.extend(args.each());
    let erased = blaze_own::Erased::new(frame);
    let help = |command: &bstd::cli::CommandSpec<'_>, path: &[&str]| -> Result<Status, CliError> {
        let mut buf = blaze_own::String::new_in(frame);
        if let Err(fmt_err) = format_help_with_path_into(command, path, out.is_terminal(), &mut buf) {
            bstd::error::ignored(fmt_err, SysrootIgnore::HelpFormat);
        }
        out.write_all(cx, buf.as_bytes())?;
        out.flush(cx)?;
        Ok(Status::OK)
    };
    let parsed = match parse_in(&BLAZE_APP, argv.as_slice().get(1..).unwrap_or(&[]), erased.handle())
        .map_err(crate::parse_error_to_cli)?
    {
        ParseOutcome::Matched(parsed) => parsed,
        ParseOutcome::Help { command, path } => return help(command, path.as_slice()),
        ParseOutcome::Version { name, version } => {
            out.line(cx, format_args!("{name} {version}"))?;
            out.flush(cx)?;
            return Ok(Status::OK);
        }
    };

    let path = parsed.command_path();
    let action = match path {
        ["blaze", "sysroot"] => {
            let cmd = BLAZE_APP
                .subcommands
                .iter()
                .find(|sub| sub.name == "sysroot")
                .expect("sysroot is in BLAZE_APP");
            return help(cmd.spec, path);
        }
        ["blaze", "sysroot", action] => *action,
        _ => return Err(CliError::Usage("expected `blaze sysroot pack` or `blaze sysroot fetch`")),
    };

    let target = TargetTriple::resolve(parsed.opt("target"))?;
    let cfg = parsed.opt("cfg").unwrap_or("release");
    let sysroot_err = |e: SysrootError| CliError::Sysroot(blaze_own::Box::new_in(e, heap.alloc()));

    let home_root = HomeRoot::from_env(env)?;
    let (shelf_dir, v2_link) = shelf_paths(home_root, frame);
    let max_store_bytes = crate::gc::budget_from_env(env)?;
    let opened = open_for_command(
        cx,
        fs,
        host,
        rng,
        home_root,
        max_store_bytes,
        &fs.root(),
        "",
        clock,
        err,
        heap,
    )?;

    match action {
        "pack" => {
            let out_arg = parsed
                .opt("out")
                .ok_or_else(|| CliError::Usage("`blaze sysroot pack` requires `--out <PATH>`"))?;
            let report = pack_sysroot_from_lent(
                &opened.lent,
                blaze_toolchain::PINNED,
                target,
                cfg,
                shelf_dir.as_deref(),
                Path::new(out_arg),
                heap.alloc(),
            )
            .map_err(sysroot_err)?;
            out.line(
                cx,
                format_args!(
                    "packed sysroot bundle: {} ({} segments, {} records, {} shelf blobs, {} wire bytes / {} raw bytes, digest {})",
                    out_arg,
                    report.summary.segment_count,
                    report.record_count,
                    report.shelf_files,
                    report.summary.bundle_bytes,
                    report.summary.total_raw_bytes,
                    blaze_hex::Hex(&report.summary.digest.0),
                ),
            )?;
            out.flush(cx)?;
            Ok(Status::OK)
        }
        "fetch" => {
            let url_opt = parsed.opt("url");
            let file_opt = parsed.opt("file");
            if url_opt.is_some() && file_opt.is_some() {
                return Err(CliError::Usage("`blaze sysroot fetch` accepts either `--url` or `--file`, not both"));
            }
            let expected_digest = match parsed.opt("digest") {
                Some(raw) => Some(ContentId(parse_hex_32("--digest", raw).map_err(sysroot_err)?)),
                None => None,
            };
            let expected_sha256 = match parsed.opt("sha256") {
                Some(raw) => Some(parse_hex_32("--sha256", raw).map_err(sysroot_err)?),
                None => None,
            };
            let quiet = parsed.flag("quiet");
            let workers = host.cores().get().clamp(1, MAX_DECODE_WORKERS);

            let report = if let Some(file_path) = file_opt {
                fetch_sysroot_file_into_lent(
                    &opened.lent,
                    blaze_toolchain::PINNED,
                    target,
                    cfg,
                    expected_digest,
                    expected_sha256,
                    shelf_dir.as_deref(),
                    v2_link.as_deref(),
                    Path::new(file_path),
                    workers,
                    heap,
                )
                .map_err(sysroot_err)?
            } else {
                let url = match url_opt {
                    Some(explicit) => explicit.to_owned(),
                    None => {
                        let base = match crate::env_var(env, "BLAZE_RELEASES")?.filter(|s| !s.is_empty()) {
                            Some(custom) => {
                                if !custom.starts_with("https://") {
                                    return Err(sysroot_err(SysrootError::InvalidReleasesUrl {
                                        url: custom.to_owned(),
                                    }));
                                }
                                custom
                            }
                            None => DEFAULT_RELEASES_BASE,
                        };
                        default_sysroot_url(base, blaze_toolchain::PINNED, target)
                    }
                };
                fetch_sysroot_https_into_lent(
                    cx,
                    &opened.lent,
                    blaze_toolchain::PINNED,
                    target,
                    cfg,
                    expected_digest,
                    expected_sha256,
                    shelf_dir.as_deref(),
                    v2_link.as_deref(),
                    &url,
                    workers,
                    quiet,
                    err,
                    heap,
                )
                .map_err(sysroot_err)?
            };

            // The borrowed installer committed a complete, usable record
            // generation. The owned command can now publish aligned extents
            // without exposing an intermediate root with missing targets.
            if let Some(transport) = report.imported_shards {
                global::upgrade_toolchain(opened.lent, blaze_toolchain::PINNED, transport)
                    .map_err(|why| sysroot_err(SysrootError::GlobalShard(why)))?;
            }
            if report.bytes_saved_via_range > 0 || report.segments_cached > 0 {
                out.line(
                    cx,
                    format_args!(
                        "sysroot installed: {} ({}/{} segments fetched, {} cached, {} records, {} shelf blobs, {} wire bytes, {} bytes saved via range -> {} raw bytes, digest {})",
                        report.header.target.as_str(),
                        report.segments_fetched,
                        report.header.segment_count,
                        report.segments_cached,
                        report.records_installed,
                        report.shelf_files_installed,
                        report.wire_bytes,
                        report.bytes_saved_via_range,
                        report.header.total_raw_bytes,
                        blaze_hex::Hex(&report.header.digest.0),
                    ),
                )?;
            } else {
                out.line(
                    cx,
                    format_args!(
                        "sysroot installed: {} ({} segments, {} records, {} shelf blobs, {} wire bytes -> {} raw bytes, digest {})",
                        report.header.target.as_str(),
                        report.header.segment_count,
                        report.records_installed,
                        report.shelf_files_installed,
                        report.wire_bytes,
                        report.header.total_raw_bytes,
                        blaze_hex::Hex(&report.header.digest.0),
                    ),
                )?;
            }
            out.flush(cx)?;
            Ok(Status::OK)
        }
        _ => Err(CliError::Usage("expected `blaze sysroot pack` or `blaze sysroot fetch`")),
    }
}

#[cfg(test)]
mod tests {
    use blaze_cas::plain::{Namespace, Settings};
    use blaze_keyed::kind::{CodeRecord, Kind as _, ReservedTag, SpanTable};
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::mem::TASK_FRAME;
    use bstd::test::BUDGET;

    use super::*;
    use crate::store::{Facts, Home};

    #[derive(Clone, Copy)]
    enum TestIgnore {
        UnexpectedInAssert,
    }

    impl bstd::error::Why for TestIgnore {
        fn id(self) -> &'static str {
            match self {
                TestIgnore::UnexpectedInAssert => {
                    "unexpected-in-assert: test assertion formatted an unexpected error before panicking"
                }
            }
        }
    }

    #[test]
    fn default_sysroot_url_and_hex_digest_parser() {
        assert_eq!(parse_content_range("bytes 0-65535/100000"), Some(ParsedContentRange { first: 0, last: 65535, total: Some(100000) }));
        assert_eq!(parse_content_range("bytes 10-20/*"), Some(ParsedContentRange { first: 10, last: 20, total: None }));
        assert_eq!(parse_content_range("bytes 20-10/100"), None);
        assert_eq!(parse_content_range("bytes 0-100/100"), None);

        let tc = ToolchainId([0xAB; 32]);
        let url = default_sysroot_url("https://blaze-releases.ix.dev/", tc, TargetTriple::Aarch64AppleDarwin);
        assert_eq!(
            url,
            format!(
                "https://blaze-releases.ix.dev/sysroot/{}/sysroot-aarch64-apple-darwin.bzex01",
                "ab".repeat(32)
            )
        );
        let parsed = parse_hex_32("--digest", &"0123456789abcdef".repeat(4)).expect("valid hex digest");
        assert_eq!(parsed[0], 0x01);
        assert_eq!(parsed[7], 0xef);
        match parse_hex_32("--digest", "too-short") {
            Err(SysrootError::InvalidHexDigest { .. }) => {}
            Err(err) => {
                let shown = format!("{err}");
                bstd::error::ignored(err, TestIgnore::UnexpectedInAssert);
                panic!("expected InvalidHexDigest for too-short digest, got: {shown}");
            }
            Ok(bytes) => panic!("expected InvalidHexDigest, got Ok({bytes:?})"),
        }
        match parse_hex_32("--sha256", &"ZZ".repeat(32)) {
            Err(SysrootError::InvalidHexDigest { .. }) => {}
            Err(err) => {
                let shown = format!("{err}");
                bstd::error::ignored(err, TestIgnore::UnexpectedInAssert);
                panic!("expected InvalidHexDigest for non-hex digest, got: {shown}");
            }
            Ok(bytes) => panic!("expected InvalidHexDigest, got Ok({bytes:?})"),
        }
    }

    #[test]
    fn sysroot_pack_and_fetch_file_round_trips_records_pointers_shelf_and_rejects_tamper() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let io = Io::simulated(SimWorld::new(2040, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("root cx");
        let fs = io.need_fs().expect("fs");
        let target = TargetTriple::Aarch64AppleDarwin;

        // Build a real pinned toolchain manifest on a temp shelf directory.
        let manifest_bytes = blaze_toolchain::record::write(&[], &[], alloc).expect("toolchain manifest");
        let tc = ToolchainView::id_of_bytes(&manifest_bytes);
        let tmp_base = std::env::temp_dir().join(format!("blaze-sysroot-test-{}", std::process::id()));
        let src_shelf = tmp_base.join("src-shelf");
        let dst_shelf = tmp_base.join("dst-shelf");
        let bad_shelf = tmp_base.join("bad-shelf");
        let _ = std::fs::remove_dir_all(&tmp_base);
        std::fs::create_dir_all(&src_shelf).expect("mkdir src_shelf");
        std::fs::write(src_shelf.join(tc.hex().as_str()), &manifest_bytes).expect("write manifest");

        // 1. Populate source store with CAS records + a Code pointer pinned under `tool.<tc>`.
        let src_home = Home::of(&cx, &fs, Some(HomeRoot::UserHome("/sysroot-src"))).expect("src home");
        let src_lent = src_home
            .open_store(&Settings::default(), Facts { boot: Some(1), nonce: 101 }, alloc)
            .expect("src store");

        let mut spans = std::vec::Vec::new();
        for i in 0..256u32 {
            spans.extend_from_slice(&(1000 + i * 4).to_le_bytes());
        }
        let code_payload = b"\xfd\x7b\xbf\xa9\xc0\x03\x5f\xd6".repeat(64);
        let drive_payload = b"core::option::Option sysroot surface record".repeat(16);

        let k_span = CasKey(ContentId::of("sysroot test span", &spans));
        let k_code = CasKey(ContentId::of("sysroot test code", &code_payload));
        let k_code_ptr = CasKey(ContentId::of("sysroot test code ptr", b"std::io::println"));
        let k_code_rec = CasKey(ContentId::of("sysroot test code rec", b"aarch64-code-record"));
        let k_drive = CasKey(ContentId::of("sysroot test drive", &drive_payload));

        src_lent.put(&k_span, Namespace::LOCAL, SpanTable::TAG, &spans).expect("put span");
        src_lent.put(&k_code, Namespace::LOCAL, ReservedTag::Code.tag(), &code_payload).expect("put code");
        src_lent.point(ReservedTag::Code.tag(), &k_code_ptr, &k_code).expect("point code");
        src_lent.put(&k_code_rec, Namespace::LOCAL, CodeRecord::TAG, &code_payload).expect("put code record");
        src_lent.put(&k_drive, Namespace::LOCAL, ReservedTag::Drive.tag(), &drive_payload).expect("put drive");
        let (generation, directory) = global::seed_toolchain(&src_lent);
        keep_toolchain(&src_lent, tc, &[k_span, k_code, k_code_ptr, k_code_rec, k_drive, CasKey(generation)], &[])
            .expect("pin toolchain");
        src_lent.commit().expect("commit src");

        // 2. Pack into a real `.bzex01` bundle file on disk (records + pointer + shelf manifest).
        let bundle_path = tmp_base.join("sysroot.bzex01");
        let packed = pack_sysroot_from_lent(
            &src_lent,
            tc,
            target,
            "release",
            Some(&src_shelf),
            &bundle_path,
            alloc,
        )
        .expect("pack_sysroot_from_lent");
        assert_eq!(packed.shelf_files, 1);
        assert!(packed.record_count >= 5);
        assert!(packed.summary.segment_count >= 1);
        let bundle_sha256 = blaze_sha256::digest(&std::fs::read(&bundle_path).expect("read bundle"));

        // 3. Stream-fetch `--file` with BOTH `--digest` and `--sha256` into a brand-new store & shelf.
        let dst_home = Home::of(&cx, &fs, Some(HomeRoot::UserHome("/sysroot-dst"))).expect("dst home");
        let dst_lent = dst_home
            .open_store(&Settings::default(), Facts { boot: Some(1), nonce: 202 }, alloc)
            .expect("dst store");
        let fetched = fetch_sysroot_file_into_lent(
            &dst_lent,
            tc,
            target,
            "release",
            Some(packed.summary.digest),
            Some(bundle_sha256),
            Some(&dst_shelf),
            None,
            &bundle_path,
            4,
            heap,
        )
        .expect("fetch_sysroot_file_into_lent");
        assert_eq!(fetched.shelf_files_installed, 1);
        assert_eq!(fetched.header.startup_segments, 1);
        assert!(fetched.header.segment_count > fetched.header.startup_segments);
        assert_eq!(fetched.header.digest, packed.summary.digest);
        assert_eq!(fetched.imported_shards, Some(global::transport_key(&directory)));
        global::assert_toolchain_hit(&dst_lent, heap);
        assert!(dst_lent.has_root(RootName::toolchain(tc).as_str()));
        assert_eq!(dst_lent.get(&k_span).expect("get span").expect("span present").bytes, spans.as_slice());
        assert_eq!(dst_lent.get(&k_code).expect("get code").expect("code present").bytes, code_payload.as_slice());
        assert_eq!(dst_lent.pointed(ReservedTag::Code.tag(), &k_code_ptr).expect("pointed"), Some(k_code));
        assert_eq!(dst_lent.get(&k_drive).expect("get drive").expect("drive present").bytes, drive_payload.as_slice());
        assert_eq!(std::fs::read(dst_shelf.join(tc.hex().as_str())).expect("installed manifest"), manifest_bytes.as_slice());

        // The range path can have no decoded batches at all. It must still
        // identify and check the directory in the cached segment receipts.
        let wire = std::fs::read(&bundle_path).expect("read bundle for range plan");
        let prefix = parse_bundle_prefix_checked(&wire, None, StoreBundleLimits::DEFAULT, heap.shared())
            .expect("verified bundle prefix");
        let (plan, keys) = plan_missing_against_store(&dst_lent, tc, Some(&dst_shelf), &prefix, heap.shared())
            .expect("cached plan");
        assert_eq!(plan.missing_segments, 0);
        let cached = commit_verified_sysroot(
            &dst_lent, tc, Some(&dst_shelf), None,
            CommitSummary {
                header: prefix.header, wire_bytes: 0, bytes_saved_via_range: plan.bytes_saved_via_range,
                segments_fetched: 0, segments_cached: plan.cached_segments,
                verified_bundle_receipt: None, cached_pin_keys: &keys,
            },
            &[],
        ).expect("reuse cached directory");
        assert_eq!(cached.imported_shards, fetched.imported_shards);
        global::assert_toolchain_hit(&dst_lent, heap);

        // Local physical placement must not change the portable graph. This
        // also exercises the owned command path and reopening its publication.
        global::upgrade_toolchain(dst_lent, tc, cached.imported_shards.expect("directory key")).expect("upgrade imported shards");
        let reopened = dst_home
            .open_store(&Settings::default(), Facts { boot: Some(1), nonce: 203 }, alloc)
            .expect("reopen extent store");
        global::assert_toolchain_hit(&reopened, heap);
        let repacked = pack_sysroot_from_lent(
            &reopened, tc, target, "release", Some(&dst_shelf), &tmp_base.join("repacked.bzex01"), alloc,
        ).expect("repack toolchain with extents");
        assert_eq!(repacked.summary.digest, packed.summary.digest);

        // 4. CONTROL 1: wrong `--sha256` fails BEFORE touching destination store or shelf.
        let bad_home = Home::of(&cx, &fs, Some(HomeRoot::UserHome("/sysroot-bad-sha"))).expect("bad home");
        let bad_lent = bad_home
            .open_store(&Settings::default(), Facts { boot: Some(1), nonce: 303 }, alloc)
            .expect("bad store");
        let mut wrong_sha = bundle_sha256;
        wrong_sha[0] ^= 0xFF;
        let sha_err = fetch_sysroot_file_into_lent(
            &bad_lent,
            tc,
            target,
            "release",
            Some(packed.summary.digest),
            Some(wrong_sha),
            Some(&bad_shelf),
            None,
            &bundle_path,
            4,
            heap,
        )
        .expect_err("wrong sha256 must fail");
        match sha_err {
            SysrootError::Sha256Mismatch { .. } => {}
            other => {
                let shown = format!("{other}");
                bstd::error::ignored(other, TestIgnore::UnexpectedInAssert);
                panic!("expected Sha256Mismatch, got: {shown}");
            }
        }
        assert!(!bad_lent.has_root(RootName::toolchain(tc).as_str()));
        assert!(!bad_shelf.exists());

        // 5. CONTROL 2: tampered byte in `.bzex01` fails cleanly and leaves destination untouched.
        let mut raw = std::fs::read(&bundle_path).expect("read bundle");
        let last = raw.len() - 1;
        raw[last] ^= 0x80;
        let bad_path = tmp_base.join("tampered.bzex01");
        std::fs::write(&bad_path, &raw).expect("write tampered");
        let tamper_err = fetch_sysroot_file_into_lent(
            &bad_lent,
            tc,
            target,
            "release",
            Some(packed.summary.digest),
            None,
            Some(&bad_shelf),
            None,
            &bad_path,
            4,
            heap,
        )
        .expect_err("tampered bundle must be rejected");
        match tamper_err {
            SysrootError::Bundle(_) => {}
            other => {
                let shown = format!("{other}");
                bstd::error::ignored(other, TestIgnore::UnexpectedInAssert);
                panic!("expected Bundle error, got: {shown}");
            }
        }
        assert!(!bad_lent.has_root(RootName::toolchain(tc).as_str()));
        assert!(bad_lent.get(&k_span).expect("probe span").is_none());
        assert!(!bad_shelf.exists());

        // Valid BLPS and BZEX01 digests cannot rescue a missing generation
        // or modified shard. Re-seal each invalid graph and pin its real digest.
        let pin = tc.hex();
        let meta = StoreBundleMeta {
            namespace: Namespace::PUBLIC, toolchain: pin.as_str(), target: target.as_str(), cfg: "release",
        };
        let original = src_lent.get(&CasKey(generation)).expect("get generation")
            .expect("source generation").bytes;
        let mut damaged = original.to_vec();
        let last = damaged.len() - 1;
        damaged[last] ^= 1;
        let mut wrong_directory = directory.clone();
        wrong_directory[0] ^= 1;
        let directory_ref = RecordRef { key: global::transport_key(&directory), tag: SHARD_DIRECTORY_TAG };
        let generation_ref = RecordRef { key: generation, tag: ReservedTag::Drive.tag() };
        drop(bad_lent);
        for (nonce, records) in [
            (304, std::vec![(directory_ref, directory.as_slice())]),
            (305, std::vec![(directory_ref, directory.as_slice()), (generation_ref, damaged.as_slice())]),
            (306, std::vec![(generation_ref, original)]),
            (307, std::vec![(directory_ref, wrong_directory.as_slice()), (generation_ref, original)]),
        ] {
            // A rejected command drops its private puts. Reopen to verify no
            // failed import published roots or dependencies for the next one.
            let bad_lent = bad_home.open_store(&Settings::default(), Facts { boot: Some(1), nonce }, alloc)
                .expect("reopen failed import");
            assert!(bad_lent.roots().is_empty());
            let mut segment = std::vec::Vec::new_in(alloc);
            seal_segment(Namespace::PUBLIC, &records, &mut segment).expect("seal invalid graph");
            let mut bundle = OwnVec::new_in(alloc);
            let summary = pack_store_bundle(meta, &[segment.as_slice()], &mut bundle, alloc).expect("pack invalid graph");
            std::fs::write(&bad_path, bundle.as_slice()).expect("write invalid graph");
            let error = fetch_sysroot_file_into_lent(
                &bad_lent, tc, target, "release", Some(summary.digest), None, None, None, &bad_path, 2, heap,
            ).expect_err("reject invalid shard graph");
            assert!(matches!(error, SysrootError::GlobalShard(_)), "{error}");
            assert!(bad_lent.roots().is_empty());
            assert!(!bad_lent.has_pending_roots());
        }

        let _ = std::fs::remove_dir_all(&tmp_base);
    }

    #[test]
    fn sysroot_range_pull_skips_cached_segments_falls_back_on_200_and_rejects_tamper() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let shared = heap.shared();
        let io = Io::simulated(SimWorld::new(2041, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("root cx");
        let fs = io.need_fs().expect("fs");
        let target = TargetTriple::Aarch64AppleDarwin;
        let tc = ToolchainId([0x42; 32]);
        let pin_hex = tc.hex();

        // Build a 5-segment BZEX01 bundle where each segment has distinct, large-enough payloads
        // so that skipping 4 of 5 segments saves >> 50% of wire bytes.
        let mut raw_segments: std::vec::Vec<std::vec::Vec<u8, Alloc<'static>>> = std::vec::Vec::new();
        let mut seg_keys: std::vec::Vec<CasKey> = std::vec::Vec::new();
        for seg_idx in 0..5usize {
            let mut recs: std::vec::Vec<(RecordRef, std::vec::Vec<u8>)> = std::vec::Vec::new();
            for rec_i in 0..4usize {
                let mut payload = std::vec::Vec::with_capacity(4096);
                for b in 0..1024u32 {
                    payload.extend_from_slice(&((seg_idx as u32) * 100_000 + (rec_i as u32) * 2_000 + b).to_le_bytes());
                }
                let key = ContentId::of("range sysroot test rec", &payload[..32]);
                if rec_i == 0 {
                    seg_keys.push(CasKey(key));
                }
                recs.push((RecordRef { key, tag: SpanTable::TAG }, payload));
            }
            let refs: std::vec::Vec<(RecordRef, &[u8])> = recs.iter().map(|(r, p)| (*r, p.as_slice())).collect();
            let mut sealed = std::vec::Vec::new_in(alloc);
            seal_segment(Namespace::PUBLIC, &refs, &mut sealed).expect("seal segment");
            raw_segments.push(sealed);
        }

        // First bundle: 4 of the 5 segments (simulating a previously installed sysroot).
        let meta = StoreBundleMeta {
            namespace: Namespace::PUBLIC,
            toolchain: pin_hex.as_str(),
            target: target.as_str(),
            cfg: "release",
        };
        let mut bundle_v1 = OwnVec::new_in(alloc);
        let seg_refs_v1: std::vec::Vec<&[u8]> = raw_segments[..4].iter().map(|s| s.as_slice()).collect();
        let sum_v1 = pack_store_bundle(meta, &seg_refs_v1, &mut bundle_v1, alloc).expect("pack v1");

        // Second bundle: all 5 segments (incremental upgrade: 80% already cached in store!).
        let mut bundle_v2 = OwnVec::new_in(alloc);
        let seg_refs_v2: std::vec::Vec<&[u8]> = raw_segments.iter().map(|s| s.as_slice()).collect();
        let sum_v2 = pack_store_bundle(meta, &seg_refs_v2, &mut bundle_v2, alloc).expect("pack v2");
        let header = inspect_store_bundle(bundle_v2.as_slice()).expect("v2 header");
        let dir_len = bundle_prefix_len(&header).expect("v2 prefix");

        let home = Home::of(&cx, &fs, Some(HomeRoot::UserHome("/sysroot-range"))).expect("home");
        let lent = home
            .open_store(&Settings::default(), Facts { boot: Some(1), nonce: 404 }, alloc)
            .expect("store");

        // 1. Cold empty store: skips Range probe and runs single-GET stream (`range_calls == 0`).
        let mut range_calls = 0usize;
        let mut full_calls = 0usize;
        let cold = fetch_sysroot_with_range_probe(
            &lent,
            tc,
            target,
            "release",
            Some(sum_v1.digest),
            None,
            None,
            None,
            2,
            shared,
            "https://example.test/v1.bzex01",
            |_, _| {},
            |_, _| {
                range_calls += 1;
                unreachable!("empty store must skip range probe")
            },
            || {
                full_calls += 1;
                Ok(bundle_v1.as_slice().to_vec())
            },
            |bytes, decoder, sha256, on_raw| {
                sha256.update(&bytes);
                decoder.feed_raw_segments(&bytes, &mut *on_raw).map_err(SysrootError::Bundle)?;
                Ok(())
            },
        )
        .expect("cold fetch v1");
        assert_eq!(range_calls, 0);
        assert_eq!(full_calls, 1);
        assert_eq!(cold.segments_fetched, 4);
        assert_eq!(cold.segments_cached, 0);
        assert_eq!(cold.bytes_saved_via_range, 0);

        // 2. Warm store upgrading v1 -> v2 (4 of 5 segments cached): fetches ONLY the 1 missing segment!
        let mut v2_range_calls = 0usize;
        let mut v2_full_calls = 0usize;
        let inc = fetch_sysroot_with_range_probe(
            &lent,
            tc,
            target,
            "release",
            Some(sum_v2.digest),
            None,
            None,
            None,
            2,
            shared,
            "https://example.test/v2.bzex01",
            |_, _| {},
            |start, end| {
                v2_range_calls += 1;
                // Cap initial probe to exact header + directory so the missing segment is fetched
                // by a dedicated Range slice (proving partial-segment range transfer end-to-end).
                let cap = if start == 0 {
                    dir_len
                } else {
                    end
                };
                let slice_end = (cap.min(end) as usize).min(bundle_v2.len());
                Ok(RangeResponse::Partial {
                    bytes: bundle_v2.as_slice()[start as usize..slice_end].to_vec(),
                    etag: Some("\"etag-v2\"".to_owned()),
                    total_len: Some(bundle_v2.len() as u64),
                })
            },
            || {
                v2_full_calls += 1;
                Ok(bundle_v2.as_slice().to_vec())
            },
            |bytes, decoder, sha256, on_raw| {
                sha256.update(&bytes);
                decoder.feed_raw_segments(&bytes, &mut *on_raw).map_err(SysrootError::Bundle)?;
                Ok(())
            },
        )
        .expect("incremental range fetch v2");
        assert_eq!(v2_full_calls, 0, "warm store must not fall back to full GET when server supports 206");
        assert_eq!(v2_range_calls, 2, "1 prefix probe + 1 coalesced missing segment range");
        assert_eq!(inc.segments_cached, 4);
        assert_eq!(inc.segments_fetched, 1);
        assert!(inc.bytes_saved_via_range > 0, "must report exact bytes saved via HTTP Range");
        assert!(
            inc.wire_bytes < bundle_v2.len() as u64 / 2,
            "incremental pull must transfer << full bundle: wire={} full={}",
            inc.wire_bytes,
            bundle_v2.len()
        );
        assert!(lent.get(&seg_keys[4]).expect("get new segment key").is_some());

        // 3. Re-running on an up-to-date store downloads ZERO segment ranges (100% cached).
        let mut noop_ranges = 0usize;
        let noop = fetch_sysroot_with_range_probe(
            &lent,
            tc,
            target,
            "release",
            None,
            None,
            None,
            None,
            2,
            shared,
            "https://example.test/v2.bzex01",
            |_, _| {},
            |start, end| {
                noop_ranges += 1;
                let slice_end = (end.min(dir_len) as usize).min(bundle_v2.len());
                Ok(RangeResponse::Partial {
                    bytes: bundle_v2.as_slice()[start as usize..slice_end].to_vec(),
                    etag: Some("\"etag-v2\"".to_owned()),
                    total_len: Some(bundle_v2.len() as u64),
                })
            },
            || -> Result<std::vec::Vec<u8>, SysrootError> { unreachable!("up-to-date store must not open full GET") },
            |_, _, _, _| unreachable!("up-to-date store must not stream full GET"),
        )
        .expect("up-to-date range fetch");
        assert_eq!(noop_ranges, 1, "only prefix probe should run when 100% cached");
        assert_eq!(noop.segments_fetched, 0);
        assert_eq!(noop.segments_cached, 5);
        assert!(noop.bytes_saved_via_range > 0);

        // 4. Server returning 200 OK on Range probe falls back cleanly to single-GET stream.
        let fallback_200 = fetch_sysroot_with_range_probe(
            &lent,
            tc,
            target,
            "release",
            Some(sum_v2.digest),
            None,
            None,
            None,
            2,
            shared,
            "https://example.test/v2-no-range.bzex01",
            |_, _| {},
            |_, _| Ok(RangeResponse::FullStream(bundle_v2.as_slice().to_vec())),
            || unreachable!("200 OK response stream should be reused directly"),
            |bytes, decoder, sha256, on_raw| {
                sha256.update(&bytes);
                decoder.feed_raw_segments(&bytes, &mut *on_raw).map_err(SysrootError::Bundle)?;
                Ok(())
            },
        )
        .expect("200 OK fallback");
        assert_eq!(fallback_200.segments_fetched, 5);
        assert_eq!(fallback_200.bytes_saved_via_range, 0);

        // 4b. After step 4 verified v2 whole (storing graph root and wire SHA-256 receipt), an
        //     explicit `--digest` + `--sha256` re-run proves both pins and downloads ZERO segment ranges!
        let v2_sha = blaze_sha256::digest(bundle_v2.as_slice());
        let mut pinned_ranges = 0usize;
        let pinned_noop = fetch_sysroot_with_range_probe(
            &lent,
            tc,
            target,
            "release",
            Some(sum_v2.digest),
            Some(v2_sha),
            None,
            None,
            2,
            shared,
            "https://example.test/v2-pinned.bzex01",
            |_, _| {},
            |start, end| {
                pinned_ranges += 1;
                let slice_end = (end.min(dir_len) as usize).min(bundle_v2.len());
                Ok(RangeResponse::Partial {
                    bytes: bundle_v2.as_slice()[start as usize..slice_end].to_vec(),
                    etag: Some("\"etag-v2\"".to_owned()),
                    total_len: Some(bundle_v2.len() as u64),
                })
            },
            || -> Result<std::vec::Vec<u8>, SysrootError> {
                unreachable!("already-verified pinned bundle must not re-download")
            },
            |_, _, _, _| unreachable!("already-verified pinned bundle must not re-stream"),
        )
        .expect("pinned noop");
        assert_eq!(pinned_ranges, 1);
        assert_eq!(pinned_noop.segments_fetched, 0);
        assert_eq!(pinned_noop.segments_cached, 5);

        // 5. Tampered 1-bit range response is rejected BEFORE touching ~/.blaze/store!
        let home_tamper = Home::of(&cx, &fs, Some(HomeRoot::UserHome("/sysroot-range-tamper"))).expect("tamper home");
        let lent_tamper = home_tamper
            .open_store(&Settings::default(), Facts { boot: Some(1), nonce: 505 }, alloc)
            .expect("tamper store");
        // Seed store with v1 so it is warm and requests v2's 5th segment via Range.
        let _ = fetch_sysroot_with_range_probe(
            &lent_tamper,
            tc,
            target,
            "release",
            None,
            None,
            None,
            None,
            2,
            shared,
            "https://example.test/v1.bzex01",
            |_, _| {},
            |_, _| unreachable!("cold seed"),
            || Ok(bundle_v1.as_slice().to_vec()),
            |bytes, decoder, sha256, on_raw| {
                sha256.update(&bytes);
                decoder.feed_raw_segments(&bytes, &mut *on_raw).map_err(SysrootError::Bundle)?;
                Ok(())
            },
        )
        .expect("seed tamper store");
        let err = fetch_sysroot_with_range_probe(
            &lent_tamper,
            tc,
            target,
            "release",
            None,
            None,
            None,
            None,
            2,
            shared,
            "https://example.test/v2-tampered.bzex01",
            |_, _| {},
            |start, end| {
                if start == 0 {
                    Ok(RangeResponse::Partial {
                        bytes: bundle_v2.as_slice()[..dir_len as usize].to_vec(),
                        etag: Some("\"etag-v2\"".to_owned()),
                        total_len: Some(bundle_v2.len() as u64),
                    })
                } else {
                    let mut slice = bundle_v2.as_slice()[start as usize..end as usize].to_vec();
                    let last = slice.len() - 1;
                    slice[last] ^= 0x01;
                    Ok(RangeResponse::Partial {
                        bytes: slice,
                        etag: Some("\"etag-v2\"".to_owned()),
                        total_len: Some(bundle_v2.len() as u64),
                    })
                }
            },
            || -> Result<std::vec::Vec<u8>, SysrootError> {
                unreachable!("tampered 206 must fail loudly, never fall back")
            },
            |_, _, _, _| unreachable!("tampered 206 must fail loudly"),
        )
        .expect_err("1-bit tampered range segment must be rejected");
        match err {
            SysrootError::Bundle(_) => {}
            other => {
                let shown = format!("{other}");
                bstd::error::ignored(other, TestIgnore::UnexpectedInAssert);
                panic!("expected Bundle error on tampered range, got: {shown}");
            }
        }
        assert!(
            lent_tamper.get(&seg_keys[4]).expect("probe rejected seg").is_none(),
            "rejected range segment must write zero bytes to store"
        );
    }
}
