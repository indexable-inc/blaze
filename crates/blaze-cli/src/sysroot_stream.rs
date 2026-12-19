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
//! With BLAZE_SHARD_UNITS, supply --digest or --sha256 for the HTTPS sysroot.
//! The shard signatures cover their own extents, so the companion stream needs
//! its own trusted pin. An explicit --file selects a local companion.

#[cfg(feature = "fetch")]
#[path = "remote_shards.rs"]
pub(crate) mod remote_shards;

use core::fmt;
use core::sync::atomic::{AtomicBool, Ordering};
use core::time::Duration;
use std::io::{Read as _, Write as _};
use std::path::{Path, PathBuf};

use blaze_build_script::guarded::GuardedVec;
use blaze_cas::Key as CasKey;
use blaze_cas::plain::{Lent, LentError, Namespace, seal_segment};
use blaze_cli_spec::blaze_app::BLAZE_APP;
use blaze_core::Driver;
use blaze_core::chan;
use blaze_ids::ContentId;
use blaze_ids::extent::ExtentId;
use blaze_keyed::exec::RecordRef;
use blaze_keyed::kind::{ReservedTag, Tag, TagReach};
use blaze_keyed::store::StoreError;
use blaze_own::{Alloc, Heap, SharedAlloc, Vec as OwnVec};
#[cfg(any(feature = "fetch", test))]
use bstd::int::Cast;
use blaze_remote::store_bundle::{
    BundleDirEntry, EXECUTABLE_PAGE_TAG, SHELF_RECORD_MAGIC, StoreBundleError, StoreBundleExpect,
    StoreBundleHeader, StoreBundleLimits, StoreBundleMeta, StoreBundleSummary, StreamBundleDecoder,
    decode_shelf_record, pack_startup_store_bundle, pack_store_bundle, shelf_record_key,
    verify_stream_segment,
};
#[cfg(any(feature = "fetch", test))]
use blaze_remote::store_bundle::{
    BundlePrefix, RangePullPlan, bundle_prefix_len, inspect_store_bundle,
    parse_bundle_prefix_checked, plan_missing_segment_ranges, validate_bundle_header,
    verify_and_decode_range_segment,
};
use blaze_sha256::Sha256;
use blaze_toolchain::shelf::{MOST_MANIFEST, MOST_PACK};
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
use crate::store::roots::{RootError, RootName, toolchain_keys};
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
    #[cfg(feature = "fetch")]
    SupersededStreamError,
    RepairingRoot,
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
            #[cfg(feature = "fetch")]
            SysrootIgnore::SupersededStreamError => "superseded-stream-error: the signed shard failure takes precedence over the concurrent sysroot stream failure",
            SysrootIgnore::RepairingRoot => "repairing-root: the missing toolchain edge triggers a rebuild of the root from intact pins",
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
    GlobalShard(&'static str),
    RemoteShard(blaze_fetch::shard_cas::RemoteShardError),
    ReadExtent(blaze_cas::plain::ExtentError),
    ShelfManifest(blaze_toolchain::record::RecordRefused),
    IndexSize { what: &'static str, why: core::num::TryFromIntError },
    ShelfInvalid { digest: [u8; 32], what: &'static str },
    SealSegment(StoreError),
    Bundle(StoreBundleError),
    Sha256Mismatch { expected: [u8; 32], actual: [u8; 32] },
    InvalidReleasesUrl { url: std::string::String },
    #[cfg(feature = "fetch")]
    InvalidFetchUrl { url: std::string::String },
    InvalidHexDigest { flag: &'static str, why: blaze_hex::DecodeError },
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
            Self::GlobalShard(what) => write!(f, "sysroot global shard: {what}"),
            Self::RemoteShard(why) => write!(f, "signed shard CAS: {why:?}"),
            Self::ReadExtent(why) => write!(f, "reading sysroot shard extent: {why}"),
            Self::ShelfManifest(why) => write!(f, "invalid sysroot shelf manifest: {why}"),
            Self::IndexSize { what, why } => write!(f, "sysroot {what} exceeds the index size: {why}"),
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
            Self::InvalidHexDigest { flag, why } => {
                write!(f, "invalid `{flag}`: expected 64 lowercase hexadecimal characters ({why})")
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
    blaze_hex::decode_lower_array(text.as_bytes()).map_err(|why| SysrootError::InvalidHexDigest { flag, why })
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
) -> Result<Vec<u8>, SysrootError> {
    let total_bytes = pointers.len().checked_mul(2)
        .and_then(|n| n.checked_add(cas_keys.len()))
        .and_then(|n| n.checked_add(shelf_ids.len()))
        .and_then(|n| n.checked_mul(32))
        .and_then(|n| n.checked_add(44))
        .filter(|&n| isize::try_from(n).is_ok())
        .ok_or_else(|| SysrootError::GlobalShard("segment membership length overflow"))?;
    let mut buf = Vec::with_capacity(total_bytes);
    buf.extend_from_slice(&seg_digest.0);
    for count in [cas_keys.len(), pointers.len(), shelf_ids.len()] {
        let count32 = u32::try_from(count)
            .map_err(|why| SysrootError::IndexSize { what: "segment membership count", why })?;
        buf.extend_from_slice(&count32.to_le_bytes());
    }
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
    Ok(buf)
}

#[cfg(any(feature = "fetch", test))]
fn decode_segment_membership(
    seg_digest: &ExtentId,
    bytes: &[u8],
) -> Option<(std::vec::Vec<CasKey>, std::vec::Vec<(CasKey, CasKey)>, std::vec::Vec<[u8; 32]>)> {
    if bytes.len() < 44 || bytes[0..32] != seg_digest.0 {
        return None;
    }
    let cas_count = usize::try_from(u32::from_le_bytes([bytes[32], bytes[33], bytes[34], bytes[35]])).ok()?;
    let ptr_count = usize::try_from(u32::from_le_bytes([bytes[36], bytes[37], bytes[38], bytes[39]])).ok()?;
    let shelf_count = usize::try_from(u32::from_le_bytes([bytes[40], bytes[41], bytes[42], bytes[43]])).ok()?;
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
    let mut words = bytes.get(44..)?.chunks_exact(32);
    for _ in 0..cas_count {
        cas_keys.push(key_of(words.next()?));
    }
    let mut pointers = std::vec::Vec::with_capacity(ptr_count);
    for _ in 0..ptr_count {
        let ptr_key = key_of(words.next()?);
        let tgt_key = key_of(words.next()?);
        pointers.push((ptr_key, tgt_key));
    }
    let mut shelf_ids = std::vec::Vec::with_capacity(shelf_count);
    for _ in 0..shelf_count {
        shelf_ids.push(<[u8; 32]>::try_from(words.next()?).ok()?);
    }
    if cas_keys.windows(2).any(|pair| pair[0] >= pair[1])
        || pointers.windows(2).any(|pair| pair[0].0 >= pair[1].0)
        || shelf_ids.windows(2).any(|pair| pair[0] >= pair[1])
    {
        return None;
    }
    Some((cas_keys, pointers, shelf_ids))
}

fn verify_shelf_pack(digest: [u8; 32], bytes: &[u8]) -> Result<(), SysrootError> {
    if u64::try_from(bytes.len()).map_err(|why| SysrootError::IndexSize { what: "pack length", why })? > MOST_PACK {
        return Err(SysrootError::ShelfInvalid { digest, what: "pack exceeds the shelf size limit" });
    }
    if blaze_toolchain::shelf::pack_digest(bytes) != Some(digest) {
        return Err(SysrootError::ShelfInvalid { digest, what: "shelf pack BLAKE3 footer mismatch" });
    }
    blaze_fetch::PackView::open_verified(bytes).map_err(|_| SysrootError::ShelfInvalid {
        digest, what: "malformed shelf pack",
    })?;
    Ok(())
}

fn read_shelf_file(dir: &Path, digest: [u8; 32], limit: u64) -> Result<Option<Vec<u8>>, SysrootError> {
    let path = dir.join(format!("{}", blaze_hex::Hex(&digest)));
    let file = match std::fs::File::open(&path) {
        Ok(file) => file,
        Err(why) if why.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(why) => return Err(SysrootError::Io {
            action: "opening shelf file", path: path.display().to_string(), why,
        }),
    };
    let read_error = |why| SysrootError::Io {
        action: "reading shelf file", path: path.display().to_string(), why,
    };
    let oversized = || SysrootError::ShelfInvalid { digest, what: "file exceeds the shelf size limit" };
    if file.metadata().map_err(read_error)?.len() > limit {
        return Err(oversized());
    }
    // Bound the read itself even if the file grows after the metadata check.
    let mut bytes = Vec::new();
    file.take(limit.saturating_add(1)).read_to_end(&mut bytes).map_err(read_error)?;
    if u64::try_from(bytes.len()).map_err(|why| SysrootError::IndexSize { what: "shelf file length", why })? > limit {
        return Err(oversized());
    }
    Ok(Some(bytes))
}

type VerifiedPacks = std::collections::BTreeMap<[u8; 32], u64>;

fn verified_pack_len(dir: &Path, digest: [u8; 32], verified: &mut VerifiedPacks) -> Result<Option<u64>, SysrootError> {
    if let Some(&len) = verified.get(&digest) {
        return Ok(Some(len));
    }
    let Some(bytes) = read_shelf_file(dir, digest, MOST_PACK)? else {
        return Ok(None);
    };
    verify_shelf_pack(digest, &bytes)?;
    let len = u64::try_from(bytes.len()).map_err(|why| SysrootError::IndexSize { what: "pack length", why })?;
    verified.insert(digest, len);
    Ok(Some(len))
}

/// Absence is a cache miss during planning and a hard error at publication.
fn missing_manifest_pack(
    dir: &Path,
    toolchain: ToolchainId,
    view: ToolchainView<'_>,
    verified: &mut VerifiedPacks,
) -> Result<Option<[u8; 32]>, SysrootError> {
    for row in view.crates() {
        if row.pack == toolchain.0 {
            return Err(SysrootError::ShelfInvalid { digest: row.pack, what: "manifest references itself" });
        }
        let Some(len) = verified_pack_len(dir, row.pack, verified)? else {
            return Ok(Some(row.pack));
        };
        if len != row.pack_len {
            return Err(SysrootError::ShelfInvalid { digest: row.pack, what: "pack length disagrees with manifest" });
        }
    }
    Ok(None)
}

fn missing_shelf_file(
    dir: &Path,
    toolchain: ToolchainId,
    ids: &[[u8; 32]],
    verified: &mut VerifiedPacks,
) -> Result<Option<[u8; 32]>, SysrootError> {
    for &digest in ids {
        if digest == toolchain.0 {
            let Some(bytes) = read_shelf_file(dir, digest, MOST_MANIFEST)? else {
                return Ok(Some(digest));
            };
            let view = ToolchainView::open(&bytes, toolchain).map_err(SysrootError::ShelfManifest)?;
            if let Some(missing) = missing_manifest_pack(dir, toolchain, view, verified)? {
                return Ok(Some(missing));
            }
        } else if verified_pack_len(dir, digest, verified)?.is_none() {
            return Ok(Some(digest));
        }
    }
    Ok(None)
}

#[cfg(unix)]
fn sync_shelf(dir: &Path) -> Result<(), SysrootError> {
    std::fs::File::open(dir).and_then(|file| file.sync_all()).map_err(|why| SysrootError::Io {
        action: "syncing toolchain shelf", path: dir.display().to_string(), why,
    })
}

/// Recover a segment's members only while its records, pointers and shelf files
/// are live. A live pointer says nothing about bundle membership of its target.
#[cfg(any(feature = "fetch", test))]
fn local_segment_cached_members<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    toolchain: ToolchainId,
    seg_digest: &ExtentId,
    shelf_dir: Option<&Path>,
    verified: &mut VerifiedPacks,
) -> Result<Option<SegmentMembers>, SysrootError> {
    let root = RootName::toolchain(toolchain);
    let read_error = |why| SysrootError::WalkStore { root, why };
    let receipt_key = segment_membership_key(seg_digest);
    let Some(rec) = lent.get(&receipt_key).map_err(read_error)? else {
        return Ok(None);
    };
    if rec.tag != ReservedTag::Drive.tag() {
        return Err(SysrootError::GlobalShard("wrong segment receipt tag"));
    }
    let (cas_keys, pointers, shelf_ids) = decode_segment_membership(seg_digest, rec.bytes)
        .ok_or_else(|| SysrootError::GlobalShard("malformed segment receipt"))?;
    let mut records = std::vec::Vec::with_capacity(cas_keys.len());
    for key in cas_keys {
        let Some(tag) = lent.tag_of(&key).map_err(read_error)? else {
            return Ok(None);
        };
        records.push((key, tag));
    }
    for (ptr_key, tgt_key) in &pointers {
        let pointed = match lent.pointed(ReservedTag::Code.tag(), ptr_key) {
            Ok(pointed) => pointed,
            Err(LentError::TargetGone { .. }) => return Ok(None),
            Err(why) => return Err(read_error(why)),
        };
        // A subsequent install can legitimately retarget a mutable code pointer.
        if pointed != Some(*tgt_key) {
            return Ok(None);
        }
    }
    if let Some(dir) = shelf_dir {
        if missing_shelf_file(dir, toolchain, &shelf_ids, verified)?.is_some() {
            return Ok(None);
        }
    }
    Ok(Some(SegmentMembers { records, pointers, shelf_ids, receipt: Some(receipt_key) }))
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
    publish_file(dst, bytes, |part, path| std::fs::rename(part, path))
}

fn publish_file(
    dst: &Path,
    bytes: &[u8],
    publish: impl FnOnce(&Path, &Path) -> std::io::Result<()>,
) -> Result<(), SysrootError> {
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
    publish(&part_path, dst).map_err(|why| {
        if let Err(rm_err) = std::fs::remove_file(&part_path) {
            bstd::error::ignored(rm_err, SysrootIgnore::CleanupPartFile);
        }
        SysrootError::Io {
            action: "publishing file",
            path: dst.display().to_string(),
            why,
        }
    })
}

/// A private home is the local compiler's trust boundary. A relocatable
/// distribution must additionally authenticate its image against local pins.
pub(crate) struct StdPaths {
    local: Option<PathBuf>,
    bundled: Vec<PathBuf>,
    scope: ContentId,
    pins: Option<String>,
}

pub(crate) struct StdImage {
    pub(crate) bundled: bool,
    pub(crate) expires: Option<u64>,
    pub(crate) mapping: blaze_core::Mapping,
    pub(crate) index: blaze_build::compiled_world::ToolchainShard,
}

impl StdPaths {
    const DOMAIN: &'static [u8] = b"blaze std shard 1\0";

    pub(crate) fn discover(triple: &str, compiler: ContentId) -> Result<Self, SysrootError> {
        use blaze_paths::env_vars::{BLAZE_HOME, HOME};
        #[cfg(windows)]
        let roots = [HOME, blaze_paths::env_vars::USERPROFILE, blaze_paths::env_vars::LOCALAPPDATA];
        #[cfg(not(windows))]
        let roots = [HOME];
        let home = std::env::var_os(BLAZE_HOME).filter(|v| !v.is_empty()).map(PathBuf::from)
            .or_else(|| roots.into_iter().find_map(|key| std::env::var_os(key).filter(|v| !v.is_empty()))
                .map(|dir| PathBuf::from(dir).join(blaze_paths::ROOT)));
        let exe = std::env::current_exe().map_err(|why| SysrootError::Io {
            action: "locating bundled std shards", path: "current_exe".into(), why,
        })?;
        let mut paths = Self::new(home.as_deref(), &exe, triple, compiler)?;
        paths.pins = match std::env::var_os("BLAZE_SHARD_PUBLIC_KEYS") {
            Some(keys) => Some(keys.into_string().map_err(|_| SysrootError::GlobalShard("invalid BLAZE_SHARD_PUBLIC_KEYS"))?),
            None => None,
        };
        Ok(paths)
    }

    pub(crate) fn new(home: Option<&Path>, exe: &Path, triple: &str, compiler: ContentId) -> Result<Self, SysrootError> {
        let (name, scope) = Self::identity(triple, compiler)?;
        if home.map_or(false, |dir| !dir.is_absolute()) {
            return Err(SysrootError::GlobalShard("std shard home must be absolute"));
        }
        let local = home.map(|dir| dir.join("toolchain").join(&name));
        let mut bundled = Vec::new();
        if let Some(dir) = exe.parent() {
            for root in dir.parent().into_iter().chain([dir]) {
                bundled.push(root.join("share/blaze").join(&name));
            }
        }
        Ok(Self { local, bundled, scope, pins: None })
    }

    fn identity(triple: &str, compiler: ContentId) -> Result<(String, ContentId), SysrootError> {
        if triple.is_empty() || !triple.bytes().all(|b| b.is_ascii_alphanumeric() || b"-_.".contains(&b)) {
            return Err(SysrootError::GlobalShard("invalid std shard target"));
        }
        let pin = blaze_toolchain::PINNED;
        let target = ContentId::of("blaze target triple 1", triple.as_bytes());
        let scope = blaze_world::ToolchainCrate::shard_scope(pin, target, compiler);
        Ok((format!("std-{}-{triple}-{}.bzex01", blaze_hex::Hex(&compiler.0), pin.hex().as_str()), scope))
    }

    /// One artifact, hence one atomic rename. A trailer keeps all shard offsets
    /// relative to the start of the mapping. A distinct name prevents a truncated
    /// signed installation in the private home from becoming an unsigned build.
    #[cfg(feature = "fetch")]
    fn signed_artifact(
        triple: &str,
        compiler: ContentId,
        rows: &[(ContentId, ContentId, &[u8])],
        signer: &bstd::crypto::pqc::ed25519_sign::Ed25519SigningKey,
        expires: u64,
    ) -> Result<(String, Vec<u8>), SysrootError> {
        let (name, scope) = Self::identity(triple, compiler)?;
        let mut bytes = blaze_build::compiled_world::ToolchainShard::encode(scope, rows)
            .map_err(|_| SysrootError::GlobalShard("cannot encode signed std shard"))?;
        let expiry = expires.to_le_bytes();
        let signature = signer.sign_parts(&[Self::DOMAIN, &scope.0, &expiry, &bytes]);
        bytes.extend_from_slice(&expiry);
        bytes.extend_from_slice(&signature);
        Ok((format!("share/blaze/{name}.signed"), bytes))
    }

    fn read(&self, path: &Path, bundled: bool) -> Result<Option<StdImage>, SysrootError> {
        let envelope = path.with_extension("bzex01.signed");
        let signed = Self::regular_file(&envelope)?;
        let source = if signed {
            envelope.as_path()
        } else {
            // Never interpret an old detached installation as a local build.
            if Self::regular_file(&path.with_extension("bzex01.sig"))? {
                return Err(SysrootError::GlobalShard("detached std signature requires repacking as a signed envelope"));
            }
            if !Self::regular_file(path)? {
                return Ok(None);
            }
            if bundled {
                return Err(SysrootError::GlobalShard("bundled std shard is missing its signature"));
            }
            path
        };
        let mapping = blaze_core::Mapping::map_file(source).map_err(|why| SysrootError::Io {
            action: "mapping std shard", path: source.display().to_string(), why,
        })?;
        // A concurrent rename cannot change either slice of this mapping.
        let (image, expires) = if signed {
            let image_len = mapping.bytes().len().checked_sub(72)
                .ok_or_else(|| SysrootError::GlobalShard("truncated signed std shard"))?;
            let (image, trailer) = mapping.bytes().split_at(image_len);
            let keys = self.pins.as_deref()
                .ok_or_else(|| SysrootError::GlobalShard("signed std requires BLAZE_SHARD_PUBLIC_KEYS"))?;
            let (expiry, signature) = trailer.split_at(8);
            let expiry: &[u8; 8] = expiry.try_into().map_err(|_| SysrootError::GlobalShard("truncated std shard expiry"))?;
            let signature = signature.try_into().map_err(|_| SysrootError::GlobalShard("invalid std shard signature length"))?;
            let mut valid = false;
            for key in keys.split(',') {
                let pin = parse_hex_32("BLAZE_SHARD_PUBLIC_KEYS", key)?;
                valid = valid || bstd::crypto::ed25519::verify_parts(
                    &pin, &[Self::DOMAIN, &self.scope.0, expiry, image], &signature,
                ).is_ok();
            }
            if !valid {
                return Err(SysrootError::GlobalShard("untrusted std shard signature"));
            }
            let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)
                .map_err(|_| SysrootError::GlobalShard("invalid clock for signed std"))?;
            let expires = u64::from_le_bytes(*expiry);
            if now.as_secs() >= expires {
                return Err(SysrootError::GlobalShard("expired std shard"));
            }
            (image, Some(expires))
        } else {
            (mapping.bytes(), None)
        };
        let index = blaze_build::compiled_world::ToolchainShard::open(image, self.scope)
            .map_err(|_| SysrootError::GlobalShard("std shard manifest, scope or digest mismatch"))?;
        Ok(Some(StdImage { bundled, expires, mapping, index }))
    }

    fn regular_file(path: &Path) -> Result<bool, SysrootError> {
        match std::fs::symlink_metadata(path) {
            Ok(meta) if meta.is_file() => Ok(true),
            Ok(_) => Err(SysrootError::GlobalShard("std shard and signature must be regular files")),
            Err(why) if why.kind() == std::io::ErrorKind::NotFound => Ok(false),
            Err(why) => Err(SysrootError::Io {
                action: "checking std shard file", path: path.display().to_string(), why,
            }),
        }
    }

    pub(crate) fn load(&self) -> Result<Option<StdImage>, SysrootError> {
        if let Some(path) = &self.local {
            if let Some(image) = self.read(path, false)? {
                return Ok(Some(image));
            }
        }
        for path in &self.bundled {
            if let Some(image) = self.read(path, true)? {
                return Ok(Some(image));
            }
        }
        Ok(None)
    }

    pub(crate) fn persist(&self, rows: &[(ContentId, ContentId, &[u8])]) -> Result<(), SysrootError> {
        let path = self.local.as_deref().ok_or_else(|| SysrootError::GlobalShard("missing home for std shard"))?;
        if self.read(path, false)?.is_some() {
            return Ok(());
        }
        let bytes = blaze_build::compiled_world::ToolchainShard::encode(self.scope, rows)
            .map_err(|_| SysrootError::GlobalShard("cannot encode std shard"))?;
        // Link the synced inode without replacing another publisher's winner.
        // A crash may leave a .part sibling, never a partial destination.
        let mut won = false;
        publish_file(path, &bytes, |part, dst| {
            match std::fs::hard_link(part, dst) {
                Ok(()) => won = true,
                Err(why) if why.kind() == std::io::ErrorKind::AlreadyExists => {}
                Err(why) => return Err(why),
            }
            std::fs::remove_file(part)
        })?;
        if !won && self.read(path, false)?.is_none() {
            return Err(SysrootError::GlobalShard("concurrent std shard publication vanished"));
        }
        Ok(())
    }
}

#[cfg(test)]
#[test]
fn std_publication_ignores_interrupted_writes_and_preserves_the_winner() {
    let dir = std::env::temp_dir().join(format!("blaze-std-race-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let paths = StdPaths::new(Some(&dir), &dir.join("bin/blaze"), "test-target", ContentId([7; 32])).unwrap();
    let path = paths.local.as_ref().unwrap();
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    let part = path.with_extension(format!("bzex01.{}.0.part", std::process::id()));
    std::fs::write(&part, b"interrupted").unwrap();
    assert!(paths.load().unwrap().is_none());
    let id = ContentId([4; 32]);
    let barrier = std::sync::Barrier::new(2);
    let publish = |value: u8| {
        barrier.wait();
        paths.persist(&[(id, ContentId([value; 32]), &[value; 128])]).unwrap();
        let image = paths.load().unwrap().unwrap();
        let (generation, range) = image.index.lookup(id).unwrap();
        assert_eq!(&image.mapping.bytes()[range], &[generation.0[0]; 128]);
        generation
    };
    std::thread::scope(|scope| {
        let a = scope.spawn(|| publish(1));
        let b = scope.spawn(|| publish(2));
        assert_eq!(a.join().unwrap(), b.join().unwrap());
    });
    assert_eq!(std::fs::read(part).unwrap(), b"interrupted");
    let mut corrupt = std::fs::read(path).unwrap();
    *corrupt.last_mut().unwrap() ^= 1;
    write_atomic_exclusive(path, &corrupt).unwrap();
    let Err(error) = paths.load() else { panic!("loaded corrupt std shard") };
    bstd::error::ignored(error, crate::Ignore::AssertedFailure);
    let Err(error) = paths.persist(&[(id, id, b"replacement")]) else { panic!("replaced corrupt std shard") };
    bstd::error::ignored(error, crate::Ignore::AssertedFailure);
    std::fs::remove_dir_all(dir).unwrap();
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

/// Result of publishing a verified sysroot stream.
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

/// Pack and warm must agree on the whole graph. A pointer's newest target
/// can differ from the code key originally filed beside it in the index.
fn walk_toolchain<'a, D: Driver>(
    lent: &'a Lent<D, StoreAlloc>,
    toolchain: ToolchainId,
    target: TargetTriple,
    mut missing: impl FnMut(SysrootError) -> Result<(), SysrootError>,
    mut visit: impl FnMut(CasKey, CasKey, blaze_cas::plain::Lend<'a>) -> Result<(), SysrootError>,
) -> Result<(), SysrootError> {
    let root = RootName::toolchain(toolchain);
    let Some(at) = lent.root_named(root.as_str()) else {
        return Err(SysrootError::NoToolchainRecords { root, target: target.as_str() });
    };
    let Some(indexes) = toolchain_keys(lent, root, at, TagReach::Indexes).map_err(SysrootError::StoreRoot)? else {
        return missing(SysrootError::WalkMissing { root, key: at });
    };
    if indexes.is_empty() {
        return Err(SysrootError::NoToolchainRecords { root, target: target.as_str() });
    }
    for &raw in indexes {
        let index = CasKey(ContentId(raw));
        let Some(keys) = toolchain_keys(lent, root, index, TagReach::IndexKeys).map_err(SysrootError::StoreRoot)? else {
            missing(SysrootError::WalkMissing { root, key: index })?;
            continue;
        };
        for &raw in keys {
            let key = CasKey(ContentId(raw));
            let store = |why| SysrootError::WalkStore { root, why };
            let (resolved, record) = match lent.get(&key) {
                Ok(Some(record)) => (key, record),
                Ok(None) => {
                    missing(SysrootError::WalkMissing { root, key })?;
                    continue;
                }
                Err(LentError::PointerTag { .. }) => {
                    let code = match lent.pointed(ReservedTag::Code.tag(), &key) {
                        Ok(Some(code)) => code,
                        Ok(None) => {
                            missing(SysrootError::WalkMissing { root, key })?;
                            continue;
                        }
                        Err(why @ LentError::TargetGone { .. }) => {
                            missing(store(why))?;
                            continue;
                        }
                        Err(why) => return Err(store(why)),
                    };
                    let Some(record) = lent.get(&code).map_err(store)? else {
                        missing(SysrootError::WalkMissing { root, key: code })?;
                        continue;
                    };
                    (code, record)
                }
                Err(why) => return Err(store(why)),
            };
            visit(key, resolved, record)?;
        }
    }
    Ok(())
}

pub(crate) fn prepare_warm_toolchain<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    toolchain: ToolchainId,
    target: TargetTriple,
    cx: &Cx,
    err: &Out,
    heap: &'static Heap,
) -> Result<bool, CliError> {
    let fail = |why| CliError::Sysroot(blaze_own::Box::new_in(why, heap.alloc()));
    let root = RootName::toolchain(toolchain);
    let expected_base = lent.root_named(root.as_str());
    match walk_toolchain(lent, toolchain, target, Err, |_, _, _| Ok(())) {
        Ok(()) => return Ok(false),
        Err(SysrootError::NoToolchainRecords { .. }) => return Ok(true),
        Err(why @ SysrootError::WalkMissing { .. })
        | Err(why @ SysrootError::WalkStore { why: LentError::TargetGone { .. }, .. }) => {
            let reported = err.line(cx, format_args!("sysroot: {why}; rebuilding {}", root.as_str()));
            bstd::error::ignored(why, SysrootIgnore::RepairingRoot);
            reported?;
        }
        Err(why) => return Err(fail(why)),
    }
    // A normal save unions the broken indexes back in. Keep intact pins from
    // other projects and targets, including the current value of every pointer.
    // Only the repair pass may skip missing edges. Propagate all other errors.
    let mut keys = std::vec::Vec::new_in(*lent.alloc());
    let mut lost = 0usize;
    walk_toolchain(lent, toolchain, target, |gap| match gap {
        SysrootError::WalkMissing { .. }
        | SysrootError::WalkStore { why: LentError::TargetGone { .. }, .. } => {
            lost += 1;
            Ok(())
        }
        why => Err(why),
    }, |key, resolved, _| {
        keys.push(key);
        if key != resolved {
            keys.push(resolved);
        }
        Ok(())
    }).map_err(fail)?;
    keys.sort_unstable();
    keys.dedup();
    let mut indexes = std::vec::Vec::new_in(*lent.alloc());
    for chunk in keys.chunks(blaze_cas::plain::INDEX_KEYS_MOST) {
        indexes.push(lent.index(chunk).map_err(|why| fail(SysrootError::WalkStore { root, why }))?);
    }
    let reset = blaze_cas::plain::IndexedRootUnion { indexes: &indexes, added: &indexes, expected_base };
    lent.root_through_union(root.as_str(), reset, crate::store::roots::TOOLCHAIN_LIFE_NS)
        .map_err(|why| fail(SysrootError::WalkStore { root, why }))?;
    lent.commit().map_err(|why| fail(SysrootError::StoreCommit(why)))?;
    err.line(cx, format_args!("sysroot: removed {lost} missing references from {}", root.as_str()))?;
    Ok(true)
}

pub(crate) fn verify_warm_toolchain<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    toolchain: ToolchainId,
    target: TargetTriple,
    heap: &'static Heap,
) -> Result<(), CliError> {
    walk_toolchain(lent, toolchain, target, Err, |_, _, _| Ok(()))
        .map_err(|why| CliError::Sysroot(blaze_own::Box::new_in(why, heap.alloc())))
}

/// Walks every record reachable from `tool.<toolchain>` in `lent` (deduplicated, preserving code
/// pointers via `BZPT01`), embeds the required verified pinned toolchain shelf (`BZSH01`) from
/// `shelf_dir`, partitions into ~2 MiB canonical `BLPS` segments, packs into one deterministic
/// `BZEX01` bundle, and atomically writes `out_path`.
pub(crate) fn pack_sysroot_from_lent<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    toolchain: ToolchainId,
    target: TargetTriple,
    cfg: &str,
    shelf_dir: &Path,
    out_path: &Path,
    alloc: Alloc<'static>,
) -> Result<PackReport, SysrootError> {
    let root = RootName::toolchain(toolchain);
    let mut owned_envelopes: std::vec::Vec<(RecordRef, std::vec::Vec<u8>)> = std::vec::Vec::new();
    let mut borrowed_records: std::vec::Vec<(RecordRef, &[u8])> = std::vec::Vec::new();

    let mut indexed_keys = std::vec::Vec::new();
    let mut has_shard_pins = false;
    walk_toolchain(lent, toolchain, target, Err, |key, resolved, record| {
        indexed_keys.push(key);
        if key != resolved {
            let mut env = std::vec::Vec::with_capacity(6 + 32 + 32);
            env.extend_from_slice(&PTR_RECORD_MAGIC);
            env.extend_from_slice(&key.0.0);
            env.extend_from_slice(&resolved.0.0);
            owned_envelopes.push((
                RecordRef { key: pointer_record_key(&key.0.0), tag: ReservedTag::Drive.tag() },
                env,
            ));
            borrowed_records.push((RecordRef { key: resolved.0, tag: record.tag }, record.bytes));
            return Ok(());
        }
        if record.tag == CAS_EXTENT_TAG {
            let extent = lent.get_extent(key).map_err(SysrootError::ReadExtent)?
                .ok_or_else(|| SysrootError::WalkMissing { root, key })?;
            if !global::is_shard_extent(extent.spec) || !extent.verify_bytes() {
                return Err(SysrootError::GlobalShard("unsupported or corrupt toolchain extent"));
            }
            has_shard_pins = true;
            return Ok(());
        }
        if record.tag == ReservedTag::Drive.tag()
            && global::is_head_shard(record.bytes).map_err(SysrootError::GlobalShard)?
        {
            has_shard_pins = true;
            return Ok(());
        }
        if record.tag == SHARD_DIRECTORY_TAG || global::is_directory(record.bytes) {
            // Historical imports remain pinned but must still have a valid envelope.
            validate_directory(key.0, record.tag, record.bytes)?;
            has_shard_pins = true;
            return Ok(());
        }
        if is_segment_membership_record(key, record.tag, record.bytes)
            || is_bundle_sha256_record(key, record.tag, record.bytes)
        {
            return Ok(());
        }
        borrowed_records.push((RecordRef { key: resolved.0, tag: record.tag }, record.bytes));
        Ok(())
    })?;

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

    // Embed the required pinned toolchain shelf (manifest + referenced source pack blobs) so
    // brand-new installs work 100% offline with zero tar/xz and zero loose `.rs` files.
    let mut shelf_files = 0usize;
    let manifest_bytes = read_shelf_file(shelf_dir, toolchain.0, MOST_MANIFEST)?
        .ok_or_else(|| SysrootError::ShelfInvalid {
            digest: toolchain.0,
            what: "required toolchain manifest missing",
        })?;
    let view = ToolchainView::open(&manifest_bytes, toolchain).map_err(SysrootError::ShelfManifest)?;

    let mut manifest_env = std::vec::Vec::with_capacity(6 + 32 + manifest_bytes.len());
    manifest_env.extend_from_slice(&SHELF_RECORD_MAGIC);
    manifest_env.extend_from_slice(&toolchain.0);
    manifest_env.extend_from_slice(&manifest_bytes);
    owned_envelopes.push((
        RecordRef { key: shelf_record_key(&toolchain.0), tag: ReservedTag::Drive.tag() },
        manifest_env,
    ));
    shelf_files += 1;

    let mut packed = VerifiedPacks::new();
    for pack_id in view.crates().map(|c| c.pack) {
        if packed.contains_key(&pack_id) {
            continue;
        }
        let pack_bytes = read_shelf_file(shelf_dir, pack_id, MOST_PACK)?
            .ok_or_else(|| SysrootError::ShelfInvalid { digest: pack_id, what: "required pack missing" })?;
        verify_shelf_pack(pack_id, &pack_bytes)?;
        packed.insert(pack_id, u64::try_from(pack_bytes.len()).map_err(|why| SysrootError::IndexSize { what: "pack length", why })?);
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
    if let Some(digest) = missing_manifest_pack(shelf_dir, toolchain, view, &mut packed)? {
        return Err(SysrootError::ShelfInvalid { digest, what: "required pack missing" });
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
            startup_segments = u32::try_from(segments_owned.len())
                .map_err(|why| SysrootError::IndexSize { what: "startup segment count", why })?;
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
        if let Some(want_sha) = expected_sha256.filter(|want| actual_sha != *want) {
            return Err(SysrootError::Sha256Mismatch { expected: want_sha, actual: actual_sha });
        }
        if header.segment_count == 0 {
            return Err(SysrootError::EmptyBundle);
        }
        if u32::try_from(batches.len()) != Ok(header.segment_count) {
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
                at: Cast::<usize, u64>::widen(total),
            }));
        }
        batches.sort_unstable_by_key(|b| b.index);
        Ok(batches)
    })
}

/// Only ordinary code records can satisfy a pointer edge, regardless of cache state.
struct SegmentMembers {
    records: std::vec::Vec<(CasKey, Tag)>,
    pointers: std::vec::Vec<(CasKey, CasKey)>,
    shelf_ids: Vec<[u8; 32]>,
    receipt: Option<CasKey>,
}

mod closed_bundle {
    use super::{CasKey, Driver, Lent, ReservedTag, SegmentMembers, StoreAlloc, SysrootError, ToolchainId};
    use crate::store::roots::keep_toolchain;

    pub(super) struct ClosedBundle {
        pin_keys: std::vec::Vec<CasKey>,
        fresh_pointers: std::vec::Vec<(CasKey, CasKey)>,
    }

    impl ClosedBundle {
        pub(super) fn verify(
            cached_segments: &[SegmentMembers],
            fresh_segments: &[SegmentMembers],
            bundle_receipt: Option<CasKey>,
        ) -> Result<Self, SysrootError> {
            let segments = || cached_segments.iter().chain(fresh_segments);
            let mut tagged_records: std::vec::Vec<_> =
                segments().flat_map(|seg| seg.records.iter().copied()).collect();
            tagged_records.sort_unstable();
            tagged_records.dedup();
            if tagged_records.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                return Err(SysrootError::GlobalShard("conflicting tags for sysroot bundle record"));
            }
            if tagged_records.iter().any(|&(_, tag)| tag == ReservedTag::Pointer.tag()) {
                return Err(SysrootError::GlobalShard("pointer tag in sysroot ordinary records"));
            }
            let ordinary_records: std::vec::Vec<_> =
                tagged_records.iter().map(|&(key, _)| key).collect();
            let code_records: std::vec::Vec<_> = tagged_records
                .iter()
                .filter_map(|&(key, tag)| (tag == ReservedTag::Code.tag()).then_some(key))
                .collect();

            let edges = || segments().flat_map(|seg| &seg.pointers);
            let mut names: std::vec::Vec<_> = edges().map(|&(name, _)| name).collect();
            names.sort_unstable();
            if names.windows(2).any(|pair| pair[0] == pair[1])
                || names.iter().any(|name| ordinary_records.binary_search(name).is_ok())
            {
                return Err(SysrootError::GlobalShard("duplicate sysroot code pointer"));
            }
            for (_, target) in edges() {
                if code_records.binary_search(target).is_err() {
                    return Err(SysrootError::GlobalShard("code pointer target is outside the sysroot bundle"));
                }
            }

            let mut receipts: std::vec::Vec<_> =
                segments().filter_map(|seg| seg.receipt).chain(bundle_receipt).collect();
            receipts.sort_unstable();
            receipts.dedup();
            if receipts.iter().any(|key| {
                ordinary_records.binary_search(key).is_ok() || names.binary_search(key).is_ok()
            }) {
                return Err(SysrootError::GlobalShard("sysroot receipt key collides with bundle record or pointer"));
            }

            // Widen membership to the GC pin set only after checking every edge.
            let mut pin_keys = ordinary_records;
            pin_keys.extend(names);
            pin_keys.extend(receipts);
            pin_keys.sort_unstable();
            pin_keys.dedup();
            let fresh_pointers = fresh_segments.iter().flat_map(|seg| seg.pointers.iter().copied()).collect();
            Ok(Self { pin_keys, fresh_pointers })
        }

        pub(super) fn is_empty(&self) -> bool {
            self.pin_keys.is_empty()
        }

        pub(super) fn pin_count(&self) -> usize {
            self.pin_keys.len()
        }

        pub(super) fn install_pointers<D: Driver>(&self, lent: &Lent<D, StoreAlloc>) -> Result<(), SysrootError> {
            for (name, target) in &self.fresh_pointers {
                lent.point(ReservedTag::Code.tag(), name, target).map_err(SysrootError::StorePut)?;
            }
            Ok(())
        }

        pub(super) fn publish_toolchain_root<D: Driver>(
            &self,
            lent: &Lent<D, StoreAlloc>,
            toolchain: ToolchainId,
        ) -> Result<(), SysrootError> {
            let _root = keep_toolchain(lent, toolchain, &self.pin_keys, &[])
                .map_err(SysrootError::StoreRoot)?
                .ok_or_else(|| SysrootError::GlobalShard("missing toolchain root for installed records"))?;
            Ok(())
        }
    }
}

use closed_bundle::ClosedBundle;

/// Metadata passed to [`commit_verified_sysroot`] summarizing transfer accounting and membership.
struct CommitSummary {
    header: StoreBundleHeader,
    wire_bytes: u64,
    bytes_saved_via_range: u64,
    segments_fetched: u32,
    segments_cached: u32,
    verified_bundle_receipt: Option<[u8; 32]>,
    cached_segments: std::vec::Vec<SegmentMembers>,
    batches: Vec<VerifiedSegmentBatch>,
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

#[derive(Clone, Copy)]
enum ShardPolicy<'a> {
    Bundled,
    Signed { clock: &'a Clock, expires: Option<u64> },
}

impl ShardPolicy<'_> {
    fn check(self) -> Result<(), SysrootError> {
        if matches!(self, Self::Signed { clock, expires: Some(expiry) } if clock.wall().secs() >= expiry) {
            use blaze_fetch::shard_cas::{RemoteShardError, RemoteShardSecurityError};
            return Err(SysrootError::RemoteShard(RemoteShardError::Security(RemoteShardSecurityError::Expired)));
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
    summary: &CommitSummary,
    policy: ShardPolicy<'_>,
) -> Result<FetchReport, SysrootError> {
    policy.check()?;
    let mut fresh_segments = std::vec::Vec::with_capacity(summary.batches.len());
    let mut fresh_puts: std::vec::Vec<(CasKey, Tag, &[u8])> = std::vec::Vec::new();
    let mut shelf_manifest = None;
    let mut shelf_packs: std::vec::Vec<([u8; 32], &[u8])> = std::vec::Vec::new();
    let mut segment_receipts: std::vec::Vec<(CasKey, std::vec::Vec<u8>)> =
        std::vec::Vec::with_capacity(summary.batches.len());

    // A range pull can fetch a shard while the segment with its directory is
    // already local, or vice versa. Only receipts for this bundle count.
    let mut shards = ShardRecords::default();
    let mut installed = VerifiedPacks::new();
    let root = RootName::toolchain(toolchain);
    let read_error = |why| SysrootError::WalkStore { root, why };
    for seg in &summary.cached_segments {
        // Planning may precede a network fetch. Recheck the shelf before
        // publishing even when the entire bundle came from local receipts.
        if let Some(dir) = shelf_dir {
            if let Some(digest) = missing_shelf_file(dir, toolchain, &seg.shelf_ids, &mut installed)? {
                return Err(SysrootError::ShelfInvalid { digest, what: "cached shelf file missing" });
            }
        }
        for &(key, tag) in &seg.records {
            let held = match lent.get(&key).map_err(read_error)? {
                Some(held) => held,
                None => return Err(SysrootError::WalkMissing { root, key }),
            };
            if held.tag != tag {
                return Err(SysrootError::GlobalShard("cached sysroot record tag changed"));
            }
            if is_segment_membership_record(key, held.tag, held.bytes)
                || is_bundle_sha256_record(key, held.tag, held.bytes)
            {
                return Err(SysrootError::GlobalShard("cached sysroot record is a local receipt"));
            }
            shards.observe(key.0, held.tag, held.bytes)?;
        }
        for (name, target) in &seg.pointers {
            if lent.pointed(ReservedTag::Code.tag(), name).map_err(read_error)? != Some(*target) {
                return Err(SysrootError::GlobalShard("cached sysroot code pointer changed"));
            }
        }
        if let Some(key) = seg.receipt {
            if lent.tag_of(&key).map_err(read_error)? != Some(ReservedTag::Drive.tag()) {
                return Err(SysrootError::GlobalShard("missing or mistagged cached segment receipt"));
            }
        }
    }

    // Parse fresh batches purely first so closure rejection writes zero records.
    for batch in &summary.batches {
        let mut seg_records = std::vec::Vec::with_capacity(batch.records.len());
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
            if let Some((file_id, body)) = decode_shelf_record(rec.key, rec.tag, &rec.payload) {
                if file_id == toolchain.0 {
                    if u64::try_from(body.len()).map_err(|why| SysrootError::IndexSize { what: "manifest length", why })? > MOST_MANIFEST {
                        return Err(SysrootError::ShelfInvalid { digest: file_id, what: "manifest exceeds the shelf size limit" });
                    }
                    let view = ToolchainView::open(body, toolchain).map_err(SysrootError::ShelfManifest)?;
                    shelf_manifest = Some((body, view));
                } else {
                    verify_shelf_pack(file_id, body)?;
                    shelf_packs.push((file_id, body));
                }
                seg_shelf_ids.push(file_id);
                continue;
            }
            if rec.tag == ReservedTag::Drive.tag()
                && rec.payload.len() == 70
                && rec.payload[0..6] == PTR_RECORD_MAGIC
            {
                let ptr_key = key_of(&rec.payload[6..38]);
                if rec.key == pointer_record_key(&ptr_key.0.0) {
                    seg_pointers.push((ptr_key, key_of(&rec.payload[38..70])));
                    continue;
                }
            }
            fresh_puts.push((cas_key, rec.tag, rec.payload.as_slice()));
            seg_records.push((cas_key, rec.tag));
            seg_cas_keys.push(cas_key);
        }
        seg_records.sort_unstable();
        seg_records.dedup();
        seg_cas_keys.sort_unstable();
        seg_cas_keys.dedup();
        seg_pointers.sort_unstable();
        seg_shelf_ids.sort_unstable();
        seg_shelf_ids.dedup();
        let receipt = if !seg_cas_keys.is_empty() || !seg_pointers.is_empty() || !seg_shelf_ids.is_empty() {
            let receipt_key = segment_membership_key(&batch.extent);
            let receipt_bytes = encode_segment_membership(batch.extent, &seg_cas_keys, &seg_pointers, &seg_shelf_ids)?;
            segment_receipts.push((receipt_key, receipt_bytes));
            Some(receipt_key)
        } else {
            None
        };
        fresh_segments.push(SegmentMembers { records: seg_records, pointers: seg_pointers, shelf_ids: seg_shelf_ids, receipt });
    }

    let bundle_receipt = summary.verified_bundle_receipt.map(|_| bundle_sha256_key(&summary.header.digest));
    let closed = ClosedBundle::verify(&summary.cached_segments, &fresh_segments, bundle_receipt)?;
    let has_shelf = shelf_manifest.is_some() || !shelf_packs.is_empty();
    if closed.is_empty() && !has_shelf {
        return Err(SysrootError::EmptyBundle);
    }

    // Stage ordinary records privately only after bundle closure has been proved.
    // Always file fetched sysroot records under `Namespace::LOCAL`: never admit fetched
    // network bytes into `Namespace::PUBLIC` even on a `publish`-featured binary.
    for (cas_key, tag, payload) in fresh_puts {
        lent.put(&cas_key, Namespace::LOCAL, tag, payload)
            .map_err(SysrootError::StorePut)?;
    }

    // Validate the shard graph before installing pointers, writing receipts or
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

    closed.install_pointers(lent)?;
    for (receipt_key, receipt_bytes) in &segment_receipts {
        lent.put(receipt_key, Namespace::LOCAL, ReservedTag::Drive.tag(), receipt_bytes)
            .map_err(SysrootError::StorePut)?;
    }

    if let (Some(sha_key), Some(sha)) = (bundle_receipt, summary.verified_bundle_receipt) {
        let mut sha_payload = [0u8; 64];
        sha_payload[0..32].copy_from_slice(&summary.header.digest.0);
        sha_payload[32..64].copy_from_slice(&sha);
        lent.put(&sha_key, Namespace::LOCAL, ReservedTag::Drive.tag(), &sha_payload)
            .map_err(SysrootError::StorePut)?;
    }

    let mut shelf_files_installed = 0usize;
    if let Some(dir) = shelf_dir.filter(|_| has_shelf) {
        // The wire prioritizes the manifest. On disk it commits the shelf, so
        // every pack rename must succeed and be durable before it can appear.
        for (file_id, body) in shelf_packs {
            if verified_pack_len(dir, file_id, &mut installed)?.is_none() {
                write_atomic_exclusive(&dir.join(format!("{}", blaze_hex::Hex(&file_id))), body)?;
                installed.insert(file_id, u64::try_from(body.len()).map_err(|why| SysrootError::IndexSize { what: "pack length", why })?);
            }
            shelf_files_installed += 1;
        }
        if let Some((body, view)) = shelf_manifest {
            if let Some(digest) = missing_manifest_pack(dir, toolchain, view, &mut installed)? {
                return Err(SysrootError::ShelfInvalid { digest, what: "required pack missing" });
            }
            #[cfg(unix)]
            if !installed.is_empty() {
                sync_shelf(dir)?;
            }
            if let Some(bytes) = read_shelf_file(dir, toolchain.0, MOST_MANIFEST)? {
                ToolchainView::open(&bytes, toolchain).map_err(SysrootError::ShelfManifest)?;
            } else {
                write_atomic_exclusive(&dir.join(toolchain.hex().as_str()), body)?;
            }
            shelf_files_installed += 1;
        }
        #[cfg(unix)]
        sync_shelf(dir)?;
        #[cfg(not(unix))]
        let _unused_link = v2_toolchain_link;
        #[cfg(unix)]
        let needs_link = match v2_toolchain_link {
            Some(link_path) => !link_path.try_exists().map_err(|why| SysrootError::Io {
                action: "checking toolchain link", path: link_path.display().to_string(), why,
            })?,
            None => false,
        };
        #[cfg(unix)]
        if let (Some(link_path), true) = (v2_toolchain_link, needs_link) {
            if let Some(parent) = link_path.parent() {
                std::fs::create_dir_all(parent).map_err(|why| SysrootError::Io {
                    action: "creating toolchain link directory", path: parent.display().to_string(), why,
                })?;
            }
            if let Err(err) = std::os::unix::fs::symlink(dir, link_path) {
                if err.kind() != std::io::ErrorKind::AlreadyExists
                    || std::fs::read_link(link_path).map_err(|why| SysrootError::Io {
                        action: "reading concurrent toolchain link", path: link_path.display().to_string(), why,
                    })? != dir
                {
                    return Err(SysrootError::Io {
                        action: "creating toolchain link", path: link_path.display().to_string(), why: err,
                    });
                }
                bstd::error::ignored(err, SysrootIgnore::SymlinkExists);
            }
        }
    }

    if !closed.is_empty() {
        // A sysroot stream cannot replace signed selections, even on a CAS miss.
        if let (ShardPolicy::Bundled, Some(directory)) = (policy, imported) {
            directory.publish(lent).map_err(SysrootError::GlobalShard)?;
        }
        closed.publish_toolchain_root(lent, toolchain)?;
    }
    if !closed.is_empty() || lent.has_pending_roots() {
        policy.check()?;
        lent.commit().map_err(SysrootError::StoreCommit)?;
    }

    Ok(FetchReport {
        imported_shards: if matches!(policy, ShardPolicy::Bundled) { shards.directory.map(global::transport_key) } else { None },
        header: summary.header,
        records_installed: closed.pin_count(),
        shelf_files_installed,
        wire_bytes: summary.wire_bytes,
        bytes_saved_via_range: summary.bytes_saved_via_range,
        segments_fetched: summary.segments_fetched,
        segments_cached: summary.segments_cached,
    })
}

/// Streams a local `.bzex01` bundle file through [`StreamBundleDecoder`] + parallel `BZWC01`
/// workers. Defer publication until the concurrent signed batch has also verified.
#[expect(clippy::too_many_arguments, reason = "explicit file stream inputs and verified expectations")]
fn stage_sysroot_file(
    toolchain: ToolchainId,
    target: TargetTriple,
    cfg: &str,
    expected_digest: Option<ContentId>,
    expected_sha256: Option<[u8; 32]>,
    path: &Path,
    workers: usize,
    heap: &'static Heap,
) -> Result<CommitSummary, SysrootError> {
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
    Ok(CommitSummary {
        header,
        wire_bytes,
        bytes_saved_via_range: 0,
        segments_fetched,
        segments_cached: 0,
        verified_bundle_receipt: Some(actual_sha),
        cached_segments: Vec::new(),
        batches,
    })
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
    let decimal = |s: &str| {
        if s.bytes().all(|b| b.is_ascii_digit()) { s.parse::<u64>().ok() } else { None }
    };
    let first = decimal(first_str)?;
    let last = decimal(last_str)?;
    if last < first {
        return None;
    }
    let total = if total_str == "*" {
        None
    } else {
        let t = decimal(total_str)?;
        if last >= t {
            return None;
        }
        Some(t)
    };
    Some(ParsedContentRange { first, last, total })
}

/// Plans missing segments against `lent` + `shelf_dir` using [`plan_missing_segment_ranges`],
/// preserving cached segment membership for bundle-wide verification at commit.
#[cfg(any(feature = "fetch", test))]
fn plan_missing_against_store<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    toolchain: ToolchainId,
    shelf_dir: Option<&Path>,
    prefix: &BundlePrefix<SharedAlloc<'static>>,
    shared: SharedAlloc<'static>,
) -> Result<(RangePullPlan<SharedAlloc<'static>>, std::vec::Vec<SegmentMembers>), SysrootError> {
    let mut cached_segments = std::vec::Vec::new();
    // Resolve fallible probes before the planner's infallible lookup. The
    // checked prefix assigns each entry its position in the directory.
    let mut cached = GuardedVec::with_capacity_in(prefix.entries.len(), shared.into());
    let mut verified = VerifiedPacks::new();
    for (index, entry) in prefix.entries.as_slice().iter().enumerate() {
        if usize::try_from(entry.index).map_err(|why| SysrootError::IndexSize { what: "segment index", why })? != index {
            return Err(SysrootError::Bundle(StoreBundleError::Malformed {
                what: "nonsequential bundle segment index", at: entry.wire_offset,
            }));
        }
        let members = local_segment_cached_members(lent, toolchain, &entry.extent.id, shelf_dir, &mut verified)?;
        cached.push(members.is_some());
        if let Some(members) = members {
            cached_segments.push(members);
        }
    }
    let plan = plan_missing_segment_ranges(
        prefix.entries.as_slice(),
        |entry| usize::try_from(entry.index).ok().and_then(|i| cached.as_slice().get(i)).copied().unwrap_or(false),
        RANGE_COALESCE_GAP_BYTES,
        shared,
    )
    .map_err(SysrootError::Bundle)?;
    Ok((plan, cached_segments))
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
    workers: usize,
    shared: SharedAlloc<'static>,
    url_label: &str,
    mut on_range_plan: impl FnMut(&StoreBundleHeader, &RangePullPlan<SharedAlloc<'static>>),
    mut fetch_range: FRange,
    mut open_full: FFull,
    mut stream_full: FStream,
) -> Result<CommitSummary, SysrootError>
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

    let mut run_full_stream = |stream: S| -> Result<CommitSummary, SysrootError> {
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
        Ok(CommitSummary {
            header,
            wire_bytes,
            bytes_saved_via_range: 0,
            segments_fetched,
            segments_cached: 0,
            verified_bundle_receipt: Some(actual_sha),
            cached_segments: Vec::new(),
            batches,
        })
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
    let tail_start = Cast::<usize, u64>::widen(probe_buf.len());

    // Validate the fixed header, coordinates, digest pin, and limits BEFORE any follow-up fetch!
    let probe_hdr = inspect_store_bundle(&probe_buf).map_err(SysrootError::Bundle)?;
    validate_bundle_header(&probe_hdr, Some(expect), StoreBundleLimits::DEFAULT).map_err(SysrootError::Bundle)?;
    let dir_end = bundle_prefix_len(&probe_hdr).map_err(SysrootError::Bundle)?;
    if tail_start < dir_end {
        match fetch_range(tail_start, dir_end)? {
            RangeResponse::FullStream(stream) => return run_full_stream(stream),
            RangeResponse::Partial { bytes, etag, total_len } => {
                if !etag_consistent(&probe_etag, &etag) {
                    return Err(SysrootError::Http {
                        url: url_label.to_owned(),
                        detail: "BZEX01 bundle ETag changed or disappeared while fetching segment directory".to_owned(),
                    });
                }
                if matches!((probe_total_len, total_len), (Some(a), Some(b)) if a != b) {
                    return Err(SysrootError::Http {
                        url: url_label.to_owned(),
                        detail: "BZEX01 bundle total length changed while fetching segment directory".to_owned(),
                    });
                }
                if probe_total_len.is_none() {
                    probe_total_len = total_len;
                }
                let need = dir_end.saturating_sub(tail_start);
                let received = Cast::<usize, u64>::widen(bytes.len());
                if received != need {
                    return Err(SysrootError::Bundle(StoreBundleError::Malformed {
                        what: "bundle directory range response length mismatch",
                        at: tail_start.saturating_add(received),
                    }));
                }
                probe_buf.extend_from_slice(&bytes);
            }
        }
    }

    let prefix = parse_bundle_prefix_checked(&probe_buf, Some(expect), StoreBundleLimits::DEFAULT, shared)
        .map_err(SysrootError::Bundle)?;
    if prefix.header.segment_count == 0 {
        return Err(SysrootError::EmptyBundle);
    }
    let probe_len = Cast::<usize, u64>::widen(probe_buf.len());
    let mut wire_bytes_fetched = probe_len;
    if probe_len > prefix.total_wire_bytes {
        return Err(SysrootError::Bundle(StoreBundleError::Malformed {
            what: "trailing bytes after final sysroot extent",
            at: prefix.total_wire_bytes,
        }));
    }
    let Some(reported_total) = probe_total_len else {
        // An unknown total cannot prove that the final extent ends at EOF.
        return run_full_stream(open_full()?);
    };
    if reported_total != prefix.total_wire_bytes {
        return Err(SysrootError::Bundle(StoreBundleError::Malformed {
            what: "HTTP Content-Range total length disagrees with BZEX01 directory total_wire_bytes",
            at: reported_total,
        }));
    }

    let (plan, cached_segments) = plan_missing_against_store(lent, toolchain, shelf_dir, &prefix, shared)?;

    // The verified graph root already pins every raw extent. Only an additional
    // wire SHA-256 pin needs a receipt for a previously verified complete stream.
    if let Some(sha) = expected_sha256 {
        if plan.missing_segments != 0 || !bundle_verified_receipt_matches(lent, toolchain, &prefix.header.digest, sha)? {
            return run_full_stream(open_full()?);
        }
    }

    on_range_plan(&prefix.header, &plan);

    if plan.missing_segments == 0 {
        return Ok(CommitSummary {
            header: prefix.header,
            wire_bytes: wire_bytes_fetched,
            bytes_saved_via_range: plan.bytes_saved_via_range,
            segments_fetched: 0,
            segments_cached: plan.cached_segments,
            verified_bundle_receipt: None,
            cached_segments,
            batches: Vec::new(),
        });
    }

    let mut to_verify: std::vec::Vec<(BundleDirEntry, std::vec::Vec<u8>)> =
        std::vec::Vec::with_capacity(usize::try_from(plan.missing_segments)
            .map_err(|why| SysrootError::IndexSize { what: "missing segment count", why })?);
    for range in plan.ranges.as_slice() {
        let expected_len = range.byte_len();
        let fetched_slice: std::vec::Vec<u8> = if range.end_offset <= probe_len {
            let start = usize::try_from(range.start_offset)
                .map_err(|why| SysrootError::IndexSize { what: "probe range start", why })?;
            let end = usize::try_from(range.end_offset)
                .map_err(|why| SysrootError::IndexSize { what: "probe range end", why })?;
            probe_buf.get(start..end).ok_or_else(|| SysrootError::Bundle(StoreBundleError::Malformed {
                what: "invalid segment range inside probe",
                at: range.start_offset,
            }))?.to_vec()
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
                    if let Some(t) = total_len.filter(|t| *t != prefix.total_wire_bytes) {
                        return Err(SysrootError::Http {
                            url: url_label.to_owned(),
                            detail: format!(
                                "BZEX01 bundle total length changed during range pull ({t} != {})",
                                prefix.total_wire_bytes
                            ),
                        });
                    }
                    let received = Cast::<usize, u64>::widen(bytes.len());
                    if received != expected_len {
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
                    wire_bytes_fetched = wire_bytes_fetched.saturating_add(received);
                    bytes
                }
            }
        };

        for &seg_idx in range.segment_indices.as_slice() {
            let entry = prefix.entries.as_slice()[seg_idx];
            let relative = entry.wire_offset.checked_sub(range.start_offset)
                .ok_or_else(|| SysrootError::Bundle(StoreBundleError::Malformed {
                    what: "segment precedes its range",
                    at: entry.wire_offset,
                }))?;
            let rel_start = usize::try_from(relative)
                .map_err(|why| SysrootError::IndexSize { what: "range segment relative offset", why })?;
            let seg_len = usize::try_from(entry.wire_len)
                .map_err(|why| SysrootError::IndexSize { what: "segment wire length", why })?;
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
    Ok(CommitSummary {
        header: prefix.header,
        wire_bytes: wire_bytes_fetched,
        bytes_saved_via_range: plan.bytes_saved_via_range,
        segments_fetched: plan.missing_segments,
        segments_cached: plan.cached_segments,
        verified_bundle_receipt: None,
        cached_segments,
        batches,
    })
}

/// Streams a `BZEX01` sysroot bundle over HTTPS from `url`:
/// - On a warm `~/.blaze/store`, probes the `BZEX01` prefix via HTTP `Range:`, diffs against local
///   segments, pulls ONLY missing coalesced `Range:` slices, and verifies each `BZWC01` segment's
///   canonical `BLPS` BLAKE3 digest via [`verify_and_decode_range_segment`].
/// - On an empty store or if the server answers `200 OK` instead of `206 Partial Content`, falls
///   back cleanly to a single-GET streaming decode through [`StreamBundleDecoder`].
#[cfg(feature = "fetch")]
#[expect(clippy::too_many_arguments, reason = "explicit streaming capabilities and verified metadata expectations")]
fn stage_sysroot_https<D: Driver>(
    cx: &Cx,
    lent: &Lent<D, StoreAlloc>,
    toolchain: ToolchainId,
    target: TargetTriple,
    cfg: &str,
    expected_digest: Option<ContentId>,
    expected_sha256: Option<[u8; 32]>,
    shelf_dir: Option<&Path>,
    url: &str,
    workers: usize,
    quiet: bool,
    err_out: &Out,
    heap: &'static Heap,
) -> Result<CommitSummary, SysrootError> {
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
                    if saw_head {
                        return Err(SysrootError::Http {
                            url: url.to_owned(), detail: "second HTTP response head in bundle".to_owned(),
                        });
                    }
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
                            let wire_mib = crate::metric(total_wire) / (1024.0 * 1024.0);
                            let raw_mib = crate::metric(hdr.total_raw_bytes) / (1024.0 * 1024.0);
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
        workers,
        shared,
        url,
        |hdr, plan| {
            if !quiet {
                let fetch_mib = crate::metric(plan.range_fetch_bytes) / (1024.0 * 1024.0);
                let saved_mib = crate::metric(plan.bytes_saved_via_range) / (1024.0 * 1024.0);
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
                blaze_http::Event::Body { .. } | blaze_http::Event::Done { .. } => {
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
                if k.as_str() == "etag" {
                    if v.as_str().is_empty() || etag.replace(v.as_str().to_owned()).is_some() {
                        return Err(SysrootError::Http {
                            url: url.to_owned(), detail: "empty or repeated ETag in HTTP 206".to_owned(),
                        });
                    }
                } else if k.as_str() == "content-range" {
                    if content_range.is_some() {
                        return Err(SysrootError::Http {
                            url: url.to_owned(), detail: "repeated Content-Range in HTTP 206".to_owned(),
                        });
                    }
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
            let cap = usize::try_from(declared_span.min(4 * 1024 * 1024))
                .map_err(|why| SysrootError::IndexSize { what: "range buffer length", why })?;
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
                        if body.len().checked_add(bytes.len()).map_or(true, |n| Cast::<usize, u64>::widen(n) > declared_span) {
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
                    blaze_http::Event::Head { .. } => {
                        return Err(SysrootError::Http {
                            url: url.to_owned(), detail: "second HTTP response head in range body".to_owned(),
                        });
                    }
                }
            }
            if Cast::<usize, u64>::widen(body.len()) != declared_span {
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
fn stage_sysroot_https<D: Driver>(
    _cx: &Cx,
    _lent: &Lent<D, StoreAlloc>,
    _toolchain: ToolchainId,
    _target: TargetTriple,
    _cfg: &str,
    _expected_digest: Option<ContentId>,
    _expected_sha256: Option<[u8; 32]>,
    _shelf_dir: Option<&Path>,
    _url: &str,
    _workers: usize,
    _quiet: bool,
    _err_out: &Out,
    _heap: &'static Heap,
) -> Result<CommitSummary, SysrootError> {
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
    let erased = blaze_own::Erased::new(frame);
    let mut argv = GuardedVec::with_capacity_in(args.len(), erased.handle());
    argv.extend_from_iter(args.each());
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
                .ok_or_else(|| CliError::Usage("sysroot command is missing from BLAZE_APP"))?;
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

    // An explicit local selection is the trust anchor for both directions.
    // Neither the release server nor a manifest supplies expected unit keys.
    let units = crate::env_var(env, "BLAZE_SHARD_UNITS")?;
    #[cfg(not(feature = "fetch"))]
    if units.is_some() {
        return Err(sysroot_err(SysrootError::FetchFeatureDisabled));
    }
    #[cfg(feature = "fetch")]
    let shard_error = |why| sysroot_err(SysrootError::RemoteShard(why));
    #[cfg(feature = "fetch")]
    let selection = if let Some(unit_list) = units {
        let producers = crate::producers::table(host.build_id()?.as_bytes()).map_err(|what| CliError::Text { what })?;
        let tools = crate::engine_store::tools(&crate::home::tools(&producers, crate::lints::Lints::NONE.rules));
        Some(remote_shards::Selection::new(target.as_str(), crate::engine_seeds::tool_of(&tools), unit_list)
            .map_err(shard_error)?)
    } else {
        None
    };

    match action {
        "pack" => {
            let out_arg = parsed
                .opt("out")
                .ok_or_else(|| CliError::Usage("`blaze sysroot pack` requires `--out <PATH>`"))?;
            #[cfg(feature = "fetch")]
            let signed_output = if let Some(requested) = &selection {
                let dir = crate::env_var(env, "BLAZE_SHARD_OUT")?
                    .ok_or_else(|| CliError::Usage("signed shard pack requires BLAZE_SHARD_OUT"))?;
                let key_path = crate::env_var(env, "BLAZE_SHARD_SIGNING_KEY_FILE")?
                    .ok_or_else(|| CliError::Usage("signed shard pack requires BLAZE_SHARD_SIGNING_KEY_FILE"))?;
                let expires = crate::env_var(env, "BLAZE_SHARD_EXPIRES")?
                    .ok_or_else(|| CliError::Usage("signed shard pack requires BLAZE_SHARD_EXPIRES"))?
                    .parse::<u64>().map_err(|why| shard_error(blaze_fetch::shard_cas::RemoteShardError::Local(
                        format!("invalid BLAZE_SHARD_EXPIRES: {why}"),
                    )))?;
                if expires <= clock.wall().secs() || dir.is_empty() {
                    return Err(CliError::Usage("expected a future Unix expiry and a nonempty shard output directory"));
                }
                let signer = remote_shards::signer_from_file(cx, fs, key_path).map_err(shard_error)?;
                let artifacts = remote_shards::export_signed_shard_bundle(&opened.lent, requested, &signer, expires, frame)
                    .map_err(shard_error)?;
                if Path::new(out_arg) == Path::new(key_path) || artifacts.keys().any(|name| {
                    let output = Path::new(dir).join(name);
                    output == Path::new(out_arg) || output == Path::new(key_path)
                }) {
                    return Err(CliError::Usage("sysroot, shard artifacts and signing key need distinct paths"));
                }
                Some((dir, expires, artifacts))
            } else {
                None
            };
            let shelf_dir = shelf_dir
                .as_deref()
                .ok_or_else(|| CliError::Store(crate::store::StoreFailure::NoHome))?;
            let report = pack_sysroot_from_lent(
                &opened.lent,
                blaze_toolchain::PINNED,
                target,
                cfg,
                shelf_dir,
                Path::new(out_arg),
                heap.alloc(),
            )
            .map_err(sysroot_err)?;
            #[cfg(feature = "fetch")]
            if let Some((dir, expires, artifacts)) = signed_output {
                // Sorted paths write immutable extents before any referring manifest.
                for (name, bytes) in artifacts {
                    ShardPolicy::Signed { clock, expires: Some(expires) }.check().map_err(sysroot_err)?;
                    write_atomic_exclusive(&Path::new(dir).join(name), &bytes).map_err(sysroot_err)?;
                }
            }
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
            let offline = crate::env_var(env, "BLAZE_OFFLINE")?.map_or(false, |raw| {
                let value = raw.trim();
                value == "1" || value.eq_ignore_ascii_case("true") || value.eq_ignore_ascii_case("yes")
            });
            if offline && file_opt.is_none() {
                return Err(CliError::Usage("offline sysroot fetch requires --file"));
            }
            if units.is_some() && file_opt.is_none() && expected_digest.is_none() && expected_sha256.is_none() {
                return Err(CliError::Usage(
                    "signed shard fetch needs --digest or --sha256 to authenticate the HTTPS sysroot, or a trusted --file",
                ));
            }
            // Repair the old pins before a range hit or a full install can union
            // them into the verified bundle's root.
            prepare_warm_toolchain(&opened.lent, blaze_toolchain::PINNED, target, cx, err, heap)?;
            let quiet = parsed.flag("quiet");
            let workers = host.cores().get().clamp(1, MAX_DECODE_WORKERS);

            let stream = || -> Result<CommitSummary, CliError> {
                if let Some(file_path) = file_opt {
                    stage_sysroot_file(
                        blaze_toolchain::PINNED,
                        target,
                        cfg,
                        expected_digest,
                        expected_sha256,
                        Path::new(file_path),
                        workers,
                        heap,
                    )
                    .map_err(sysroot_err)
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
                    stage_sysroot_https(
                        cx,
                        &opened.lent,
                        blaze_toolchain::PINNED,
                        target,
                        cfg,
                        expected_digest,
                        expected_sha256,
                        shelf_dir.as_deref(),
                        &url,
                        workers,
                        quiet,
                        err,
                        heap,
                    )
                    .map_err(sysroot_err)
                }
            };

            #[cfg(feature = "fetch")]
            let (stage, prepared) = if let Some(requested) = &selection {
                use blaze_fetch::shard_cas::{DEFAULT_IN_FLIGHT, RemoteShardError, RemoteShardMiss};
                let missing = remote_shards::missing(&opened.lent, requested, frame).map_err(shard_error)?;
                let (stage, result) = if missing.is_empty() {
                    (stream(), None)
                } else if offline {
                    (stream(), Some(Err(RemoteShardError::Miss(RemoteShardMiss::Offline))))
                } else {
                    let base = crate::env_var(env, "BLAZE_SHARD_ORIGIN")?
                        .ok_or_else(|| CliError::Usage("signed shard fetch requires BLAZE_SHARD_ORIGIN"))?;
                    let keys = crate::env_var(env, "BLAZE_SHARD_PUBLIC_KEYS")?
                        .ok_or_else(|| CliError::Usage("signed shard fetch requires BLAZE_SHARD_PUBLIC_KEYS"))?;
                    let mut pins = GuardedVec::new_in(erased.handle());
                    for key in keys.split(',') {
                        pins.push(parse_hex_32("BLAZE_SHARD_PUBLIC_KEYS", key).map_err(sysroot_err)?);
                    }
                    let pins = pins.as_slice();
                    // Only immutable request inputs cross the thread boundary.
                    // The command retains the store while both streams run.
                    let now = clock.wall().secs();
                    std::thread::scope(|scope| {
                        let worker = scope.spawn(move || {
                            let mut client = ShardHttp::new(base, heap, DEFAULT_IN_FLIGHT)?;
                            remote_shards::download(&missing, requested, pins, now, |wave| client.get(wave))
                        });
                        let stage = stream();
                        let result = worker.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic));
                        (stage, Some(result))
                    })
                };
                let batch = match result {
                    None => Ok(None),
                    Some(Ok(download)) => remote_shards::verify(&opened.lent, requested, frame, download)
                        .map(Some).map_err(shard_error),
                    Some(Err(RemoteShardError::Miss(why))) => {
                        if quiet {
                            Ok(None)
                        } else {
                            err.line(cx, format_args!("shard cache miss ({why:?}), leaving missing units for local compilation"))
                                .map(|()| None).map_err(CliError::Out)
                        }
                    }
                    Some(Err(why)) => Err(shard_error(why)),
                };
                match (stage, batch) {
                    (Ok(stage), Ok(batch)) => (stage, batch),
                    (Err(why), Ok(_)) => return Err(why),
                    (Ok(_), Err(why)) => return Err(why),
                    (Err(stream_error), Err(why)) => {
                        bstd::error::ignored(stream_error, SysrootIgnore::SupersededStreamError);
                        return Err(why);
                    }
                }
            } else {
                (stream()?, None)
            };
            #[cfg(not(feature = "fetch"))]
            let stage = stream()?;
            // Driven seals each immutable extent first. Stage the directory
            // and sidecars on the same Lent as the sysroot so both sets of
            // roots become visible in one durable commit, or neither does.
            #[cfg(feature = "fetch")]
            let (lent, expires) = if let Some(batch) = prepared {
                let expiry = batch.expires();
                let staged = batch.stage(opened.lent, || clock.wall().secs()).map_err(shard_error)?;
                (staged, Some(expiry))
            } else {
                (opened.lent, None)
            };
            #[cfg(not(feature = "fetch"))]
            let (lent, expires) = (opened.lent, None);
            let policy = if units.is_some() {
                ShardPolicy::Signed { clock, expires }
            } else {
                ShardPolicy::Bundled
            };
            let report = commit_verified_sysroot(
                &lent, blaze_toolchain::PINNED, shelf_dir.as_deref(), v2_link.as_deref(), &stage, policy,
            ).map_err(sysroot_err)?;
            drop(stage);
            if let Some(transport) = report.imported_shards {
                global::upgrade_toolchain(lent, blaze_toolchain::PINNED, transport)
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

#[cfg(all(feature = "fetch", test))]
mod signed_shard_tests {
    use std::collections::BTreeMap;

    use blaze_cas::plain::{ExtentFamily, Settings};
    use blaze_drive::Tool;
    use blaze_fetch::shard_cas::{self as wire, RemoteShardError as Error, RemoteShardMiss as Miss, Request};
    use blaze_hex::Hex;
    use blaze_ids::extent::STORE_EXTENT_ALIGNMENT;
    use bstd::crypto::pqc::ed25519_sign::Ed25519SigningKey;
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::mem::{Frame, TASK_FRAME};

    use super::remote_shards::{Selection, export_signed_shard_bundle, prewarm};
    use super::{CasKey, ContentId, HomeRoot, global};
    use crate::store::{CommandLent, Facts, Home};

    const TARGET: &str = "aarch64-apple-darwin";
    const TOOL: Tool = Tool(ContentId([43; 32]));
    type Objects = BTreeMap<String, Vec<u8>>;

    fn selection(target: &str, tool: Tool, id: &[u8]) -> Selection {
        let unit = ContentId::of("global shard test crate", id);
        let names = ContentId::of("global shard test names", id);
        Selection::new(target, tool, &format!("std:{}:{}", Hex(&unit.0), Hex(&names.0))).expect("selection")
    }

    fn open(home: &Home, nonce: u64) -> CommandLent {
        home.open_store(&Settings::default(), Facts { boot: Some(1), nonce }, blaze_own::testing::heap().alloc())
            .expect("open simulated shard store")
    }

    fn fixture(expiry: u64, test: impl FnOnce(&Frame, Home, Selection, Ed25519SigningKey, Objects)) {
        let io = Io::simulated(SimWorld::new(2204, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        let src = open(&Home::of(&cx, &fs, Some(HomeRoot::UserHome("/shard-src"))).expect("source"), 1);
        let dst = Home::of(&cx, &fs, Some(HomeRoot::UserHome("/shard-dst"))).expect("destination");
        let (generation, directory) = global::seed_toolchain(&src);
        assert!(!directory.is_empty());
        src.commit().expect("commit source");
        assert!(src.get(&CasKey(generation)).expect("read generation").is_some());
        let wanted = selection(TARGET, TOOL, b"std");
        let signer = Ed25519SigningKey::from_seed(&[17; 32]);
        let objects = export_signed_shard_bundle(&src, &wanted, &signer, expiry, cx.frame()).expect("sign source");
        test(cx.frame(), dst, wanted, signer, objects);
    }

    fn serve(objects: &Objects, requests: &[Request]) -> Result<Vec<Vec<u8>>, Error> {
        requests.iter().map(|request| {
            objects.get(&request.path).cloned().ok_or_else(|| Error::Miss(Miss::NotFound))
        }).collect()
    }

    fn untouched(store: &CommandLent) {
        assert!(store.roots().is_empty());
        assert!(!store.has_pending_roots());
        assert_eq!(store.counts().puts, 0);
        assert_eq!(store.counts().commits, 0);
    }

    #[test]
    fn bundled_std_checks_both_install_layouts_and_authenticates_before_use() {
        fixture(u64::MAX, |_, _, _, signer, objects| {
            let root = std::env::temp_dir().join(format!("blaze-std-layout-{}", std::process::id()));
            std::fs::create_dir(&root).unwrap();
            let bin = root.join("bin");
            let mut paths = super::StdPaths::new(Some(&root), &bin.join("blaze"), TARGET, TOOL.0).unwrap();
            let name = format!("std-{}-{TARGET}-{}.bzex01", Hex(&TOOL.0.0), blaze_toolchain::PINNED.hex().as_str());
            assert_eq!(paths.local, Some(root.join("toolchain").join(&name)));
            let relative = format!("share/blaze/{name}");
            assert_eq!(paths.bundled, vec![root.join(&relative), bin.join(&relative)]);
            paths.pins = Some(Hex(signer.public_key()).to_string());
            let envelope = &objects[&format!("{relative}.signed")];
            assert!(!objects.contains_key(&relative));
            assert!(!objects.contains_key(&format!("{relative}.sig")));
            let (raw, trailer) = envelope.split_at(envelope.len().checked_sub(72).expect("signed std trailer"));
            for path in &paths.bundled {
                let signed = path.with_extension("bzex01.signed");
                super::write_atomic_exclusive(path, raw).unwrap();
                let Err(error) = paths.load() else { panic!("loaded unsigned bundled std shard") };
                bstd::error::ignored(error, crate::Ignore::AssertedFailure);
                std::fs::remove_file(path).unwrap();
                super::write_atomic_exclusive(&signed, envelope).unwrap();
                let image = paths.load().unwrap().unwrap();
                assert!(image.bundled);
                assert_eq!(image.expires, Some(u64::MAX));
                assert_eq!(image.mapping.bytes(), envelope.as_slice());
                drop(image);
                std::fs::remove_file(signed).unwrap();
            }
            let local = paths.local.as_ref().unwrap();
            let legacy = local.with_extension("bzex01.sig");
            super::write_atomic_exclusive(&legacy, trailer).unwrap();
            let Err(error) = paths.persist(&[(TOOL.0, TOOL.0, b"local")]) else {
                panic!("published over a signature without an image")
            };
            bstd::error::ignored(error, crate::Ignore::AssertedFailure);
            assert!(!local.try_exists().unwrap());
            super::write_atomic_exclusive(local, raw).unwrap();
            let Err(error) = paths.load() else { panic!("accepted detached std installation as unsigned") };
            bstd::error::ignored(error, crate::Ignore::AssertedFailure);
            std::fs::remove_file(legacy).unwrap();
            let signed = local.with_extension("bzex01.signed");
            super::write_atomic_exclusive(&signed, envelope).unwrap();
            assert_eq!(paths.load().unwrap().unwrap().expires, Some(u64::MAX));

            // Even with a valid unsigned local shard present, fail closed on a
            // corrupt image, forged signature, missing trailer or short envelope.
            let mut corrupt = envelope.clone();
            corrupt[raw.len() - 1] ^= 1;
            let mut forged = envelope.clone();
            *forged.last_mut().unwrap() ^= 1;
            for bad in [corrupt.as_slice(), forged.as_slice(), raw, &trailer[..71]] {
                super::write_atomic_exclusive(&signed, bad).unwrap();
                let Err(error) = paths.load() else { panic!("loaded a damaged signed std shard") };
                bstd::error::ignored(error, crate::Ignore::AssertedFailure);
                let Err(error) = paths.persist(&[(TOOL.0, TOOL.0, b"local")]) else {
                    panic!("published over a damaged signed std shard")
                };
                bstd::error::ignored(error, crate::Ignore::AssertedFailure);
            }
            std::fs::remove_dir_all(root).unwrap();
        });
    }

    #[test]
    fn signed_std_replacement_keeps_each_reader_on_one_generation() {
        let root = std::env::temp_dir().join(format!("blaze-signed-std-race-{}", std::process::id()));
        std::fs::create_dir(&root).unwrap();
        let signer = Ed25519SigningKey::from_seed(&[13; 32]);
        let mut paths = super::StdPaths::new(None, &root.join("bin/blaze"), TARGET, TOOL.0).unwrap();
        paths.pins = Some(Hex(signer.public_key()).to_string());
        let id = ContentId([4; 32]);
        let artifact = |value: u8| {
            super::StdPaths::signed_artifact(
                TARGET, TOOL.0, &[(id, ContentId([value; 32]), &[value; 128])],
                &signer, u64::MAX - u64::from(value),
            ).unwrap()
        };
        let (name, old) = artifact(1);
        let (replacement, new) = artifact(2);
        assert_eq!(replacement, name);
        let path = root.join(name);
        let assert_generation = |image: &super::StdImage, value: u8| {
            let (generation, range) = image.index.lookup(id).unwrap();
            assert_eq!(generation, ContentId([value; 32]));
            assert_eq!(&image.mapping.bytes()[range], &[value; 128]);
            assert_eq!(image.expires, Some(u64::MAX - u64::from(value)));
        };
        super::write_atomic_exclusive(&path, &old).unwrap();
        let held = paths.load().unwrap().unwrap();
        super::publish_file(&path, &new, |part, dst| {
            // The full successor is synced but still invisible to discovery.
            assert_generation(&paths.load().unwrap().unwrap(), 1);
            std::fs::rename(part, dst)
        }).unwrap();
        assert_generation(&paths.load().unwrap().unwrap(), 2);
        assert_generation(&held, 1);
        drop(held);
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn signed_shard_survives_reopen_and_reexports_identically() {
        fixture(500, |frame, home, wanted, signer, objects| {
            let dst = open(&home, 2);
            let pins = [*signer.public_key()];
            let prepared = prewarm(&dst, &wanted, &pins, 499, frame, |batch| serve(&objects, batch))
                .expect("verified shard");
            untouched(&dst);
            drop(prepared.install(dst, || 499).expect("publish"));
            let reopened = open(&home, 3);
            assert!(reopened.has_root(global::GLOBAL_SHARDS_DIR_ROOT));
            global::assert_toolchain_hit(&reopened, blaze_own::testing::heap());
            let data = reopened.get_root("global-shards.dir.v1.data").expect("read pins").expect("data pin");
            let key = CasKey(ContentId(data.bytes.try_into().expect("one pinned extent")));
            let extent = reopened.get_extent(key).expect("mapped lookup").expect("published extent");
            assert_eq!(extent.spec.family, ExtentFamily::PrivShard);
            assert!(extent.file_offset % STORE_EXTENT_ALIGNMENT == 0);
            assert!(extent.verify_bytes());
            let again = reopened.get_extent(key).expect("repeat lookup").expect("still mounted");
            assert!(core::ptr::eq(extent.bytes, again.bytes));
            assert_eq!(export_signed_shard_bundle(&reopened, &wanted, &signer, 500, frame).expect("repack"), objects);
            prewarm(&reopened, &wanted, &pins, 499, frame, |batch| {
                panic!("unexpected fetch of {} objects", batch.len())
            }).expect("already warm");
        });
    }

    #[test]
    fn signed_shard_refusals_and_misses_leave_store_empty() {
        fixture(500, |frame, home, wanted, signer, objects| {
            let dst = open(&home, 2);
            let pins = [*signer.public_key()];
            let reject = |request: &Selection, trusted: &[[u8; 32]], now, replies: &Objects| {
                let outcome = prewarm(&dst, request, trusted, now, frame, |batch| serve(replies, batch));
                assert!(matches!(outcome, Err(Error::Security(_))));
                untouched(&dst);
            };
            reject(&wanted, &[[3; 32]], 499, &objects);
            reject(&wanted, &pins, 500, &objects);
            let (path, bundle) = objects.iter().find(|(path, _)| path.starts_with("shard/v1/manifests/")).expect("manifest");
            let mut forged = Some(bundle.clone());
            *forged.as_mut().expect("response").last_mut().expect("signature") ^= 1;
            let signature_error = prewarm(&dst, &wanted, &pins, 499, frame, |batch| {
                assert_eq!(batch.len(), 1);
                assert_eq!(&batch[0].path, path);
                Ok(vec![forged.take().expect("only the manifest may be requested")])
            });
            assert!(matches!(signature_error, Err(Error::Security(wire::RemoteShardSecurityError::Signature(_)))));
            untouched(&dst);
            let manifest = wire::verify_bundle(bundle, &pins, 499, ContentId::of("blaze target triple 1", TARGET.as_bytes()).0,
                TOOL.0.0).expect("fixture manifest");
            let extent = wire::extent_path(manifest.entries[0].extent_digest);
            for name in [path, &extent] {
                for damage in 0..3 {
                    let mut bad = objects.clone();
                    let bytes = bad.get_mut(name).expect("CAS object");
                    if damage == 0 {
                        let middle = bytes.len() / 2;
                        bytes[middle] ^= 1;
                    } else if damage == 1 {
                        bytes.pop().expect("nonempty object");
                    } else {
                        bytes.push(0);
                    }
                    reject(&wanted, &pins, 499, &bad);
                }
            }
            // The origin serves the old, valid signature at a different Rule-21 address.
            for wrong in [
                selection(TARGET, TOOL, b"other"),
                selection("x86_64-unknown-linux-gnu", TOOL, b"std"),
                selection(TARGET, Tool(ContentId([44; 32])), b"std"),
            ] {
                let outcome = prewarm(&dst, &wrong, &pins, 499, frame, |batch| Ok(vec![bundle.clone(); batch.len()]));
                assert!(matches!(outcome, Err(Error::Security(_))));
                untouched(&dst);
            }
            // Re-sign with a valid outer digest to exercise the inner admission boundary.
            let resign = |damage: fn(&mut wire::Entry, &mut [u8])| {
                let mut broken = objects.clone();
                let mut bytes = broken.remove(&extent).expect("extent");
                let mut malformed = manifest.clone();
                let row = &mut malformed.entries[0];
                damage(row, &mut bytes);
                row.extent_digest = blaze_blake3::hash(&bytes);
                assert!(broken.insert(wire::extent_path(row.extent_digest), bytes).is_none());
                let body = wire::encode_manifest(&malformed).expect("encode");
                let signature = signer.sign_parts(&[wire::DOMAIN, &body]);
                let signed = wire::encode_signed_bundle(&malformed, &signature).expect("resign");
                assert!(broken.insert(path.clone(), signed).is_some());
                reject(&wanted, &pins, 499, &broken);
            };
            resign(|_, bytes| bytes[6] = 0xff);
            resign(|_, bytes| *bytes.last_mut().expect("terminal pad") = 1);
            resign(|row, _| row.sealed_shard_digest[0] ^= 1);
            resign(|row, _| row.api_shard_digest[0] ^= 1);
            assert!(matches!(prewarm(&dst, &wanted, &pins, 499, frame, |_| Err(Error::Miss(Miss::Offline))),
                Err(Error::Miss(Miss::Offline))));
            let mut missing = objects.clone();
            missing.remove(&extent).expect("omit extent");
            assert!(matches!(prewarm(&dst, &wanted, &pins, 499, frame, |batch| serve(&missing, batch)),
                Err(Error::Miss(Miss::NotFound))));
            untouched(&dst);
            // Expire before admission, before staging roots and just before commit.
            drop(dst);
            for boundary in 0..=2 {
                let destination = open(&home, 3 + boundary);
                let prepared = prewarm(&destination, &wanted, &pins, 499, frame, |batch| serve(&objects, batch))
                    .expect("valid before expiry");
                let calls = core::cell::Cell::new(0);
                let result = prepared.install(destination, || {
                    let at = calls.get();
                    calls.set(at + 1);
                    if at < boundary { 499 } else { 500 }
                });
                assert!(matches!(result, Err(Error::Security(wire::RemoteShardSecurityError::Expired))));
                assert_eq!(calls.get(), boundary + 1);
                untouched(&open(&home, 10 + boundary));
            }
        });
    }
}

#[cfg(test)]
mod tests {
    use blaze_cas::plain::{Namespace, Settings};
    use blaze_keyed::kind::{CodeRecord, Kind as _, ReservedTag, SpanTable};
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::mem::TASK_FRAME;
    use bstd::test::BUDGET;

    use super::{
        Alloc, CasKey, ClosedBundle, CommitSummary, ContentId, HomeRoot, OwnVec, ParsedContentRange, RangeResponse,
        RecordRef, RootName, SHARD_DIRECTORY_TAG, ShardPolicy, StoreBundleLimits, StoreBundleMeta,
        SegmentMembers, SysrootError, TargetTriple, ToolchainId, ToolchainView, bundle_prefix_len, commit_verified_sysroot,
        default_sysroot_url, fetch_sysroot_with_range_probe, global, inspect_store_bundle,
        pack_store_bundle, pack_sysroot_from_lent, parse_bundle_prefix_checked, parse_content_range,
        parse_hex_32, plan_missing_against_store, seal_segment, stage_sysroot_file,
    };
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
        assert_eq!(parse_content_range("bytes +0-9/10"), None);
        assert_eq!(parse_content_range("bytes 0-9/+10"), None);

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
    fn sysroot_pack_and_fetch_file_round_trips_records_pointers_shelf_and_rejects_tamper() -> Result<(), SysrootError> {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let io = Io::simulated(SimWorld::new(2040, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("root cx");
        let fs = io.need_fs().expect("fs");
        let target = TargetTriple::Aarch64AppleDarwin;

        // A manifest in the startup segment requires a pack in a later segment.
        use blaze_fetch::pack::{Builder, Kind, Limits as PackLimits};
        use blaze_toolchain::record::{CrateIn, Role};
        let limits = PackLimits { most_files: 8, most_bytes: 1 << 16, most_path: 128 };
        let mut builder = Builder::new(Kind::Tree, [7; 32], limits, 0, alloc).expect("pack builder");
        builder.file("core/src/lib.rs", blaze_fetch::Mode::File, b"pub fn f() {}").expect("source");
        let pack = builder.finish().expect("source pack");
        let pack_id = blaze_toolchain::shelf::pack_digest(&pack).expect("pack digest");
        let pack_name = format!("{}", blaze_hex::Hex(&pack_id));
        let crates = [CrateIn {
            name: "core", version: "0.0.0", edition: "2024", lib: "core", root: "src/lib.rs", dir: "core",
            role: Role::Core, pack_kind: 3, pack_len: u64::try_from(pack.len()).expect("pack size"), pack: pack_id,
        }];
        let manifest = crate::guarded::guard(
            blaze_toolchain::record::write(&crates, &[], alloc).expect("toolchain manifest"),
            alloc,
        );
        let manifest_bytes = manifest.0.as_slice();
        let tc = ToolchainView::id_of_bytes(manifest_bytes);
        let tmp_base = std::env::temp_dir().join(format!("blaze-sysroot-test-{}", std::process::id()));
        let src_shelf = tmp_base.join("src-shelf");
        let dst_shelf = tmp_base.join("dst-shelf");
        let bad_shelf = tmp_base.join("bad-shelf");
        if tmp_base.try_exists().expect("inspect previous test directory") {
            std::fs::remove_dir_all(&tmp_base).expect("clear previous test directory");
        }
        std::fs::create_dir_all(&src_shelf).expect("mkdir src_shelf");
        std::fs::write(src_shelf.join(&pack_name), pack.as_slice()).expect("write source pack");
        std::fs::write(src_shelf.join(tc.hex().as_str()), manifest_bytes).expect("write manifest");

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
        src_lent.put(&k_code_rec, Namespace::LOCAL, CodeRecord::TAG, &code_payload).expect("put code record");
        src_lent.put(&k_drive, Namespace::LOCAL, ReservedTag::Drive.tag(), &drive_payload).expect("put drive");
        let (generation, directory) = global::seed_toolchain(&src_lent);
        let source = SegmentMembers {
            records: std::vec![
                (k_span, SpanTable::TAG),
                (k_code, ReservedTag::Code.tag()),
                (k_code_rec, CodeRecord::TAG),
                (k_drive, ReservedTag::Drive.tag()),
                (CasKey(generation), ReservedTag::Drive.tag()),
            ],
            pointers: std::vec![(k_code_ptr, k_code)],
            shelf_ids: Vec::new(),
            receipt: None,
        };
        let closed = ClosedBundle::verify(&[], &[source], None).expect("closed source bundle");
        closed.install_pointers(&src_lent).expect("point code");
        closed.publish_toolchain_root(&src_lent, tc).expect("pin toolchain");
        src_lent.commit().expect("commit src");

        // 2. Pack into a real `.bzex01` bundle file on disk (records + pointer + shelf manifest).
        let bundle_path = tmp_base.join("sysroot.bzex01");
        let packed = pack_sysroot_from_lent(
            &src_lent,
            tc,
            target,
            "release",
            &src_shelf,
            &bundle_path,
            alloc,
        )
        .expect("pack_sysroot_from_lent");
        assert_eq!(packed.shelf_files, 2);
        assert!(packed.record_count >= 5);
        assert!(packed.summary.segment_count >= 1);
        let bundle_sha256 = blaze_sha256::digest(&std::fs::read(&bundle_path).expect("read bundle"));

        // 3. Stream-fetch `--file` with BOTH `--digest` and `--sha256` into a brand-new store & shelf.
        let dst_home = Home::of(&cx, &fs, Some(HomeRoot::UserHome("/sysroot-dst"))).expect("dst home");
        let dst_lent = dst_home
            .open_store(&Settings::default(), Facts { boot: Some(1), nonce: 202 }, alloc)
            .expect("dst store");
        let fetched = stage_sysroot_file(
            tc,
            target,
            "release",
            Some(packed.summary.digest),
            Some(bundle_sha256),
            &bundle_path,
            4,
            heap,
        ).and_then(|stage| commit_verified_sysroot(&dst_lent, tc, Some(&dst_shelf), None, &stage, ShardPolicy::Bundled))
        .expect("stage_sysroot_file");
        assert_eq!(fetched.shelf_files_installed, 2);
        assert_eq!(std::fs::read(dst_shelf.join(&pack_name)).expect("installed pack"), pack.as_slice());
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
        assert_eq!(std::fs::read(dst_shelf.join(tc.hex().as_str())).expect("installed manifest"), manifest_bytes);

        // The range path can have no decoded batches at all. It must still
        // identify and check the directory in the cached segment receipts.
        let wire = std::fs::read(&bundle_path).expect("read bundle for range plan");
        let prefix = parse_bundle_prefix_checked(&wire, None, StoreBundleLimits::DEFAULT, heap.shared())
            .expect("verified bundle prefix");
        let (plan, cached_segments) = plan_missing_against_store(&dst_lent, tc, Some(&dst_shelf), &prefix, heap.shared())
            .expect("cached plan");
        assert_eq!(plan.missing_segments, 0);
        let cached_summary = CommitSummary {
            header: prefix.header, wire_bytes: 0, bytes_saved_via_range: plan.bytes_saved_via_range,
            segments_fetched: 0, segments_cached: plan.cached_segments,
            verified_bundle_receipt: None, cached_segments, batches: Vec::new(),
        };
        // A manifest alone cannot prove its pack still exists, even when the
        // pack disappears after the planner has accepted all the receipts.
        let cached_pack = dst_shelf.join(&pack_name);
        std::fs::remove_file(&cached_pack).expect("remove cached pack");
        let (incomplete, _) = plan_missing_against_store(&dst_lent, tc, Some(&dst_shelf), &prefix, heap.shared())
            .expect("replan without pack");
        assert!(incomplete.missing_segments >= 2, "both startup manifest and source pack must be fetched");
        let reuse = || {
            commit_verified_sysroot(&dst_lent, tc, Some(&dst_shelf), None, &cached_summary, ShardPolicy::Bundled)
        };
        let check_invalid_pack = |result: Result<super::FetchReport, SysrootError>| {
            match result {
                Err(SysrootError::ShelfInvalid { digest, .. }) => {
                    assert_eq!(digest, pack_id);
                    Ok(())
                }
                Err(error) => Err(error),
                Ok(_) => panic!("accepted an invalid shelf pack"),
            }
        };
        check_invalid_pack(reuse())?;
        std::fs::write(&cached_pack, b"corrupt").expect("corrupt cached pack");
        check_invalid_pack(reuse())?;
        std::fs::File::create(&cached_pack).expect("create oversized pack")
            .set_len(super::MOST_PACK + 1).expect("extend sparse pack");
        check_invalid_pack(reuse())?;
        std::fs::write(&cached_pack, pack.as_slice()).expect("restore cached pack");
        let cached = reuse().expect("reuse cached directory");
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
            &reopened, tc, target, "release", &dst_shelf, &tmp_base.join("repacked.bzex01"), alloc,
        ).expect("repack toolchain with extents");
        assert_eq!(repacked.summary.digest, packed.summary.digest);

        // 4. CONTROL 1: wrong `--sha256` fails BEFORE touching destination store or shelf.
        let bad_home = Home::of(&cx, &fs, Some(HomeRoot::UserHome("/sysroot-bad-sha"))).expect("bad home");
        let bad_lent = bad_home
            .open_store(&Settings::default(), Facts { boot: Some(1), nonce: 303 }, alloc)
            .expect("bad store");
        let mut wrong_sha = bundle_sha256;
        wrong_sha[0] ^= 0xFF;
        let sha_err = stage_sysroot_file(
            tc,
            target,
            "release",
            Some(packed.summary.digest),
            Some(wrong_sha),
            &bundle_path,
            4,
            heap,
        ).and_then(|stage| commit_verified_sysroot(&bad_lent, tc, Some(&bad_shelf), None, &stage, ShardPolicy::Bundled))
        .expect_err("wrong sha256 must fail");
        match sha_err {
            SysrootError::Sha256Mismatch { .. } => {}
            other => {
                let shown = format!("{other}");
                bstd::error::ignored(other, TestIgnore::UnexpectedInAssert);
                panic!("expected Sha256Mismatch, got: {shown}");
            }
        }
        assert!(bad_lent.roots().is_empty());
        assert!(!bad_lent.has_pending_roots());
        assert!(!bad_shelf.try_exists().expect("inspect rejected shelf"));

        // 5. CONTROL 2: tampered byte in `.bzex01` fails cleanly and leaves destination untouched.
        let mut raw = std::fs::read(&bundle_path).expect("read bundle");
        *raw.last_mut().expect("nonempty sysroot bundle") ^= 0x80;
        let bad_path = tmp_base.join("tampered.bzex01");
        std::fs::write(&bad_path, &raw).expect("write tampered");
        let tamper_err = stage_sysroot_file(
            tc,
            target,
            "release",
            Some(packed.summary.digest),
            None,
            &bad_path,
            4,
            heap,
        ).and_then(|stage| commit_verified_sysroot(&bad_lent, tc, Some(&bad_shelf), None, &stage, ShardPolicy::Bundled))
        .expect_err("tampered bundle must be rejected");
        match tamper_err {
            SysrootError::Bundle(_) => {}
            other => {
                let shown = format!("{other}");
                bstd::error::ignored(other, TestIgnore::UnexpectedInAssert);
                panic!("expected Bundle error, got: {shown}");
            }
        }
        assert!(bad_lent.roots().is_empty());
        assert!(!bad_lent.has_pending_roots());
        assert!(bad_lent.get(&k_span).expect("probe span").is_none());
        assert!(!bad_shelf.try_exists().expect("inspect rejected shelf"));

        // A later pack failure must not expose the earlier startup manifest.
        std::fs::create_dir_all(&bad_shelf).expect("mkdir bad shelf");
        std::fs::write(bad_shelf.join(&pack_name), b"corrupt pack").expect("damage local pack");
        let stage = stage_sysroot_file(
            tc, target, "release", Some(packed.summary.digest), Some(bundle_sha256), &bundle_path, 2, heap,
        ).expect("stage valid bundle");
        check_invalid_pack(commit_verified_sysroot(&bad_lent, tc, Some(&bad_shelf), None, &stage, ShardPolicy::Bundled))?;
        assert!(!bad_shelf.join(tc.hex().as_str()).try_exists().expect("inspect manifest"));

        // Valid BLPS and BZEX01 digests cannot rescue a missing generation
        // or modified shard. Re-seal each invalid graph and pin its real digest.
        let pin = tc.hex();
        let meta = StoreBundleMeta {
            namespace: Namespace::PUBLIC, toolchain: pin.as_str(), target: target.as_str(), cfg: "release",
        };
        let original = src_lent.get(&CasKey(generation)).expect("get generation")
            .expect("source generation").bytes;
        let mut damaged = original.to_vec();
        *damaged.last_mut().expect("nonempty fixture generation") ^= 1;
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
            let rejected = bad_home.open_store(&Settings::default(), Facts { boot: Some(1), nonce }, alloc)
                .expect("reopen failed import");
            assert!(rejected.roots().is_empty());
            let mut segment = std::vec::Vec::new_in(alloc);
            seal_segment(Namespace::PUBLIC, &records, &mut segment).expect("seal invalid graph");
            let mut bundle = OwnVec::new_in(alloc);
            let summary = pack_store_bundle(meta, &[segment.as_slice()], &mut bundle, alloc).expect("pack invalid graph");
            std::fs::write(&bad_path, bundle.as_slice()).expect("write invalid graph");
            match stage_sysroot_file(
                tc, target, "release", Some(summary.digest), None, &bad_path, 2, heap,
            ).and_then(|stage| commit_verified_sysroot(&rejected, tc, None, None, &stage, ShardPolicy::Bundled)) {
                Err(SysrootError::GlobalShard(_)) => {}
                Err(error) => return Err(error),
                Ok(_) => panic!("accepted invalid shard graph"),
            }
            assert!(rejected.roots().is_empty());
            assert!(!rejected.has_pending_roots());
        }

        std::fs::remove_dir_all(&tmp_base).expect("remove test directory");
        Ok(())
    }

    #[test]
    fn pack_sysroot_from_lent_fails_closed_when_shelf_manifest_missing() -> Result<(), std::string::String> {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let io = Io::simulated(SimWorld::new(2041, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).map_err(|e| format!("root cx: {e:?}"))?;
        let fs = io.need_fs().map_err(|e| format!("fs: {e:?}"))?;
        let target = TargetTriple::Aarch64AppleDarwin;
        let tc = ToolchainId([0x42; 32]);

        let src_home = Home::of(&cx, &fs, Some(HomeRoot::UserHome("/sysroot-missing-manifest")))
            .map_err(|e| format!("src home: {e}"))?;
        let src_lent = src_home
            .open_store(&Settings::default(), Facts { boot: Some(1), nonce: 404 }, alloc)
            .map_err(|e| format!("src store: {e}"))?;
        let drive_payload = b"core::option::Option sysroot surface record";
        let k_drive = CasKey(ContentId::of("sysroot missing manifest drive", drive_payload));
        src_lent
            .put(&k_drive, Namespace::LOCAL, ReservedTag::Drive.tag(), drive_payload)
            .map_err(|e| format!("put drive: {e}"))?;
        let source = SegmentMembers {
            records: std::vec![(k_drive, ReservedTag::Drive.tag())],
            pointers: Vec::new(),
            shelf_ids: Vec::new(),
            receipt: None,
        };
        let closed = ClosedBundle::verify(&[], &[source], None)
            .map_err(|e| format!("closed bundle: {e}"))?;
        closed
            .publish_toolchain_root(&src_lent, tc)
            .map_err(|e| format!("pin toolchain: {e}"))?;
        src_lent.commit().map_err(|e| format!("commit src: {e}"))?;

        let tmp_base = std::env::temp_dir().join(format!("blaze-sysroot-missing-manifest-{}", std::process::id()));
        if tmp_base.try_exists().map_err(|e| format!("stat temp dir: {e}"))? {
            std::fs::remove_dir_all(&tmp_base).map_err(|e| format!("clear temp dir: {e}"))?;
        }
        let empty_shelf = tmp_base.join("empty-shelf");
        std::fs::create_dir_all(&empty_shelf).map_err(|e| format!("mkdir empty shelf: {e}"))?;
        let bundle_path = tmp_base.join("sysroot.bzex01");

        let res = pack_sysroot_from_lent(&src_lent, tc, target, "release", &empty_shelf, &bundle_path, alloc);
        std::fs::remove_dir_all(&tmp_base).map_err(|e| format!("remove temp dir: {e}"))?;

        match res {
            Err(SysrootError::ShelfInvalid { digest, what }) => {
                assert_eq!(digest, tc.0);
                assert_eq!(what, "required toolchain manifest missing");
                Ok(())
            }
            Err(other) => Err(format!("expected ShelfInvalid for missing manifest, got: {other}")),
            Ok(_) => Err("expected pack_sysroot_from_lent to fail when manifest is missing".to_owned()),
        }
    }

    #[track_caller]
    fn expect_global_shard<T>(result: Result<T, SysrootError>, expected: &str) {
        match result {
            Err(SysrootError::GlobalShard(message)) => assert_eq!(message, expected),
            Err(error) => panic!("unexpected sysroot error: {error}"),
            Ok(_) => panic!("expected global shard error: {expected}"),
        }
    }

    #[test]
    fn closed_bundle_checks_pointer_names_and_targets_across_every_cache_split() {
        let code = CasKey(ContentId([1; 32]));
        let name = CasKey(ContentId([2; 32]));
        let receipt = CasKey(ContentId([3; 32]));
        let bundle = CasKey(ContentId([4; 32]));
        let non_code = CasKey(ContentId([5; 32]));
        let segment = |target| SegmentMembers {
            records: std::vec![(code, ReservedTag::Code.tag()), (non_code, SpanTable::TAG)],
            pointers: std::vec![(name, target)],
            shelf_ids: Vec::new(),
            receipt: Some(receipt),
        };
        let duplicate = [segment(code), segment(code)];
        for split in 0..=duplicate.len() {
            let (cached, fresh) = duplicate.split_at(split);
            expect_global_shard(
                ClosedBundle::verify(cached, fresh, None),
                "duplicate sysroot code pointer",
            );
        }
        let mut collision = segment(code);
        collision.records.push((name, ReservedTag::Code.tag()));
        expect_global_shard(
            ClosedBundle::verify(&[], &[collision], None),
            "duplicate sysroot code pointer",
        );
        for target in [receipt, bundle, name, non_code] {
            let segments = [segment(target)];
            for split in 0..=segments.len() {
                let (cached, fresh) = segments.split_at(split);
                expect_global_shard(
                    ClosedBundle::verify(cached, fresh, Some(bundle)),
                    "code pointer target is outside the sysroot bundle",
                );
            }
        }
        for colliding in [receipt, bundle] {
            let mut rec_collision = segment(code);
            rec_collision.records.push((colliding, ReservedTag::Drive.tag()));
            expect_global_shard(
                ClosedBundle::verify(&[], &[rec_collision], Some(bundle)),
                "sysroot receipt key collides with bundle record or pointer",
            );
            let ptr_collision = SegmentMembers {
                records: std::vec![(code, ReservedTag::Code.tag())],
                pointers: std::vec![(colliding, code)],
                shelf_ids: Vec::new(),
                receipt: Some(receipt),
            };
            expect_global_shard(
                ClosedBundle::verify(&[], &[ptr_collision], Some(bundle)),
                "sysroot receipt key collides with bundle record or pointer",
            );
        }
        let closed = ClosedBundle::verify(&[segment(code)], &[], Some(bundle)).expect("closed");
        assert_eq!(closed.pin_count(), 5);
    }

    #[test]
    fn sysroot_pointer_closure_is_independent_of_range_cache() {
        use super::{Lent, PTR_RECORD_MAGIC, StoreAlloc, pointer_record_key, segment_membership_key};

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let shared = heap.shared();
        let io = Io::simulated(SimWorld::new(2042, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("root cx");
        let fs = io.need_fs().expect("fs");
        let open = |path: &str, nonce| {
            Home::of(&cx, &fs, Some(HomeRoot::UserHome(path))).expect("home")
                .open_store(&Settings::default(), Facts { boot: Some(1), nonce }, alloc).expect("store")
        };
        let tc = ToolchainId([0x43; 32]);
        let pin = tc.hex();
        let target = TargetTriple::Aarch64AppleDarwin;
        let meta = StoreBundleMeta {
            namespace: Namespace::PUBLIC, toolchain: pin.as_str(), target: target.as_str(), cfg: "release",
        };
        let seal = |records: &[(RecordRef, &[u8])]| {
            let mut raw = std::vec::Vec::new_in(alloc);
            seal_segment(Namespace::PUBLIC, records, &mut raw).expect("seal segment");
            raw
        };
        let pack = |segments: &[&[u8]]| {
            let mut wire = OwnVec::new_in(alloc);
            pack_store_bundle(meta, segments, &mut wire, alloc).expect("pack bundle");
            wire
        };
        let pointer = |name: ContentId, dest: ContentId| {
            let mut payload = [0u8; 70];
            payload[..6].copy_from_slice(&PTR_RECORD_MAGIC);
            payload[6..38].copy_from_slice(&name.0);
            payload[38..].copy_from_slice(&dest.0);
            (RecordRef { key: pointer_record_key(&name.0), tag: ReservedTag::Drive.tag() }, payload)
        };
        let code = ContentId::of("sysroot code", b"body");
        let name = ContentId::of("sysroot pointer", b"entry");
        let (record, payload) = pointer(name, code);
        let seg0 = seal(&[(RecordRef { key: code, tag: ReservedTag::Code.tag() }, b"body")]);
        let span_key = ContentId::of("sysroot metadata", b"span");
        let seg1 = seal(&[
            (record, &payload),
            (RecordRef { key: span_key, tag: SpanTable::TAG }, b"span"),
        ]);
        let other_key = ContentId::of("sysroot metadata", b"other");
        let seg2 = seal(&[
            (RecordRef { key: other_key, tag: SpanTable::TAG }, b"other"),
        ]);

        type Store = Lent<bstd::io::LentDriver, StoreAlloc>;
        let pull = |lent: &Store, segments: &[&[u8]], cached: u32| {
            let wire = pack(segments);
            let bytes = wire.as_slice();
            let header = inspect_store_bundle(bytes).expect("header");
            let prefix_len = bundle_prefix_len(&header).expect("prefix length");
            let mut probed = false;
            let stage = fetch_sysroot_with_range_probe(
                lent, tc, target, "release", Some(header.digest), None, None, 2, shared,
                "https://example.test/closure.bzex01",
                |_, _| probed = true,
                |start, end| {
                    let end = if start == 0 { end.min(prefix_len) } else { end };
                    let start = usize::try_from(start).expect("range start");
                    let end = usize::try_from(end).expect("range end");
                    Ok(RangeResponse::Partial {
                        bytes: bytes[start..end].to_vec(),
                        etag: None,
                        total_len: Some(u64::try_from(bytes.len()).expect("wire length")),
                    })
                },
                || Ok(bytes.to_vec()),
                |body, decoder, sha256, on_raw| {
                    sha256.update(&body);
                    decoder.feed_raw_segments(&body, &mut *on_raw).map_err(SysrootError::Bundle)?;
                    Ok(())
                },
            ).expect("verified transfer");
            assert_eq!(probed, cached != 0);
            assert_eq!(stage.segments_cached, cached);
            assert_eq!(stage.segments_fetched, header.segment_count - cached);
            commit_verified_sysroot(lent, tc, None, None, &stage, ShardPolicy::Bundled)
        };
        let reject = |lent: &Store, segments: &[&[u8]], cached| {
            let generation = lent.generation();
            let roots = lent.roots();
            let pending = lent.has_pending_roots();
            let puts = lent.counts().puts;
            let commits = lent.counts().commits;
            expect_global_shard(
                pull(lent, segments, cached),
                "code pointer target is outside the sysroot bundle",
            );
            assert_eq!(lent.generation(), generation);
            assert_eq!(lent.roots(), roots);
            assert_eq!(lent.has_pending_roots(), pending);
            assert_eq!(lent.counts().puts, puts);
            assert_eq!(lent.counts().commits, commits);
        };

        let complete = [seg0.as_slice(), seg1.as_slice()];
        let warm = open("/closure-warm", 501);
        pull(&warm, &complete, 0).expect("cold install");
        pull(&warm, &complete, 2).expect("fully cached install");
        let partial = open("/closure-partial", 502);
        pull(&partial, &[&seg0], 0).expect("cache code");
        pull(&partial, &complete, 1).expect("fresh pointer to cached code");
        let repacked = seal(&[
            (RecordRef { key: code, tag: ReservedTag::Code.tag() }, b"body"),
            (RecordRef { key: ContentId::of("sysroot metadata", b"new"), tag: SpanTable::TAG }, b"new"),
        ]);
        pull(&partial, &[&seg1, &repacked], 1).expect("cached pointer to freshly supplied code");
        for lent in [&warm, &partial] {
            assert_eq!(lent.pointed(ReservedTag::Code.tag(), &CasKey(name)).expect("pointer"), Some(CasKey(code)));
        }

        reject(&open("/closure-missing", 503), &[&seg1], 0);
        reject(&warm, &[&seg1], 1);
        reject(&warm, &[&seg1, &seg2], 1);
        assert!(warm.get(&CasKey(other_key)).expect("rejected seg2 record").is_none());
        let other = open("/closure-other", 504);
        pull(&other, &[&seg0, &seg2], 0).expect("cache code and unrelated segment");
        assert!(other.get(&CasKey(code)).expect("local code").is_some());
        reject(&other, &[&seg1, &seg2], 1);

        // Keep the original edge closed so only the extra edge can cause rejection.
        let wire = pack(&[&seg1]);
        let prefix = parse_bundle_prefix_checked(wire.as_slice(), None, StoreBundleLimits::DEFAULT, shared)
            .expect("pointer segment prefix");
        let receipt = segment_membership_key(&prefix.entries.as_slice()[0].extent.id);
        assert_eq!(warm.tag_of(&receipt).expect("receipt"), Some(ReservedTag::Drive.tag()));
        for (dest, path, nonce) in [
            (receipt.0, "/closure-receipt", 505),
            (name, "/closure-name", 506),
            (span_key, "/closure-noncode", 507),
        ] {
            let (edge, body) = pointer(ContentId::of("sysroot pointer", b"extra"), dest);
            let extra = seal(&[(edge, &body)]);
            let invalid = [seg0.as_slice(), seg1.as_slice(), extra.as_slice()];
            reject(&open(path, nonce), &invalid, 0);
            reject(&warm, &invalid, 2);
        }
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
        for seg_idx in 0..5u32 {
            let mut recs: std::vec::Vec<(RecordRef, std::vec::Vec<u8>)> = std::vec::Vec::new();
            for rec_i in 0..4u32 {
                let mut payload = std::vec::Vec::with_capacity(4096);
                for b in 0..1024u32 {
                    payload.extend_from_slice(&(seg_idx * 100_000 + rec_i * 2_000 + b).to_le_bytes());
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
        let bundle_len = bstd::int::Cast::<usize, u64>::widen(bundle_v2.len());
        let offset = |at: u64| usize::try_from(at).expect("bundle offset");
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
        ).and_then(|stage| commit_verified_sysroot(&lent, tc, None, None, &stage, ShardPolicy::Bundled))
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
                let slice_end = offset(cap.min(end)).min(bundle_v2.len());
                Ok(RangeResponse::Partial {
                    bytes: bundle_v2.as_slice()[offset(start)..slice_end].to_vec(),
                    etag: Some("\"etag-v2\"".to_owned()),
                    total_len: Some(bundle_len),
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
        ).and_then(|stage| commit_verified_sysroot(&lent, tc, None, None, &stage, ShardPolicy::Bundled))
        .expect("incremental range fetch v2");
        assert_eq!(v2_full_calls, 0, "warm store must not fall back to full GET when server supports 206");
        assert_eq!(v2_range_calls, 2, "1 prefix probe + 1 coalesced missing segment range");
        assert_eq!(inc.segments_cached, 4);
        assert_eq!(inc.segments_fetched, 1);
        assert!(inc.bytes_saved_via_range > 0, "must report exact bytes saved via HTTP Range");
        assert!(
            inc.wire_bytes < bundle_len / 2,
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
            2,
            shared,
            "https://example.test/v2.bzex01",
            |_, _| {},
            |start, end| {
                noop_ranges += 1;
                let slice_end = offset(end.min(dir_len)).min(bundle_v2.len());
                Ok(RangeResponse::Partial {
                    bytes: bundle_v2.as_slice()[offset(start)..slice_end].to_vec(),
                    etag: Some("\"etag-v2\"".to_owned()),
                    total_len: Some(bundle_len),
                })
            },
            || -> Result<std::vec::Vec<u8>, SysrootError> { unreachable!("up-to-date store must not open full GET") },
            |_, _, _, _| unreachable!("up-to-date store must not stream full GET"),
        ).and_then(|stage| commit_verified_sysroot(&lent, tc, None, None, &stage, ShardPolicy::Bundled))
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
        ).and_then(|stage| commit_verified_sysroot(&lent, tc, None, None, &stage, ShardPolicy::Bundled))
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
            2,
            shared,
            "https://example.test/v2-pinned.bzex01",
            |_, _| {},
            |start, end| {
                pinned_ranges += 1;
                let slice_end = offset(end.min(dir_len)).min(bundle_v2.len());
                Ok(RangeResponse::Partial {
                    bytes: bundle_v2.as_slice()[offset(start)..slice_end].to_vec(),
                    etag: Some("\"etag-v2\"".to_owned()),
                    total_len: Some(bundle_len),
                })
            },
            || -> Result<std::vec::Vec<u8>, SysrootError> {
                unreachable!("already-verified pinned bundle must not re-download")
            },
            |_, _, _, _| unreachable!("already-verified pinned bundle must not re-stream"),
        ).and_then(|stage| commit_verified_sysroot(&lent, tc, None, None, &stage, ShardPolicy::Bundled))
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
        let seeded = fetch_sysroot_with_range_probe(
            &lent_tamper,
            tc,
            target,
            "release",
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
        ).and_then(|stage| commit_verified_sysroot(&lent_tamper, tc, None, None, &stage, ShardPolicy::Bundled))
        .expect("seed tamper store");
        assert_eq!(seeded.header.digest, sum_v1.digest);
        let prior_generation = lent_tamper.generation();
        let err = fetch_sysroot_with_range_probe(
            &lent_tamper,
            tc,
            target,
            "release",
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
                        bytes: bundle_v2.as_slice()[..offset(dir_len)].to_vec(),
                        etag: Some("\"etag-v2\"".to_owned()),
                        total_len: Some(bundle_len),
                    })
                } else {
                    let mut slice = bundle_v2.as_slice()[offset(start)..offset(end)].to_vec();
                    let last = slice.len() - 1;
                    slice[last] ^= 0x01;
                    Ok(RangeResponse::Partial {
                        bytes: slice,
                        etag: Some("\"etag-v2\"".to_owned()),
                        total_len: Some(bundle_len),
                    })
                }
            },
            || -> Result<std::vec::Vec<u8>, SysrootError> {
                unreachable!("tampered 206 must fail loudly, never fall back")
            },
            |_, _, _, _| unreachable!("tampered 206 must fail loudly"),
        ).and_then(|stage| commit_verified_sysroot(&lent_tamper, tc, None, None, &stage, ShardPolicy::Bundled))
        .expect_err("1-bit tampered range segment must be rejected");
        match err {
            SysrootError::Bundle(_) => {}
            other => {
                let shown = format!("{other}");
                bstd::error::ignored(other, TestIgnore::UnexpectedInAssert);
                panic!("expected Bundle error on tampered range, got: {shown}");
            }
        }
        assert_eq!(lent_tamper.generation(), prior_generation);
        assert!(!lent_tamper.has_pending_roots());
        assert!(
            lent_tamper.get(&seg_keys[4]).expect("probe rejected seg").is_none(),
            "rejected range segment must write zero bytes to store"
        );
    }
}

#[cfg(feature = "fetch")]
use shard_http::ShardHttp;

#[cfg(feature = "fetch")]
mod shard_http {
    use core::time::Duration;
    use std::collections::BTreeMap;
    use std::time::Instant;

    use blaze_core::chan;
    use blaze_fetch::shard_cas::{
        RemoteShardError as Error, RemoteShardMiss as Miss, RemoteShardSecurityError as Security, Request,
    };
    use blaze_http::driver::{Fetched, Handle};
    use blaze_http::{IoWhy, Kind, Step};
    use blaze_own::{Heap, SharedAlloc};

    const REQUEST: Duration = Duration::from_secs(15);
    const BATCH: Duration = Duration::from_secs(60);
    type Reply = Result<Vec<u8>, Error>;

    /// One dedicated driver for both discovery and payloads. Dropping its last
    /// handle posts Stop, including on early return with other GETs in flight.
    pub(super) struct ShardHttp<'a> {
        base: &'a str,
        alloc: SharedAlloc<'static>,
        handle: Option<Handle>,
        width: usize,
        deadline: Instant,
    }

    impl<'a> ShardHttp<'a> {
        pub(super) fn new(base: &'a str, heap: &'static Heap, max_in_flight: usize) -> Result<Self, Error> {
            let deadline = Instant::now().checked_add(BATCH).ok_or_else(|| Error::Miss(Miss::Timeout))?;
            if base.strip_prefix("https://").map_or(true, |rest| rest.is_empty() || rest.starts_with('/'))
                || base.contains(['?', '#', '@', '\\'])
                || base.bytes().any(|byte| !byte.is_ascii_graphic())
            {
                return Err(Error::Local("shard CAS needs an HTTPS origin without query or fragment".into()));
            }
            if !(1..=blaze_fetch::shard_cas::MAX_IN_FLIGHT).contains(&max_in_flight) {
                return Err(Error::Local(format!("invalid shard CAS concurrency {max_in_flight}")));
            }
            let alloc = heap.shared();
            let places = blaze_http::roots::Places { cert_file: None, cert_dir: None };
            let tls = blaze_http::roots::system(places, heap.alloc())
                .map_err(|e| Error::Local(format!("shard CAS TLS roots: {e}")))?;
            let mut config = blaze_http::Config::new(blaze_http::ConfigOpts {
                tls, user_agent: super::SYSROOT_USER_AGENT, timeout: REQUEST, alloc,
            });
            config.redirects = 0;
            let handle = Handle::spawn(blaze_http::Client::new(config), max_in_flight)
                .map_err(|e| match e {
                    blaze_http::driver::SpawnError::TimedOut(_) => Error::Miss(Miss::Timeout),
                    blaze_http::driver::SpawnError::Thread(_) | blaze_http::driver::SpawnError::Driver(_)
                    | blaze_http::driver::SpawnError::NoWaker | blaze_http::driver::SpawnError::Ended
                    | blaze_http::driver::SpawnError::UdpBind { .. } => Error::Local(format!("shard CAS HTTP driver: {e}")),
                })?;
            Ok(Self {
                base: base.trim_end_matches('/'), alloc, handle: Some(handle), width: max_in_flight, deadline,
            })
        }

        pub(super) fn get(&mut self, requests: &[Request]) -> Result<Vec<Vec<u8>>, Error> {
            self.request_wave(requests, false)?.into_iter().collect()
        }

        pub(super) fn get_inline(&mut self, requests: &[Request]) -> Result<Vec<Reply>, Error> {
            self.request_wave(requests, true)
        }

        fn request_wave(&mut self, requests: &[Request], inline: bool) -> Result<Vec<Reply>, Error> {
            // Keep the connection pool only on success. No other handle may
            // outlive this batch and keep cancelled requests running.
            let handle = self.handle.take().ok_or_else(|| Error::Local("shard CAS driver stopped".into()))?;
            // Keep every received object for authentication even if another
            // request times out. Unanswered slots retain the timeout refusal.
            let mut bodies = vec![Err(Error::Miss(Miss::Timeout)); requests.len()];
            match self.collect(&handle, requests, inline, &mut bodies) {
                Ok(()) => self.handle = Some(handle),
                Err(Error::Miss(Miss::Timeout)) if inline => {}
                Err(why) => return Err(why),
            }
            Ok(bodies)
        }

        fn collect(&self, handle: &Handle, requests: &[Request], inline: bool, bodies: &mut [Reply]) -> Result<(), Error> {
            use blaze_fetch::shard_cas::{INLINE_PREFIX, MAX_BATCH_BYTES, MAX_EXTENT_BYTES};
            let (tx, rx) = chan::unbounded();
            let mut next = requests.iter().enumerate();
            let mut active = BTreeMap::new();
            let mut remaining_bytes = MAX_BATCH_BYTES;
            loop {
                // Refill on each completion, including out-of-order completions.
                while active.len() < self.width {
                    // Inline lengths are unknown until the reply. Reserve a
                    // worst-case response per active slot, releasing unused
                    // capacity on completion instead of waiting for a wave.
                    if inline && !active.is_empty() && active.len() >= remaining_bytes / MAX_EXTENT_BYTES {
                        break;
                    }
                    let Some((index, request)) = next.next() else { break };
                    let url = format!("{}/{}", self.base, request.path);
                    let mut get = blaze_http::Request::get(&url, self.alloc);
                    get.gzip = false;
                    let limit = if inline { request.limit.min(remaining_bytes + INLINE_PREFIX) } else { request.limit };
                    get.most = u64::try_from(limit).map_err(|e| Error::Local(format!("shard limit: {e}")))?;
                    get.https_only = true;
                    let now = Instant::now();
                    let until = self.deadline.min(now.checked_add(REQUEST).ok_or_else(|| Error::Miss(Miss::Timeout))?);
                    let within = remaining(until)?;
                    let id = u64::try_from(index).map_err(|e| Error::Local(format!("shard request ID: {e}")))?;
                    active.insert(id, until);
                    handle.fetch(get, within, id, &tx);
                }
                // Monotone request IDs also order the absolute deadlines.
                let Some((_, &first)) = active.first_key_value() else { return Ok(()) };
                let (id, answer) = rx.recv_timeout_named("signed shard CAS response", remaining(first)?)
                    .map_err(|err| match err {
                        chan::RecvTimeoutError::Timeout => Error::Miss(Miss::Timeout),
                        chan::RecvTimeoutError::Disconnected => Error::Local("shard CAS driver disconnected".into()),
                    })?;
                let until = active.remove(&id).ok_or_else(|| Error::Local(format!("unexpected shard response {id}")))?;
                let index = usize::try_from(id).map_err(|e| Error::Local(format!("shard response ID: {e}")))?;
                let response = match answer {
                    Fetched::Answered { status, body, .. } => {
                        check_status(status).and_then(|()| {
                            if inline {
                                let len = body.as_slice().len().checked_sub(INLINE_PREFIX)
                                    .ok_or_else(|| Error::Security(Security::InvalidLength))?;
                                remaining_bytes = remaining_bytes.checked_sub(len)
                                    .ok_or_else(|| Error::Security(Security::InvalidLength))?;
                            }
                            Ok(body.as_slice().to_vec())
                        })
                    }
                    Fetched::TimedOut => Err(Error::Miss(Miss::Timeout)),
                    Fetched::Failed(error) => Err(classify(&error.kind)),
                };
                bodies[index] = match response {
                    Err(why @ Error::Miss(_)) if inline => Err(why),
                    Err(why) => return Err(why),
                    Ok(bytes) => Ok(bytes),
                };
                remaining(until)?;
            }
        }
    }

    fn remaining(deadline: Instant) -> Result<Duration, Error> {
        deadline.checked_duration_since(Instant::now()).filter(|d| !d.is_zero()).ok_or_else(|| Error::Miss(Miss::Timeout))
    }

    fn check_status(status: u16) -> Result<(), Error> {
        match status {
            200 => Ok(()),
            404 => Err(Error::Miss(Miss::NotFound)),
            408 | 504 => Err(Error::Miss(Miss::Timeout)),
            429 | 500..=503 | 505..=599 => Err(Error::Miss(Miss::Transport(format!("HTTP {status}")))),
            other => Err(Error::Security(Security::Response(format!("unexpected shard HTTP status {other}")))),
        }
    }

    fn classify(kind: &Kind<'_>) -> Error {
        match kind {
            Kind::NoAnswer { .. } | Kind::Stalled { .. } => Error::Miss(Miss::Timeout),
            Kind::Io { step: Step::Connect | Step::Send | Step::Proxy, why: IoWhy::System(_), .. }
            | Kind::Io { why: IoWhy::ClosedBeforeAnswer | IoWhy::ProxyConnect { .. } | IoWhy::ProxyResolve { .. }, .. } => {
                Error::Miss(Miss::Transport(kind.to_string()))
            }
            // TLS failures, malformed/truncated responses and size overruns
            // must never select the ordinary local compilation miss path.
            Kind::Io { .. } | Kind::TooBig { .. } | Kind::Gzip(_) | Kind::NotHttps
            | Kind::Downgraded { .. } | Kind::Redirects { .. } | Kind::RedirectsNowhere { .. }
            | Kind::Url(_) | Kind::Header(_) | Kind::InUse => Error::Security(Security::Response(kind.to_string())),
        }
    }

    #[cfg(test)]
    #[test]
    fn only_absence_or_unavailability_is_a_miss() {
        assert!(matches!(check_status(404), Err(Error::Miss(Miss::NotFound))));
        assert!(matches!(check_status(206), Err(Error::Security(Security::Response(_)))));
        assert!(matches!(remaining(Instant::now()), Err(Error::Miss(Miss::Timeout))));
        assert!(matches!(check_status(408), Err(Error::Miss(Miss::Timeout))));
        let alloc = blaze_own::testing::heap().shared();
        let host = || blaze_own::String::from_str_in("example.test", alloc);
        let inaccessible = Kind::Io {
            step: Step::Connect, host: host(), port: 443,
            why: IoWhy::System(blaze_own::String::from_str_in("unreachable", alloc)),
        };
        assert!(matches!(classify(&inaccessible), Error::Miss(Miss::Transport(_))));
        let truncated = Kind::Io { step: Step::Head, host: host(), port: 443, why: IoWhy::ClosedInHead };
        assert!(matches!(classify(&truncated), Error::Security(Security::Response(_))));
        let large = Kind::TooBig { most: 16_384, said: Some(16_385), decoded: false };
        assert!(matches!(classify(&large), Error::Security(Security::Response(_))));
    }
}
