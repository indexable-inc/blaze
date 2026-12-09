//! `blaze sysroot pack` & `blaze sysroot fetch`: streaming `BZSB01` (`BZWC01`-backed) pre-indexed
//! `std`/`bstd` sysroot store bundles + pinned toolchain shelf straight into `~/.blaze/store` and
//! `~/.blaze/toolchain`.
//!
//! Replaces slow `.tar.xz` archives and 5,000-file APFS/ext4 untar storms with ONE content-addressed
//! `BZSB01` wire stream served from plain public R2 (`https://blaze-releases.ix.dev/sysroot/<pin>/sysroot-<target>.bzsb01`):
//! 1. `StreamBundleDecoder` validates the 256-byte header, coordinates, digest pin, and segment
//!    directory from the first ~4 KB before allocating segment buffers.
//! 2. As each `BZS1` (`BZWC01`) segment arrives over HTTPS (or `--file`), worker threads decode and
//!    verify its canonical `BLPS` BLAKE3 digest in parallel across cores (`Max`, not `Sum`), while
//!    streaming SHA-256 hashes every wire byte against optional `--sha256`.
//! 3. ONLY AFTER the final byte arrives, `StreamBundleDecoder::finish` proves the bundle-wide
//!    BLAKE3 digest, optional `--sha256` matches, AND every segment passes verification, all
//!    verified shelf files, code pointers, and CAS records are committed atomically into
//!    `~/.blaze/toolchain` and `~/.blaze/store` (pinned under `tool.<pin>` in `Namespace::LOCAL`).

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
use blaze_keyed::exec::RecordRef;
use blaze_keyed::kind::{ReservedTag, Tag, TagReach, reach_of};
use blaze_keyed::store::StoreError;
use blaze_own::{Alloc, Heap, SharedAlloc, Vec as OwnVec};
use blaze_remote::store_bundle::{
    StoreBundleError, StoreBundleExpect, StoreBundleHeader, StoreBundleLimits, StoreBundleMeta,
    StoreBundleSummary, StreamBundleDecoder, StreamSegmentMeta, pack_store_bundle,
    verify_stream_segment,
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
use crate::graph::TargetTriple;
use crate::store::plain_place::StoreAlloc;
use crate::store::roots::{RootError, RootName, keep_toolchain};
use crate::store::{HomeRoot, open_for_command};

/// Default public R2 base URL serving `sysroot/<pin>/sysroot-<target>.bzsb01` bundles.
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

/// Embedded toolchain shelf file envelope inside `BZSB01`: `b"BZSH01" || file_id(32) || bytes`.
const SHELF_RECORD_MAGIC: [u8; 6] = *b"BZSH01";
const SHELF_KEY_DOMAIN: &str = "blaze sysroot shelf file v1";

/// Embedded code-pointer envelope inside `BZSB01`: `b"BZPT01" || ptr_key(32) || target_key(32)`.
const PTR_RECORD_MAGIC: [u8; 6] = *b"BZPT01";
const PTR_KEY_DOMAIN: &str = "blaze sysroot code pointer v1";

/// Why `sysroot_stream.rs` explicitly ignores a non-fatal cleanup or formatting error.
#[derive(Clone, Copy)]
enum SysrootIgnore {
    HelpFormat,
    CleanupPartFile,
    ProgressLine,
    CancelWakeup,
    SymlinkExists,
    SupersededPumpError,
}

impl bstd::error::Why for SysrootIgnore {
    fn id(self) -> &'static str {
        match self {
            SysrootIgnore::HelpFormat => "formatting `blaze sysroot --help` into an in-memory string cannot fail",
            SysrootIgnore::CleanupPartFile => "best-effort removal of a temporary `.part` file after a write error",
            SysrootIgnore::ProgressLine => "progress lines on stderr are informational and must not abort a verified fetch",
            SysrootIgnore::CancelWakeup => "worker channel already closed after an earlier decode failure",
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
    ShelfInvalid { digest: [u8; 32], what: &'static str },
    SealSegment(StoreError),
    Bundle(StoreBundleError),
    Sha256Mismatch { expected: [u8; 32], actual: [u8; 32] },
    InvalidReleasesUrl { url: std::string::String },
    InvalidFetchUrl { url: std::string::String },
    InvalidHexDigest { flag: &'static str, text: std::string::String },
    Io { action: &'static str, path: std::string::String, why: std::io::Error },
    Http { url: std::string::String, detail: std::string::String },
    HttpStatus { url: std::string::String, status: u16 },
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
                write!(f, "sysroot BZSB01 bundle contains zero segments/records; refusing empty install")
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
            Self::ShelfInvalid { digest, what } => write!(
                f,
                "sysroot toolchain shelf blob {} invalid: {what}",
                blaze_hex::Hex(digest)
            ),
            Self::SealSegment(err) => write!(f, "sealing sysroot BLPS segment: {err}"),
            Self::Bundle(err) => write!(f, "sysroot BZSB01 bundle: {err}"),
            Self::Sha256Mismatch { expected, actual } => write!(
                f,
                "sysroot BZSB01 SHA-256 mismatch: expected {}, got {}",
                blaze_hex::Hex(expected),
                blaze_hex::Hex(actual)
            ),
            Self::InvalidReleasesUrl { url } => {
                write!(f, "BLAZE_RELEASES={url:?} must start with `https://`")
            }
            Self::InvalidFetchUrl { url } => {
                write!(f, "sysroot fetch URL {url:?} must start with `https://`")
            }
            Self::InvalidHexDigest { flag, text } => {
                write!(f, "invalid `{flag}` {text:?}: expected 64 lowercase hexadecimal characters")
            }
            Self::Io { action, path, why } => write!(f, "{action} `{path}`: {why}"),
            Self::Http { url, detail } => write!(f, "streaming sysroot from {url}: {detail}"),
            Self::HttpStatus { url, status } => {
                write!(f, "streaming sysroot from {url}: HTTP {status} (expected 200 OK)")
            }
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

/// Canonical public R2 URL for the pinned sysroot `BZSB01` bundle.
pub(crate) fn default_sysroot_url(releases_base: &str, toolchain: ToolchainId, target: TargetTriple) -> std::string::String {
    let base = releases_base.trim_end_matches('/');
    let pin = toolchain.hex();
    format!("{base}/sysroot/{}/sysroot-{}.bzsb01", pin.as_str(), target.as_str())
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

/// Owned verified record extracted from one decoded `BZS1` segment so worker threads can verify in
/// parallel and hand verified payloads back to the single atomic store commit.
struct VerifiedRecord {
    key: ContentId,
    tag: Tag,
    payload: std::vec::Vec<u8>,
}

struct VerifiedSegmentBatch {
    index: u32,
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
    pub header: StoreBundleHeader,
    pub records_installed: usize,
    pub shelf_files_installed: usize,
    pub wire_bytes: u64,
}

/// Walks every record reachable from `tool.<toolchain>` in `lent` (deduplicated, preserving code
/// pointers via `BZPT01`), optionally embeds the verified pinned toolchain shelf (`BZSH01`) from
/// `shelf_dir`, partitions into ~2 MiB canonical `BLPS` segments, packs into one deterministic
/// `BZSB01` bundle, and atomically writes `out_path`.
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
    if reach_of(indexes.tag) != TagReach::Indexes {
        return Err(SysrootError::WalkNotIndexed { root, key: at });
    }

    let mut owned_envelopes: std::vec::Vec<(RecordRef, std::vec::Vec<u8>)> = std::vec::Vec::new();
    let mut borrowed_records: std::vec::Vec<(RecordRef, &[u8])> = std::vec::Vec::new();

    for index in indexes.bytes.chunks_exact(32).map(key_of) {
        let Some(keys) = lent.get(&index).map_err(|why| SysrootError::WalkStore { root, why })? else {
            return Err(SysrootError::WalkMissing { root, key: index });
        };
        if reach_of(keys.tag) != TagReach::IndexKeys {
            return Err(SysrootError::WalkNotIndexed { root, key: index });
        }
        for key in keys.bytes.chunks_exact(32).map(key_of) {
            match lent.get(&key) {
                Ok(Some(record)) => {
                    if record.tag == ReservedTag::Pointer.tag() {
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
                        Ok(None) | Err(LentError::TargetGone { .. }) => {}
                        Err(why) => return Err(SysrootError::WalkStore { root, why }),
                    }
                }
                Err(why) => return Err(SysrootError::WalkStore { root, why }),
            }
        }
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
    raw_records.dedup_by_key(|(r, _)| r.key);
    if raw_records.is_empty() {
        return Err(SysrootError::NoToolchainRecords { root, target: target.as_str() });
    }

    // Partition into ~2 MiB canonical `BLPS` segments so streaming consumers decode & verify
    // segments in parallel across cores as soon as each segment arrives.
    let mut segments_owned: std::vec::Vec<std::vec::Vec<u8, Alloc<'static>>> = std::vec::Vec::new();
    let mut start = 0usize;
    while start < raw_records.len() {
        let mut end = start;
        let mut bytes_acc = 0usize;
        while end < raw_records.len() {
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
    let summary = pack_store_bundle(meta, &seg_slices, &mut bundle_bytes, alloc)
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
) -> Result<(StoreBundleHeader, u64, std::vec::Vec<VerifiedSegmentBatch>), SysrootError>
where
    F: FnMut(
        &mut StreamBundleDecoder<SharedAlloc<'static>>,
        &mut Sha256,
        &mut dyn FnMut(StreamSegmentMeta, OwnVec<u8, SharedAlloc<'static>>) -> Result<(), &'static str>,
    ) -> Result<(), SysrootError>,
{
    let worker_count = workers.clamp(1, MAX_DECODE_WORKERS);
    let mut decoder = StreamBundleDecoder::new_checked(Some(expected), StoreBundleLimits::DEFAULT, shared)
        .map_err(SysrootError::Bundle)?;
    let mut sha256 = Sha256::new();

    let (work_tx, work_rx) = chan::bounded::<(StreamSegmentMeta, OwnVec<u8, SharedAlloc<'static>>)>(worker_count * 2);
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
                        VerifiedSegmentBatch { index: meta.index, records }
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

        let mut send_fn = |meta: StreamSegmentMeta, wire: OwnVec<u8, SharedAlloc<'static>>| -> Result<(), &'static str> {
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
        if let Some(want_sha) = expected_sha256 {
            let actual_sha = sha256.finish();
            if actual_sha != want_sha {
                return Err(SysrootError::Sha256Mismatch { expected: want_sha, actual: actual_sha });
            }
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
        Ok((header, wire_bytes, batches))
    })
}

/// Atomically installs verified shelf blobs (`BZSH01`), code pointers (`BZPT01`), and CAS records
/// into `Namespace::LOCAL` of `lent`, pins under `tool.<toolchain>`, and commits in ONE flip.
fn commit_verified_sysroot<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    toolchain: ToolchainId,
    shelf_dir: Option<&Path>,
    v2_toolchain_link: Option<&Path>,
    header: StoreBundleHeader,
    wire_bytes: u64,
    batches: &[VerifiedSegmentBatch],
) -> Result<FetchReport, SysrootError> {
    let mut installed_keys = std::vec::Vec::new();
    let mut pointers: std::vec::Vec<(CasKey, CasKey)> = std::vec::Vec::new();
    let mut shelf_blobs: std::vec::Vec<([u8; 32], &[u8])> = std::vec::Vec::new();

    // First validate every embedded shelf/pointer envelope BEFORE mutating disk or store.
    for batch in batches {
        for rec in &batch.records {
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
                    pointers.push((CasKey(ContentId(ptr_raw)), CasKey(ContentId(tgt_raw))));
                    continue;
                }
            }
            // Always file fetched sysroot records under `Namespace::LOCAL`: never admit fetched
            // network bytes into `Namespace::PUBLIC` even on a `publish`-featured binary.
            let cas_key = CasKey(rec.key);
            lent.put(&cas_key, Namespace::LOCAL, rec.tag, &rec.payload)
                .map_err(SysrootError::StorePut)?;
            installed_keys.push(cas_key);
        }
    }

    for (ptr_key, tgt_key) in pointers {
        lent.point(ReservedTag::Code.tag(), &ptr_key, &tgt_key)
            .map_err(SysrootError::StorePut)?;
        installed_keys.push(ptr_key);
        installed_keys.push(tgt_key);
    }

    installed_keys.sort_unstable();
    installed_keys.dedup();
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
            if !dst.is_file() {
                write_atomic_exclusive(&dst, body)?;
            }
            shelf_files_installed += 1;
        }
        #[cfg(unix)]
        if let Some(link_path) = v2_toolchain_link
            && !link_path.exists()
        {
            if let Some(parent) = link_path.parent() {
                let _ = std::fs::create_dir_all(parent);
            }
            if let Err(err) = std::os::unix::fs::symlink(dir, link_path) {
                bstd::error::ignored(err, SysrootIgnore::SymlinkExists);
            }
        }
    }

    if !installed_keys.is_empty() {
        let _ = keep_toolchain(lent, toolchain, &installed_keys, &[])
            .map_err(SysrootError::StoreRoot)?;
        let _ = lent.commit().map_err(SysrootError::StoreCommit)?;
    }

    Ok(FetchReport {
        header,
        records_installed: installed_keys.len(),
        shelf_files_installed,
        wire_bytes,
    })
}

/// Streams a local `.bzsb01` bundle file through [`StreamBundleDecoder`] + parallel `BZWC01`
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
    let (header, wire_bytes, batches) = stream_decode_parallel(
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
    commit_verified_sysroot(lent, toolchain, shelf_dir, v2_toolchain_link, header, wire_bytes, &batches)
}

/// Streams a `BZSB01` sysroot bundle over HTTPS from `url` through [`StreamBundleDecoder`] +
/// parallel `BZWC01` workers and commits atomically into `lent` + optional `shelf_dir`.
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
    let handle = blaze_http::driver::Handle::spawn(blaze_http::Client::new(config), 2).map_err(|e| {
        SysrootError::Http { url: url.to_owned(), detail: format!("HTTP driver spawn: {e}") }
    })?;
    let request = blaze_http::Request {
        method: blaze_http::Method::Get,
        url: blaze_own::String::from_str_in(url, shared),
        range: None,
        headers: OwnVec::new_in(shared),
        body: OwnVec::new_in(shared),
        gzip: false,
        most: MAX_BUNDLE_WIRE_BYTES,
        https_only: true,
    };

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

    let mut answer = handle.ask(request);
    let mut announced_dir = false;
    let (header, wire_bytes, batches) = stream_decode_parallel(
        expect,
        expected_sha256,
        workers,
        shared,
        |decoder, sha256, on_raw| {
            let mut saw_head = false;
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
        },
    )?;
    commit_verified_sysroot(lent, toolchain, shelf_dir, v2_toolchain_link, header, wire_bytes, &batches)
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
        let tc = ToolchainId([0xAB; 32]);
        let url = default_sysroot_url("https://blaze-releases.ix.dev/", tc, TargetTriple::Aarch64AppleDarwin);
        assert_eq!(
            url,
            format!(
                "https://blaze-releases.ix.dev/sysroot/{}/sysroot-aarch64-apple-darwin.bzsb01",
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
        keep_toolchain(&src_lent, tc, &[k_span, k_code, k_code_ptr, k_code_rec, k_drive], &[]).expect("pin toolchain");
        src_lent.commit().expect("commit src");

        // 2. Pack into a real `.bzsb01` bundle file on disk (records + pointer + shelf manifest).
        let bundle_path = tmp_base.join("sysroot.bzsb01");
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
        assert_eq!(fetched.header.digest, packed.summary.digest);
        assert!(dst_lent.has_root(RootName::toolchain(tc).as_str()));
        assert_eq!(dst_lent.get(&k_span).expect("get span").expect("span present").bytes, spans.as_slice());
        assert_eq!(dst_lent.get(&k_code).expect("get code").expect("code present").bytes, code_payload.as_slice());
        assert_eq!(dst_lent.pointed(ReservedTag::Code.tag(), &k_code_ptr).expect("pointed"), Some(k_code));
        assert_eq!(dst_lent.get(&k_drive).expect("get drive").expect("drive present").bytes, drive_payload.as_slice());
        assert_eq!(std::fs::read(dst_shelf.join(tc.hex().as_str())).expect("installed manifest"), manifest_bytes.as_slice());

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

        // 5. CONTROL 2: tampered byte in `.bzsb01` fails cleanly and leaves destination untouched.
        let mut raw = std::fs::read(&bundle_path).expect("read bundle");
        let last = raw.len() - 1;
        raw[last] ^= 0x80;
        let bad_path = tmp_base.join("tampered.bzsb01");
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

        let _ = std::fs::remove_dir_all(&tmp_base);
    }
}
