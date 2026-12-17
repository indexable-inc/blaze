//! Durable command profiles and the BZEX01 range installer.
#![forbid(unsafe_code)]

use core::fmt;
use core::ops::Range;

use blaze_cas::Key;
use blaze_cas::plain::{ENTRY, Entry, FOOTER, Lent, Namespace};
use blaze_core::Driver;
use blaze_ids::ContentId;
use blaze_ids::extent::{ExtentId, MANIFEST_MAGIC};
use blaze_keyed::kind::{ReservedTag, Tag};
use blaze_build_script::guarded::GuardedVec;
use blaze_own::{BrandedAlloc, Heap, LinearGuard, Vec};
use blaze_profile::{
    AUXILIARY_CHIP, SEGMENT_CHIP, AppHash, CodeRecordContext, CodeRecordIdentity, CodeRecordInput, DefHash, GenerationId,
    GcPolicy, MAX_CODE_RECORD_BYTES,
    ProfileError, ProfileStore, ReclaimReport, ResolutionSource, ResolvedCommand,
    compute_code_record_hash, compute_def_hash, record_payload_digest,
};
use blaze_remote::store_bundle::{
    BUNDLE_HEADER_LEN, BundleDirEntry, BundlePrefix, StoreBundleError, StoreBundleLimits,
    bundle_prefix_len, inspect_store_bundle, parse_bundle_prefix_checked, plan_missing_segment_ranges,
    validate_bundle_header,
};
use bstd::args::Args;
use bstd::cli::{Matches, ParseOutcome, format_help_with_path_into, parse_in};
use bstd::clock::Clock;
use bstd::cx::Cx;
use bstd::entry::Status;
use bstd::env::Env;
use bstd::fs::{Content, Dir, Durable, Fs, FsError, FsKind, HomeError, ReadWrite};
use bstd::mem::Bytes;
use bstd::out::Out;
use bstd::path::{Path, PathError};

use crate::graph::TargetTriple;
use crate::prebuilt_run::{HttpStreamTransport, StreamDriverError, StreamTransport};
use crate::store::{Home, HomeRoot, plain_place::StoreAlloc};
use crate::CliError;
use blaze_fetch::stream_exec::{ByteRange, ChunkSource};

const PROFILE_FILE: &str = "profile.bzex01";
const CURRENT_FILE: &str = "current";
const PAGE_BYTES: usize = 64 * 1024;
const EXECUTABLE_CHIP: &str = "native-image-page-v1";
pub(crate) use blaze_remote::store_bundle::EXECUTABLE_PAGE_TAG;

pub(crate) enum ProfileCliError {
    Profile(ProfileError),
    Bundle(StoreBundleError),
    Fs(FsError),
    Home(HomeError),
    Path(PathError),
    Store(blaze_cas::plain::LentError),
    Transport(StreamDriverError),
    Input(&'static str),
}

#[derive(Clone, Copy)]
enum Ignore {
    DisplayFormatted,
    CleanupAfterFailure,
    DiagnosticWriteAfterFailure,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Self::DisplayFormatted => "display-formatted: CliError was formatted via Display into the caller's formatter",
            Self::CleanupAfterFailure => "cleanup-after-failure: install failure is returned after logging the store cleanup failure",
            Self::DiagnosticWriteAfterFailure => "diagnostic-write-after-failure: stderr refused the cleanup warning while returning the install failure",
        }
    }
}

impl fmt::Display for ProfileCliError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Profile(error) => write!(out, "profile rejected the operation: {error:?}"),
            Self::Bundle(error) => write!(out, "BZEX01 bundle: {error}"),
            Self::Fs(error) => write!(out, "profile storage: {error}"),
            Self::Home(error) => write!(out, "profile storage: {error}"),
            Self::Path(error) => write!(out, "profile path: {error}"),
            Self::Store(error) => write!(out, "profile CodeRecord store: {error}"),
            Self::Transport(error) => {
                let cli = crate::prebuilt_run::stream_error_to_cli(error);
                let res = fmt::Display::fmt(&cli, out);
                bstd::error::ignored(cli, Ignore::DisplayFormatted);
                res
            }
            Self::Input(error) => out.write_str(error),
        }
    }
}

impl fmt::Debug for ProfileCliError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, out)
    }
}

impl From<ProfileError> for ProfileCliError {
    fn from(error: ProfileError) -> Self { Self::Profile(error) }
}
impl From<StoreBundleError> for ProfileCliError {
    fn from(error: StoreBundleError) -> Self { Self::Bundle(error) }
}
impl From<FsError> for ProfileCliError {
    fn from(error: FsError) -> Self { Self::Fs(error) }
}
impl From<PathError> for ProfileCliError {
    fn from(error: PathError) -> Self { Self::Path(error) }
}
impl From<blaze_cas::plain::LentError> for ProfileCliError {
    fn from(error: blaze_cas::plain::LentError) -> Self { Self::Store(error) }
}

impl ProfileCliError {
    pub(crate) fn into_cli(self, alloc: StoreAlloc) -> CliError {
        CliError::Profile(blaze_own::Box::new_in(self, alloc))
    }
}

fn cli_error(error: ProfileCliError, heap: &'static Heap) -> CliError {
    error.into_cli(heap.alloc())
}

fn generation_path(cx: &Cx, generation: GenerationId) -> Result<Path, ProfileCliError> {
    let path = blaze_own::text::format(cx.frame(), core::format_args!("generations/gen-{}.bzex01", generation.raw()));
    Ok(Path::new(path.as_str())?)
}

/// The verified BZEX01 image is the transaction authority. A crash may leave current or
/// a generation snapshot unpublished. Every caller takes the same lock and repairs that
/// state before performing another mutation, including a switch away from that generation.
fn reconcile_profile(
    cx: &Cx,
    home: &Dir<ReadWrite>,
    profile: &ProfileStore<'_>,
    wire: &[u8],
) -> Result<(), ProfileCliError> {
    let Some(active) = profile.generations().active_generation() else { return Ok(()) };
    let snapshot = generation_path(cx, active.id)?;
    if home.stat(cx, &snapshot)?.is_none() {
        ensure_dir(cx, home, "generations")?;
        home.publish_new_synced(cx, &snapshot, Content::bytes(wire))?;
    }
    let pointer = blaze_own::text::format(
        cx.frame(),
        core::format_args!("gen={}\nroot={}\n", active.id.raw(), blaze_hex::Hex(&active.root_hash.0)),
    );
    let current = Path::new(CURRENT_FILE)?;
    let mut previous = Bytes::new_in(cx.frame(), "profile current");
    if home.stat(cx, &current)?.is_some() {
        home.read_all_confined(cx, &current, &mut previous)?;
    }
    if previous.as_slice() != pointer.as_bytes() {
        home.publish_synced(cx, &current, Content::bytes(pointer.as_bytes()))?;
    }
    Ok(())
}

pub(crate) fn with_profile<'id, T>(
    cx: &Cx,
    home: &Dir<ReadWrite>,
    alloc: &BrandedAlloc<'id, StoreAlloc>,
    action: impl FnOnce(&mut ProfileStore<'id>) -> Result<T, ProfileCliError>,
) -> Result<T, ProfileCliError> {
    let lock = home.lock_exclusive(cx, &Path::new("profile.lock")?)?;
    let result = (|| {
        let path = Path::new(PROFILE_FILE)?;
        let mut wire = Bytes::new_in(cx.frame(), "profile BZEX01");
        if home.stat(cx, &path)?.is_none() {
            if home.stat(cx, &Path::new(CURRENT_FILE)?)?.is_some() {
                return Err(ProfileCliError::Input("profile.bzex01 is missing while current exists"));
            }
            let mut profile = LinearGuard::new(ProfileStore::new(), |profile| profile.free(alloc));
            return action(&mut profile);
        }
        home.read_all_confined(cx, &path, &mut wire)?;
        let mut decoded = LinearGuard::new(ProfileStore::decode_wire(alloc, wire.as_slice())?, |profile| profile.free(alloc));
        reconcile_profile(cx, home, &decoded.store, wire.as_slice())?;
        action(&mut decoded.store)
    })();
    let unlock = lock.unlock(cx);
    result.and_then(|value| {
        unlock?;
        Ok(value)
    })
}

fn publish_profile<'id>(
    cx: &Cx,
    home: &Dir<ReadWrite>,
    alloc: &BrandedAlloc<'id, StoreAlloc>,
    profile: &ProfileStore<'id>,
) -> Result<(), ProfileCliError> {
    let wire = LinearGuard::new(profile.encode_wire(alloc)?, |wire| wire.free(alloc));
    let path = Path::new(PROFILE_FILE)?;
    home.publish_synced(cx, &path, Content::bytes(wire.as_bytes()))?;
    reconcile_profile(cx, home, profile, wire.as_bytes())
}

pub(crate) struct InstallOptions<'a> {
    pub command: &'a str,
    pub target: &'a str,
    pub pin_generation: bool,
    pub directory: Option<&'a str>,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct InstallReport {
    pub app_hash: AppHash,
    pub generation: GenerationId,
    pub bytes_fetched_shared: u64,
    pub fast_path_hits: u32,
    pub bytes_saved_via_range: u64,
}

#[derive(Default)]
struct RangeStats {
    bytes_fetched_shared: u64,
    fast_path_hits: u32,
    bytes_saved_via_range: u64,
}

fn promote_install<'id, D: Driver>(
    cx: &Cx,
    home: &Dir<ReadWrite>,
    lent: &Lent<D, StoreAlloc>,
    alloc: &BrandedAlloc<'id, StoreAlloc>,
    profile: &mut ProfileStore<'id>,
    options: InstallOptions<'_>,
    records: &[CodeRecordInput<'_>],
    stats: RangeStats,
) -> Result<InstallReport, ProfileCliError> {
    let app_hash = profile.install_app(alloc, options.command, options.target, records)?;
    let generation = profile.promote(alloc, options.command, app_hash)?;
    if options.pin_generation {
        profile.pin_generation(generation)?;
    }
    if let Some(dir) = options.directory {
        profile.pin_directory(alloc, dir, options.command, app_hash)?;
    }
    lent.commit()?;
    publish_profile(cx, home, alloc, profile)?;
    Ok(InstallReport {
        app_hash, generation, bytes_fetched_shared: stats.bytes_fetched_shared,
        fast_path_hits: stats.fast_path_hits, bytes_saved_via_range: stats.bytes_saved_via_range,
    })
}

fn page_key(digest: ExtentId) -> Key {
    Key(ContentId(digest.0))
}

/// Iterate a BLPS index after BundleDirEntry::decode_raw or verify_raw has
/// checked its geometry, key ordering and every payload range.
pub(crate) fn bundle_records(
    entry: BundleDirEntry,
    raw: &[u8],
) -> Result<impl Iterator<Item = Result<(ContentId, Tag, &[u8]), ProfileCliError>>, ProfileCliError> {
    let count = usize::try_from(entry.record_count).map_err(|_| ProfileCliError::Input("bundle record count overflow"))?;
    let index_len = count.checked_mul(ENTRY).ok_or_else(|| ProfileCliError::Input("bundle index size overflow"))?;
    let end = raw.len().checked_sub(FOOTER).ok_or_else(|| ProfileCliError::Input("bundle segment missing footer"))?;
    let start = end.checked_sub(index_len).ok_or_else(|| ProfileCliError::Input("bundle segment missing index"))?;
    let index = raw.get(start..end).ok_or_else(|| ProfileCliError::Input("invalid bundle index range"))?;
    Ok(index.chunks_exact(ENTRY).map(move |row| {
        let record = Entry::decode(row).map_err(ProfileCliError::Input)?;
        let at = usize::try_from(record.at).map_err(|_| ProfileCliError::Input("bundle record offset overflow"))?;
        let len = usize::try_from(record.len).map_err(|_| ProfileCliError::Input("bundle record length overflow"))?;
        let limit = at.checked_add(len).ok_or_else(|| ProfileCliError::Input("bundle record end overflow"))?;
        let payload = raw.get(at..limit).filter(|_| limit <= start).ok_or_else(|| ProfileCliError::Input("bundle record outside payload"))?;
        Ok((record.key, record.tag, payload))
    }))
}

pub(crate) fn cached_bundle_segment<'lent, D: Driver>(
    lent: &'lent Lent<D, StoreAlloc>,
    entry: &BundleDirEntry,
) -> Result<Option<&'lent [u8]>, ProfileCliError> {
    Ok(lent.get(&page_key(entry.extent.id))?.map(|record| record.bytes))
}

/// Cache the verified raw extent under its canonical ID, independent of compression.
pub(crate) fn cache_verified_bundle_segment<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    entry: &BundleDirEntry,
    raw: &[u8],
) -> Result<(), ProfileCliError> {
    cache_payload(lent, entry.extent.id, raw)
}

fn cache_payload<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    digest: ExtentId,
    payload: &[u8],
) -> Result<(), ProfileCliError> {
    let key = page_key(digest);
    if lent.tag_of(&key)?.is_none() {
        lent.put(&key, Namespace::LOCAL, ReservedTag::Drive.tag(), payload)?;
    }
    Ok(())
}

type OwnedBytes = Vec<u8, StoreAlloc>;

// This producer stores opaque bytes. It neither emits CPU instructions nor
// applies optimizations. The definition commits to the already-produced bytes.
// Executable and auxiliary pages additionally bind the declared target layout.
fn page_context(layout: &[u8]) -> CodeRecordContext {
    CodeRecordContext {
        abi_version: 1,
        cpu_features: ContentId::of("blaze profile opaque page CPU requirements v1", &[]).0,
        layout_digest: ContentId::of("blaze profile page layout v1", layout).0,
        producer_semantics: 1,
        opt_assumptions: ContentId::of("blaze profile byte-preserving copy v1", &[]).0,
    }
}

// A serialized segment is addressed independently of the target that fetched it.
fn segment_context() -> CodeRecordContext {
    page_context(&MANIFEST_MAGIC)
}

struct InstallPage {
    bytes: GuardedVec<'static, u8>,
    def: DefHash,
    digest: ExtentId,
    executable_index: Option<u32>,
    chip: &'static str,
}

impl InstallPage {
    fn payload(payload: &[u8], executable_index: Option<u32>, alloc: StoreAlloc) -> Self {
        let chip = if executable_index.is_some() { EXECUTABLE_CHIP } else { AUXILIARY_CHIP };
        Self {
            bytes: GuardedVec::from_slice_in(payload, alloc),
            def: compute_def_hash(payload),
            digest: record_payload_digest(chip, payload),
            executable_index,
            chip,
        }
    }

    fn segment(entry: &BundleDirEntry, raw: &[u8], alloc: StoreAlloc) -> Self {
        Self {
            bytes: GuardedVec::from_slice_in(raw, alloc),
            def: DefHash(entry.extent.id.0),
            digest: entry.extent.id,
            executable_index: None,
            chip: SEGMENT_CHIP,
        }
    }
}

fn install_pages<'id, D: Driver>(
    cx: &Cx,
    home: &Dir<ReadWrite>,
    lent: &Lent<D, StoreAlloc>,
    alloc: &BrandedAlloc<'id, StoreAlloc>,
    profile: &mut ProfileStore<'id>,
    options: InstallOptions<'_>,
    mut pages: GuardedVec<'static, InstallPage>,
    stats: RangeStats,
) -> Result<InstallReport, ProfileCliError> {
    let heap = *alloc.alloc();
    pages.sort_unstable_by_key(|page| (page.executable_index.is_none(), page.executable_index, page.chip, page.def));
    let mut num_executable = 0u32;
    for page in pages.iter().take_while(|page| page.executable_index.is_some()) {
        if page.executable_index != Some(num_executable) {
            return Err(ProfileCliError::Input("BZEX01 executable page indices must be consecutive and unique"));
        }
        num_executable = num_executable.saturating_add(1);
    }
    if num_executable == 0 {
        return Err(ProfileCliError::Input("installation contains no executable pages"));
    }
    pages.dedup_by(|a, b| a.executable_index.is_none() && a.chip == b.chip && a.def == b.def);

    // Repeated executable pages are legal, and their occurrence number is stable across apps.
    let mut seen = blaze_own::BTreeMap::<DefHash, u32, StoreAlloc>::new_in(heap);
    let mut occurrences = GuardedVec::with_capacity_in(pages.len(), heap);
    for page in &pages {
        let occurrence = if page.executable_index.is_some() {
            let next = seen.entry(page.def).or_insert(0);
            let occurrence = *next;
            *next = occurrence.saturating_add(1);
            occurrence
        } else {
            0
        };
        occurrences.push(occurrence.to_le_bytes());
        if page.chip != SEGMENT_CHIP {
            cache_payload(lent, page.digest, &page.bytes)?;
        }
    }
    let mut records = GuardedVec::with_capacity_in(pages.len(), heap);
    let target = page_context(options.target.as_bytes());
    let segment = segment_context();
    for (page, occurrence) in pages.iter().zip(&occurrences) {
        let mono_args = if *occurrence == [0; 4] { &[][..] } else { &occurrence[..] };
        records.push(CodeRecordInput {
            identity: CodeRecordIdentity {
                def_hash: page.def,
                mono_args,
                target_chip: page.chip,
                context: if page.chip == SEGMENT_CHIP { segment } else { target },
            },
            expected_payload_digest: page.digest, payload: &page.bytes,
        });
    }
    promote_install(cx, home, lent, alloc, profile, options, &records, stats)
}

pub(crate) fn install_local_binary<'id, D: Driver>(
    cx: &Cx,
    home: &Dir<ReadWrite>,
    lent: &Lent<D, StoreAlloc>,
    alloc: &BrandedAlloc<'id, StoreAlloc>,
    options: InstallOptions<'_>,
    bytes: &[u8],
) -> Result<InstallReport, ProfileCliError> {
    let mut pages = GuardedVec::new_in(*alloc.alloc());
    for (index, page) in bytes.chunks(PAGE_BYTES).enumerate() {
        let index = u32::try_from(index).map_err(|_| ProfileCliError::Input("executable has too many pages"))?;
        pages.push(InstallPage::payload(page, Some(index), *alloc.alloc()));
    }
    with_profile(cx, home, alloc, |profile| install_pages(cx, home, lent, alloc, profile, options, pages, RangeStats::default()))
}

/// Executable pages use a fixed tag and a key with a zero-based, big-endian page number.
/// Other verified bundle records participate in deduplication but are not part of the image.
pub(crate) fn executable_page_index(key: ContentId, tag: Tag) -> Option<u32> {
    if tag != EXECUTABLE_PAGE_TAG || key.0[..8] != *b"BZEXE001" || key.0[8..28] != [0; 20] {
        return None;
    }
    Some(u32::from_be_bytes(key.0[28..].try_into().ok()?))
}

fn exact_range(
    fetch: &mut impl FnMut(Range<u64>) -> Result<OwnedBytes, ProfileCliError>,
    start: u64,
    end: u64,
) -> Result<OwnedBytes, ProfileCliError> {
    let bytes = fetch(start..end)?;
    if u64::try_from(bytes.len()).ok() != end.checked_sub(start) {
        return Err(ProfileCliError::Input("BZEX01 Range response length disagrees with the request"));
    }
    Ok(bytes)
}

pub(crate) fn fetch_bundle_prefix(
    fetch: &mut impl FnMut(Range<u64>) -> Result<OwnedBytes, ProfileCliError>,
    alloc: StoreAlloc,
) -> Result<BundlePrefix<StoreAlloc>, ProfileCliError> {
    let header_end = u64::try_from(BUNDLE_HEADER_LEN).unwrap_or(u64::MAX);
    let mut probe = exact_range(fetch, 0, header_end)?;
    let header = inspect_store_bundle(&probe)?;
    validate_bundle_header(&header, None, StoreBundleLimits::DEFAULT)?;
    let end = bundle_prefix_len(&header)?;
    if end > header_end {
        probe.extend_from_slice(&exact_range(fetch, header_end, end)?);
    }
    Ok(parse_bundle_prefix_checked(&probe, None, StoreBundleLimits::DEFAULT, alloc)?)
}

pub(crate) fn profile_segment<'s>(profile: &'s ProfileStore<'_>, entry: &BundleDirEntry) -> Option<&'s [u8]> {
    let hash = compute_code_record_hash(CodeRecordIdentity {
        def_hash: DefHash(entry.extent.id.0),
        mono_args: &[],
        target_chip: SEGMENT_CHIP,
        context: segment_context(),
    });
    let slot = profile.registry().lookup_page(&hash)?;
    Some(profile.registry().read_verified_page(slot)?.bytes())
}

pub(crate) fn install_bzex01_via_range_transport<'id, D: Driver>(
    cx: &Cx,
    home: &Dir<ReadWrite>,
    lent: &Lent<D, StoreAlloc>,
    alloc: &BrandedAlloc<'id, StoreAlloc>,
    options: InstallOptions<'_>,
    mut fetch: impl FnMut(Range<u64>) -> Result<OwnedBytes, ProfileCliError>,
) -> Result<InstallReport, ProfileCliError> {
    let heap = *alloc.alloc();
    let prefix = fetch_bundle_prefix(&mut fetch, heap)?;
    if prefix.header.target.as_str() != options.target {
        return Err(ProfileCliError::Input("BZEX01 bundle target does not match the requested install target"));
    }
    let mut pages = GuardedVec::new_in(heap);
    let mut executable_len = 0u64;
    let mut collect = |entry: BundleDirEntry, raw: &[u8]| -> Result<(), ProfileCliError> {
        for row in bundle_records(entry, raw)? {
            let (key, tag, payload) = row?;
            let executable_index = executable_page_index(key, tag);
            if tag == EXECUTABLE_PAGE_TAG {
                if executable_index.is_none() || payload.is_empty() {
                    return Err(ProfileCliError::Input("invalid BZEX01 executable page"));
                }
                executable_len = executable_len.checked_add(bstd::int::Cast::<usize, u64>::widen(payload.len()))
                    .ok_or_else(|| ProfileCliError::Input("BZEX01 executable length overflow"))?;
            }
            pages.push(InstallPage::payload(payload, executable_index, heap));
        }
        cache_verified_bundle_segment(lent, &entry, raw)?;
        if raw.len() <= MAX_CODE_RECORD_BYTES {
            pages.push(InstallPage::segment(&entry, raw, heap));
        }
        Ok(())
    };
    // Materialize verified hits once. Release the profile lock before any
    // transport read, then commit against the latest generation.
    let mut digests = GuardedVec::new_in(heap);
    with_profile(cx, home, alloc, |profile| {
        for entry in &prefix.entries {
            let cached = cached_bundle_segment(lent, entry)?;
            if let Some(raw) = cached.or_else(|| profile_segment(profile, entry)) {
                entry.verify_raw(raw)?;
                collect(*entry, raw)?;
                digests.push(entry.extent.id);
            }
        }
        Ok(())
    })?;
    digests.sort_unstable();
    let plan = plan_missing_segment_ranges(
        &prefix.entries, |entry| digests.binary_search(&entry.extent.id).is_ok(), 0, heap,
    )?;
    for range in &plan.ranges {
        let bytes = exact_range(&mut fetch, range.start_offset, range.end_offset)?;
        for segment in range.split_response(prefix.entries.as_slice(), bytes.as_slice())? {
            let (_, entry, wire) = segment?;
            let raw = entry.decode_raw(wire, heap)?;
            collect(entry, raw.as_slice())?;
        }
    }
    if executable_len != prefix.header.executable_len {
        return Err(ProfileCliError::Input("BZEX01 executable length disagrees with manifest"));
    }
    let stats = RangeStats {
        bytes_fetched_shared: plan.range_fetch_bytes.saturating_sub(plan.missing_wire_bytes),
        fast_path_hits: plan.cached_segments,
        bytes_saved_via_range: plan.bytes_saved_via_range,
    };
    with_profile(cx, home, alloc, |profile| {
        install_pages(cx, home, lent, alloc, profile, options, pages, stats)
    })
}

fn ensure_dir(cx: &Cx, home: &Dir<ReadWrite>, path: &str) -> Result<(), ProfileCliError> {
    let path = Path::new(path)?;
    match home.make_dir(cx, &path, Durable::Yes) {
        Ok(_) => Ok(()),
        Err(error) if error.kind == FsKind::Exists && home.stat(cx, &path)?.map_or(false, |meta| meta.dir) => Ok(()),
        Err(error) => Err(error.into()),
    }
}

pub(crate) fn open_profile_dir(cx: &Cx, home: &Home) -> Result<Dir<ReadWrite>, ProfileCliError> {
    ensure_dir(cx, home.dir(), "profile")?;
    Ok(home.dir().subdir(&Path::new("profile")?))
}

pub(crate) enum ProfileAction<'a> {
    List,
    Switch(GenerationId),
    Rollback,
    Pin { target: &'a str, dir: Option<&'a str>, command: Option<&'a str>, unpin: bool },
    Resolve { command: &'a str, dir: Option<&'a str> },
    Gc { keep_ancestors: u32, dry_run: bool },
}

pub(crate) struct GenerationEntry {
    pub id: GenerationId,
    pub parent: Option<GenerationId>,
    pub pinned: bool,
    pub active: bool,
}

pub(crate) enum ProfileOutput {
    Generations(GuardedVec<'static, GenerationEntry>),
    Generation(GenerationId),
    Pin,
    Resolved(Option<ResolvedCommand>),
    Gc(ReclaimReport),
}

fn parse_generation_id(raw: &str) -> Option<GenerationId> {
    raw.parse::<u64>().ok().and_then(GenerationId::new)
}

fn generation_id(raw: &str) -> Result<GenerationId, ProfileCliError> {
    parse_generation_id(raw)
        .ok_or_else(|| ProfileCliError::Input("expected a positive generation ID"))
}

fn app_hash(raw: &str) -> Result<AppHash, ProfileCliError> {
    blaze_hex::decode_array::<32>(raw.as_bytes()).map(AppHash)
        .map_err(|_| ProfileCliError::Input("expected a 64-digit app hash"))
}

fn absolute_dir<'f>(cx: &'f Cx, cwd: &str, path: &str) -> blaze_own::String<&'f bstd::mem::Frame> {
    if path == "." {
        return blaze_own::String::from_str_in(cwd, cx.frame());
    }
    let path = path.strip_prefix("./").unwrap_or(path);
    if blaze_paths::strip_absolute_prefix(path).is_some() {
        blaze_own::String::from_str_in(path, cx.frame())
    } else {
        blaze_own::text::format(cx.frame(), core::format_args!("{}/{}", cwd.trim_end_matches('/'), path))
    }
}

pub(crate) fn execute_profile_command<'id>(
    cx: &Cx,
    home: &Dir<ReadWrite>,
    alloc: &BrandedAlloc<'id, StoreAlloc>,
    cwd: &str,
    action: ProfileAction<'_>,
) -> Result<ProfileOutput, ProfileCliError> {
    with_profile(cx, home, alloc, |profile| {
        let output = match action {
            ProfileAction::List => {
                let active = profile.generations().active_generation_id();
                let mut entries = GuardedVec::new_in(*alloc.alloc());
                entries.extend_from_iter(profile.generations().generations().map(|g| GenerationEntry {
                    id: g.id, parent: g.parent, pinned: g.pinned, active: active == Some(g.id),
                }));
                return Ok(ProfileOutput::Generations(entries));
            }
            ProfileAction::Switch(id) => {
                profile.switch_generation(id)?;
                ProfileOutput::Generation(id)
            }
            ProfileAction::Rollback => ProfileOutput::Generation(profile.rollback()?),
            ProfileAction::Pin { target, dir, command, unpin } => {
                match (dir, command) {
                    (Some(dir), Some(command)) => {
                        let dir = absolute_dir(cx, cwd, dir);
                        if unpin {
                            profile.unpin_directory(alloc, dir.as_str(), command)?;
                        } else {
                            let hash = if let Some(id) = parse_generation_id(target) {
                                profile.generations().get_generation(id).and_then(|g| g.lookup(command))
                                    .ok_or_else(|| ProfileCliError::Input("generation does not bind the requested command"))?
                            } else {
                                app_hash(target)?
                            };
                            profile.pin_directory(alloc, dir.as_str(), command, hash)?;
                        }
                    }
                    (None, None) => {
                        let id = generation_id(target)?;
                        if unpin { profile.unpin_generation(id)?; } else { profile.pin_generation(id)?; }
                    }
                    (None, Some(_)) | (Some(_), None) => {
                        return Err(ProfileCliError::Input("directory pins require both --dir and --command"));
                    }
                }
                ProfileOutput::Pin
            }
            ProfileAction::Resolve { command, dir } => {
                let dir = absolute_dir(cx, cwd, dir.unwrap_or("."));
                return Ok(ProfileOutput::Resolved(profile.resolve_command(alloc, dir.as_str(), command)?));
            }
            ProfileAction::Gc { keep_ancestors, dry_run } => {
                let plan = LinearGuard::new(
                    profile.plan_gc(alloc, GcPolicy { keep_recent_ancestors: keep_ancestors })?,
                    |plan| plan.free(alloc),
                );
                if dry_run {
                    return Ok(ProfileOutput::Gc(ReclaimReport {
                        reclaimed_generations: u64::try_from(plan.dead_generations.len()).unwrap_or(u64::MAX),
                        reclaimed_apps: u64::try_from(plan.dead_apps.len()).unwrap_or(u64::MAX),
                        reclaimed_records: u64::try_from(plan.dead_records.len()).unwrap_or(u64::MAX),
                        reclaimed_bytes: plan.reclaimable_bytes,
                    }));
                }
                let report = profile.apply_gc(alloc, &plan)?;
                publish_profile(cx, home, alloc, profile)?;
                for &id in plan.dead_generations.as_slice() {
                    let path = generation_path(cx, id)?;
                    if home.stat(cx, &path)?.is_some() {
                        home.remove_synced(cx, &path)?;
                    }
                }
                return Ok(ProfileOutput::Gc(report));
            }
        };
        publish_profile(cx, home, alloc, profile)?;
        Ok(output)
    })
}

pub(crate) fn profile_cwd<'f>(
    cx: &'f Cx,
    env: Option<&Env>,
) -> Result<blaze_own::String<&'f bstd::mem::Frame>, CliError> {
    if let Some(pwd) = crate::env_var(env, "PWD")?.filter(|pwd| blaze_paths::strip_absolute_prefix(pwd).is_some()) {
        return Ok(blaze_own::String::from_str_in(pwd, cx.frame()));
    }
    if cx.is_simulated() {
        return Ok(blaze_own::String::from_str_in("/", cx.frame()));
    }
    let cwd = std::env::current_dir().map_err(|_| CliError::Usage("cannot read the current directory"))?;
    let cwd = cwd.to_str().ok_or_else(|| CliError::Usage("current directory is not UTF-8"))?;
    Ok(blaze_own::String::from_str_in(cwd, cx.frame()))
}

fn local_file(cx: &Cx, fs: &Fs, raw: &str) -> Result<(Dir<ReadWrite>, Path), ProfileCliError> {
    if blaze_paths::strip_absolute_prefix(raw).is_some() {
        let (parent, leaf) = blaze_paths::split_parent(raw)
            .ok_or_else(|| ProfileCliError::Input("file path has no parent directory"))?;
        let (grandparent, folder) = HomeRoot::BlazeHome(parent).split_for_fs()
            .map_err(ProfileCliError::Home)?;
        let dir = fs.home(cx, grandparent, &Path::new(folder)?)
            .map_err(ProfileCliError::Home)?;
        return Ok((dir, Path::new(leaf)?));
    }
    Ok((fs.root(), Path::new(raw.strip_prefix("./").unwrap_or(raw))?))
}

pub(crate) fn read_local_range(
    cx: &Cx, fs: &Fs, _cwd: &str, path: &str, range: Range<u64>, heap: StoreAlloc,
) -> Result<OwnedBytes, ProfileCliError> {
    let (dir, path) = local_file(cx, fs, path)?;
    let len = range.end.checked_sub(range.start).and_then(|len| usize::try_from(len).ok())
        .ok_or_else(|| ProfileCliError::Input("invalid local file byte range"))?;
    let mut bytes = Bytes::new_in(cx.frame(), "profile bundle range");
    dir.read_range_confined(cx, &path, range.start, len, &mut bytes)?;
    Ok(Vec::from_slice_in(bytes.as_slice(), heap))
}

pub(crate) fn read_http_range(
    transport: &mut HttpStreamTransport<'_>, url: &str, range: Range<u64>, heap: StoreAlloc,
) -> Result<OwnedBytes, ProfileCliError> {
    let len = range.end.checked_sub(range.start).filter(|len| *len != 0)
        .ok_or_else(|| ProfileCliError::Input("invalid HTTP byte range"))?;
    let mut bytes = with alloc = heap { crate::guarded::Scratch::new() };
    transport.fetch_chunk_timed(
        ChunkSource::OriginCdn, url, ByteRange { offset: range.start, len }, &[0; 32], &mut bytes, heap,
    ).map_err(ProfileCliError::Transport)?;
    Ok(Vec::from_slice_in(bytes.as_slice(), heap))
}

pub(crate) fn try_resolve_installed_command(
    cx: &Cx, fs: &Fs, env: Option<&Env>, cwd: &str, command: &str, heap: &'static Heap,
) -> Result<Option<OwnedBytes>, CliError> {
    let Some(root) = HomeRoot::from_env(env)? else { return Ok(None) };
    let home = Home::of(cx, fs, Some(root))?;
    let rel = Path::new("profile")?;
    if home.dir().stat(cx, &rel)?.is_none() {
        return Ok(None);
    }
    let profile_dir = home.dir().subdir(&rel);
    BrandedAlloc::scope(heap.alloc(), |alloc| {
        with_profile(cx, &profile_dir, alloc, |profile| {
            let Some(found) = profile.resolve_command(alloc, cwd, command)? else { return Ok(None) };
            let app = profile.registry().resolve_app(&found.app_hash)
                .ok_or_else(|| ProfileCliError::Input("resolved profile app is missing"))?;
            if app.target_triple != crate::prebuilt_run::host_target_triple() {
                return Err(ProfileCliError::Input("installed app targets a different platform"));
            }
            let mut image = Vec::new_in(heap.alloc());
            for record in app.code_records {
                let page = profile.registry().read_verified_page_by_hash(&record.record_hash)
                    .ok_or_else(|| ProfileCliError::Input("installed app CodeRecord is missing"))?;
                if page.identity().target_chip == EXECUTABLE_CHIP {
                    image.extend_from_slice(page.bytes());
                }
            }
            if image.is_empty() {
                return Err(ProfileCliError::Input("installed app has no native executable image"));
            }
            Ok(Some(image))
        })
    }).map_err(|error| cli_error(error, heap))
}

fn with_cli_args<'args>(
    cx: &Cx,
    args: &'args Args,
    out: &Out,
    run: impl for<'alloc> FnOnce(Matches<'args, blaze_own::Alloc<'alloc>>) -> Result<Status, CliError>,
) -> Result<Status, CliError> {
    let frame = cx.frame();
    let erased = blaze_own::Erased::new(frame);
    let mut argv = GuardedVec::with_capacity_in(args.len(), erased.handle());
    argv.extend_from_iter(args.each().skip(1));
    match parse_in(&blaze_cli_spec::blaze_app::BLAZE_APP, argv.as_slice(), erased.handle())
        .map_err(crate::parse_error_to_cli)?
    {
        ParseOutcome::Matched(matches) => run(matches),
        ParseOutcome::Help { command, path } => {
            let mut text = blaze_own::String::new_in(frame);
            format_help_with_path_into(command, path.as_slice(), out.is_terminal(), &mut text)
                .map_err(|_| CliError::Text { what: "cannot render profile help" })?;
            out.write_all(cx, text.as_bytes())?;
            Ok(Status::OK)
        }
        ParseOutcome::Version { name, version } => {
            out.line(cx, format_args!("{name} {version}"))?;
            Ok(Status::OK)
        }
    }
}

fn print_profile(cx: &Cx, out: &Out, result: ProfileOutput, json: bool) -> Result<Status, CliError> {
    match result {
        ProfileOutput::Generations(generations) => {
            if json { out.write_all(cx, b"[")?; }
            for (index, entry) in generations.iter().enumerate() {
                let id = entry.id.raw();
                let parent = entry.parent.map(GenerationId::raw);
                if json {
                    if index != 0 { out.write_all(cx, b",")?; }
                    let mut parent_json = blaze_own::text::format(cx.frame(), core::format_args!("null"));
                    if let Some(parent) = parent {
                        parent_json = blaze_own::text::format(cx.frame(), core::format_args!("{parent}"));
                    }
                    out.line(cx, format_args!(
                        "{{\"generation\":{id},\"parent\":{parent_json},\"active\":{},\"pinned\":{}}}",
                        entry.active, entry.pinned
                    ))?;
                } else {
                    let active = if entry.active { " active" } else { "" };
                    let pinned = if entry.pinned { " pinned" } else { "" };
                    out.line(cx, format_args!("generation {id}{active}{pinned}"))?;
                }
            }
            if json { out.line(cx, format_args!("]"))?; }
        }
        ProfileOutput::Generation(id) if json => out.line(cx, format_args!("{{\"generation\":{}}}", id.raw()))?,
        ProfileOutput::Generation(id) => out.line(cx, format_args!("generation {}", id.raw()))?,
        ProfileOutput::Pin if json => out.line(cx, format_args!("{{\"updated\":true}}"))?,
        ProfileOutput::Pin => out.line(cx, format_args!("profile pin updated"))?,
        ProfileOutput::Resolved(None) if json => out.line(cx, format_args!("null"))?,
        ProfileOutput::Resolved(None) => return Ok(Status::FAILED),
        ProfileOutput::Resolved(Some(resolved)) => {
            let hash = blaze_hex::Hex(&resolved.app_hash.0);
            match (resolved.source, json) {
                (ResolutionSource::DirectoryPin { ancestor_depth }, true) => out.line(cx, format_args!(
                    "{{\"app_hash\":\"{hash}\",\"source\":\"directory_pin\",\"ancestor_depth\":{ancestor_depth}}}"
                ))?,
                (ResolutionSource::ActiveGeneration(id), true) => out.line(cx, format_args!(
                    "{{\"app_hash\":\"{hash}\",\"source\":\"active_generation\",\"generation\":{}}}", id.raw()
                ))?,
                (_, false) => out.line(cx, format_args!("{hash}"))?,
            }
        }
        ProfileOutput::Gc(report) if json => out.line(cx, format_args!(
            "{{\"reclaimed_generations\":{},\"reclaimed_apps\":{},\"reclaimed_records\":{},\"reclaimed_bytes\":{}}}",
            report.reclaimed_generations, report.reclaimed_apps, report.reclaimed_records, report.reclaimed_bytes
        ))?,
        ProfileOutput::Gc(report) => out.line(cx, format_args!(
            "{} generations, {} apps, {} records, {} bytes",
            report.reclaimed_generations, report.reclaimed_apps, report.reclaimed_records, report.reclaimed_bytes
        ))?,
    }
    Ok(Status::OK)
}

pub(crate) fn run_profile(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&Env>,
    out: &Out,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    with_cli_args(cx, args, out, |matches| {
        let target = || matches.positional(0).ok_or_else(|| CliError::Usage("profile operation needs an operand"));
        let action = match matches.command_path().last().copied() {
            Some("list") => ProfileAction::List,
            Some("switch") => ProfileAction::Switch(generation_id(target()?).map_err(|error| cli_error(error, heap))?),
            Some("rollback") => ProfileAction::Rollback,
            Some("pin") => ProfileAction::Pin {
                target: target()?, dir: matches.opt("dir"), command: matches.opt("command"),
                unpin: matches.flag("unpin"),
            },
            Some("resolve") => ProfileAction::Resolve { command: target()?, dir: matches.opt("dir") },
            Some("gc") => ProfileAction::Gc {
                keep_ancestors: matches.opt("keep-ancestors").unwrap_or("0").parse()
                    .map_err(|_| CliError::Usage("--keep-ancestors expects an unsigned integer"))?,
                dry_run: matches.flag("dry-run"),
            },
            Some(_) | None => return Err(CliError::Usage("blaze profile expects list, switch, rollback, pin, gc, or resolve")),
        };
        let cwd = profile_cwd(cx, env)?;
        let home = Home::of_env(cx, fs, env)?;
        let profile_dir = open_profile_dir(cx, &home).map_err(|error| cli_error(error, heap))?;
        let output = BrandedAlloc::scope(heap.alloc(), |alloc| {
            execute_profile_command(cx, &profile_dir, alloc, cwd.as_str(), action)
        }).map_err(|error| cli_error(error, heap))?;
        print_profile(cx, out, output, matches.flag("json"))
    })
}

pub(crate) fn run_install(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&Env>,
    host: &bstd::host::Host,
    clock: &Clock,
    rng: &mut bstd::rng::Rng,
    out: &Out,
    err: &Out,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    with_cli_args(cx, args, out, |matches| {
        let target = matches.positional(0).ok_or_else(|| CliError::Usage("blaze install expects a target"))?;
        let file = matches.opt("file");
        let url = matches.opt("url");
        if file.is_some() && url.is_some() {
            return Err(CliError::Usage("choose either --file or --url"));
        }
        let source = url.or(file).unwrap_or(target);
        let remote = file.is_none() && (url.is_some() || source.starts_with("https://") || source.starts_with("http://"));
        if remote && matches.flag("offline") {
            return Err(CliError::Usage("--offline needs a local binary or BZEX01 file"));
        }
        let source_path = source.split(['?', '#']).next().unwrap_or(source);
        let inferred = source_path.rsplit(['/', '\\']).next().unwrap_or(source_path);
        let inferred = inferred.strip_suffix(".bzex01").or_else(|| inferred.strip_suffix(".exe")).unwrap_or(inferred);
        let command = matches.opt("name").or_else(|| matches.opt("bin")).or_else(|| matches.opt("package")).unwrap_or(inferred);
        let target = TargetTriple::resolve(matches.opt("target"))?;
        let cwd = profile_cwd(cx, env)?;
        let directory = matches.opt("dir").map(|dir| absolute_dir(cx, cwd.as_str(), dir));
        let options = InstallOptions {
            command, target: target.as_str(), pin_generation: matches.flag("pin"),
            directory: directory.as_ref().map(|dir| dir.as_str()),
        };
        let home = Home::of_env(cx, fs, env)?;
        let profile_dir = open_profile_dir(cx, &home).map_err(|error| cli_error(error, heap))?;
        let boot = crate::store::boot_or_said(cx, host, err)?;
        let nonce = crate::store::nonce(rng);
        let lent = home.open_store(&blaze_cas::plain::Settings::default(), crate::store::Facts { boot, nonce }, heap.alloc())?;
        let result = BrandedAlloc::scope(heap.alloc(), |alloc| {
            if remote {
                let mut transport = HttpStreamTransport::new(clock, heap);
                return install_bzex01_via_range_transport(cx, &profile_dir, &lent, alloc, options, |range| {
                    read_http_range(&mut transport, source, range, heap.alloc())
                });
            }
            let (dir, path) = local_file(cx, fs, source)?;
            let mut magic = Bytes::new_in(cx.frame(), "profile input magic");
            dir.read_range_confined(cx, &path, 0, MANIFEST_MAGIC.len(), &mut magic)?;
            // The prefix parser checks InlineStream and StoreBundle before issuing payload reads.
            if magic.as_slice() == MANIFEST_MAGIC {
                return install_bzex01_via_range_transport(cx, &profile_dir, &lent, alloc, options, |range| {
                    let len = usize::try_from(range.end - range.start)
                        .map_err(|_| ProfileCliError::Input("local bundle range is too large"))?;
                    let mut bytes = Bytes::new_in(cx.frame(), "profile bundle range");
                    dir.read_range_confined(cx, &path, range.start, len, &mut bytes)?;
                    Ok(Vec::from_slice_in(bytes.as_slice(), heap.alloc()))
                });
            }
            let mut bytes = Bytes::new_in(cx.frame(), "profile binary");
            dir.read_all_confined(cx, &path, &mut bytes)?;
            install_local_binary(cx, &profile_dir, &lent, alloc, options, bytes.as_slice())
        }).map_err(|error| cli_error(error, heap));
        let cleanup = crate::store::after_answer_printed(cx, lent, &home, false, clock, err);
        let report = match result {
            Ok(report) => { cleanup?; report }
            Err(error) => {
                if let Err(cleanup_error) = cleanup {
                    let told = err.line(cx, format_args!("install store cleanup failed: {cleanup_error}"));
                    bstd::error::ignored(cleanup_error, Ignore::CleanupAfterFailure);
                    if let Err(write_err) = told {
                        bstd::error::ignored(write_err, Ignore::DiagnosticWriteAfterFailure);
                    }
                }
                return Err(error);
            }
        };
        if matches.flag("json") {
            let generation = report.generation.raw();
            let hash = blaze_hex::Hex(&report.app_hash.0);
            out.line(cx, format_args!(
                "{{\"generation\":{generation},\"app_hash\":\"{hash}\",\"bytes_fetched_shared\":{},\"fast_path_hits\":{},\"bytes_saved_via_range\":{}}}",
                report.bytes_fetched_shared, report.fast_path_hits, report.bytes_saved_via_range
            ))?;
        } else if !matches.flag("quiet") {
            out.line(cx, format_args!("installed {command} in generation {}", report.generation.raw()))?;
        }
        Ok(Status::OK)
    })
}

#[cfg(test)]
mod tests;

#[cfg(all(test, feature = "fetch"))]
mod range_tests;
