//! CLI error conversion, BZEX01 store integration and verified executable launch.

use blaze_cas::plain::Lent;
pub(crate) use blaze_cli_prebuilt::{
    BLAZE_IX_REGISTRY_URL_VAR, BLAZE_PEERS_VAR, BLAZE_PREBUILT_ORIGIN_VAR, HttpStreamTransport,
    LivePrebuiltDecision, LocalCasChunkStore, StreamDriverError, StreamTransport,
    collect_configured_peers, host_target_triple,
};
use blaze_cli_prebuilt::{
    ConfiguredSwarmPeer, EmittedStreamBundle, PrebuiltRunError, PrebuiltStreamMode,
    StreamedPrebuiltReport, VerifiedStreamPlan, ct_eq_32, prebuilt_error_text,
    stream_and_verify_prebuilt_payload, stream_error_text,
};
#[cfg(feature = "fetch")]
use blaze_cli_prebuilt::range_race;
#[cfg(all(test, feature = "fetch"))]
use blaze_cli_prebuilt::{StreamExecDriver, run_bzst01_streaming_package};
use blaze_core::Driver;
use blaze_fetch::attested::{PrebuiltPolicy, VerifiedPrebuiltArtifact};
#[cfg(all(test, feature = "fetch"))]
use blaze_fetch::p2p_swarm::PeerStats;
#[cfg(feature = "fetch")]
use blaze_fetch::p2p_swarm::RaceStats;
use blaze_fetch::stream_exec::{LaunchMode, PgoSlotWeight};
#[cfg(all(test, feature = "fetch"))]
use blaze_fetch::stream_exec::{PgoSpinePackSpec, PgoSpinePlanner, PgoStartupProfile, SlotPayload};
use blaze_own::BrandedAlloc;
#[cfg(all(test, feature = "fetch"))]
use blaze_own::LinearGuard;
use blaze_own::fixed::FixedString;
use blaze_remote::store_bundle::{
    BundleDirEntry, BundlePrefix, CoalescedSegmentRange, StoreBundleLimits, parse_bundle_prefix_checked,
    plan_missing_segment_ranges,
};
use blaze_run::guarded::GuardedVec;
use blaze_text::Writes;
use bstd::Cx;
use bstd::entry::Status;
use bstd::env::Env;
use bstd::fs::{Content, Dir, Fs, HomeError, ReadWrite};
use bstd::host::Host;
use bstd::mem::Frame;
use bstd::net::Net;
use bstd::out::Out;
use bstd::path::Path;

use crate::CliError;
use crate::guarded::Scratch;
use crate::home::HomeRoot;
use crate::profile_cmd::{self, ProfileCliError};
use crate::store::plain_place::StoreAlloc;

#[cfg(all(test, feature = "fetch"))]
#[path = "prebuilt_run/streaming_tests.rs"]
mod streaming_tests;

/// Directory beneath `<home>/.blaze/` holding verified materialized prebuilt executables.
const PREBUILT_BINS_DIR: &str = ".blaze/prebuilt-bins";

/// Directory beneath `<home>/.blaze/` holding materialized `.blzcap` capability manifests for
/// prebuilt runs.
const PREBUILT_CAPS_DIR: &str = ".blaze/prebuilt-caps";

#[expect(clippy::too_many_arguments, reason = "explicit capabilities and CLI inputs at command edge (rule 75)")]
pub(crate) fn resolve_for_run<D: Driver>(
    cx: &Cx,
    fetching: &dyn Fn(),
    dir_arg: Option<&str>,
    resolved_commit_sha: Option<&str>,
    package_override: Option<&str>,
    bin_override: Option<&str>,
    policy: PrebuiltPolicy,
    offline: bool,
    refresh: bool,
    net: Option<&Net>,
    origin_override: Option<&str>,
    ix_registry_override: Option<&str>,
    transport: &mut HttpStreamTransport<'_>,
    chunk_store: Option<&mut LocalCasChunkStore<'_, D>>,
    frame: &Frame,
) -> Result<LivePrebuiltDecision, CliError> {
    blaze_cli_prebuilt::resolve_for_run(
        cx, fetching, dir_arg, resolved_commit_sha, package_override, bin_override, policy,
        offline, refresh, net, origin_override, ix_registry_override, transport, chunk_store, frame,
    ).map_err(|why| match why {
        PrebuiltRunError::Store(why) => CliError::Store(
            crate::store::StoreFailure::Place(crate::store::PlaceError::Lent(why)),
        ),
        why => CliError::Prebuilt(prebuilt_error_text(&why)),
    })
}

pub(crate) fn stream_error_to_cli(err: &StreamDriverError) -> CliError {
    CliError::Prebuilt(stream_error_text(err))
}

#[cfg(feature = "fetch")]
impl From<StreamDriverError> for CliError {
    fn from(err: StreamDriverError) -> Self {
        stream_error_to_cli(&err)
    }
}

#[expect(clippy::too_many_arguments, reason = "explicit capabilities and build metadata at command edge (rule 75)")]
pub(crate) fn emit_stream_bundle_to_dir(
    cx: &Cx,
    fs: &Fs,
    bundle_dir: &str,
    package: &str,
    bin: &str,
    target: &str,
    artifact_bytes: &[u8],
    pgo_weights_hint: &[PgoSlotWeight],
    frame: &Frame,
) -> Result<EmittedStreamBundle, CliError> {
    blaze_cli_prebuilt::emit_stream_bundle_to_dir(
        cx, fs, bundle_dir, package, bin, target, artifact_bytes, pgo_weights_hint, frame,
    ).map_err(|err| stream_error_to_cli(&err))
}

#[derive(Clone, Copy)]
enum Ignore {
    #[cfg(target_os = "macos")]
    UnlinkFailureWins,
    ChildStatusWins,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            #[cfg(target_os = "macos")]
            Ignore::UnlinkFailureWins => "unlink-failure-wins: report the executable left on disk even when launch also failed",
            Ignore::ChildStatusWins => "child-status-wins: a prefetch or diagnostic failure cannot replace the launched program's exit status",
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Bzex01StreamingReport {
    #[cfg(all(test, feature = "fetch"))]
    cold_bytes_fetched_at_launch: u64,
    pub(crate) cold_bytes_fetched: u64,
    pub(crate) fast_path_hits: u32,
    #[cfg(all(test, feature = "fetch"))]
    bytes_fetched_shared: u64,
    pub(crate) bytes_saved_via_range: u64,
    pub(crate) segments_completed: u32,
    #[cfg(all(test, feature = "fetch"))]
    segment_count: u32,
    #[cfg(feature = "fetch")]
    pub(crate) race_stats: RaceStats,
    bytes_downloaded: u64,
}

fn invalid_store_bundle() -> CliError {
    stream_error_to_cli(&StreamDriverError::InvalidStoreBundle)
}

#[cfg(feature = "fetch")]
fn record_race_stats(total: &mut RaceStats, sample: RaceStats) {
    total.races_started = total.races_started.saturating_add(sample.races_started);
    total.lan_wins = total.lan_wins.saturating_add(sample.lan_wins);
    total.r2_wins = total.r2_wins.saturating_add(sample.r2_wins);
    total.cancels_emitted = total.cancels_emitted.saturating_add(sample.cancels_emitted);
    total.verified_bytes_committed = total.verified_bytes_committed.saturating_add(sample.verified_bytes_committed);
    total.verified_bytes_wasted_after_win = total.verified_bytes_wasted_after_win.saturating_add(sample.verified_bytes_wasted_after_win);
    total.unverified_bytes_rejected = total.unverified_bytes_rejected.saturating_add(sample.unverified_bytes_rejected);
    total.sources_banned = total.sources_banned.saturating_add(sample.sources_banned);
}

type StartupRange = CoalescedSegmentRange<StoreAlloc>;

struct StoreBundleSource<'a, 'c> {
    cx: &'a Cx,
    fs: &'a Fs,
    cwd: &'a str,
    name: &'a str,
    transport: &'a mut HttpStreamTransport<'c>,
    profile_dir: &'a Dir<ReadWrite>,
}

impl StoreBundleSource<'_, '_> {
    fn is_http(&self) -> bool {
        self.name.starts_with("https://") || self.name.starts_with("http://")
    }

    fn read(
        &mut self,
        range: core::ops::Range<u64>,
        alloc: StoreAlloc,
    ) -> Result<blaze_own::Vec<u8, StoreAlloc>, ProfileCliError> {
        if self.is_http() {
            profile_cmd::read_http_range(self.transport, self.name, range, alloc)
        } else {
            profile_cmd::read_local_range(self.cx, self.fs, self.cwd, self.name, range, alloc)
        }
    }

    fn read_startup_ranges(
        &mut self,
        ranges: &[StartupRange],
        heap: StoreAlloc,
        mut receive: impl FnMut(&StartupRange, &[u8]) -> Result<(), CliError>,
    ) -> Result<(), CliError> {
        #[cfg(feature = "fetch")]
        if self.is_http() && !ranges.is_empty() {
            return self.transport.fetch_startup_ranges(self.name, ranges, receive);
        }
        for span in ranges {
            let wire = self.read(span.start_offset..span.end_offset, heap)
                .map_err(|error| error.into_cli(heap))?;
            receive(span, wire.as_slice())?;
        }
        Ok(())
    }
}

pub(crate) struct Bzex01StreamingSession<'a, 'c, D: Driver> {
    source: StoreBundleSource<'a, 'c>,
    lent: &'a Lent<D, StoreAlloc>,
    prefix: BundlePrefix<StoreAlloc>,
    complete: GuardedVec<'static, bool>,
    // Sorted by bundle index. Some(empty) also caches an entirely negative lookup.
    cold_profile: Option<BundlePages>,
    report: Bzex01StreamingReport,
    alloc: StoreAlloc,
    startup: usize,
    next_cold: usize,
}

impl<D: Driver> Bzex01StreamingSession<'_, '_, D> {
    fn report(&self) -> Bzex01StreamingReport {
        self.report
    }

    fn complete(&mut self, index: usize, downloaded: u64) -> Result<(), CliError> {
        let done = self.complete.get_mut(index).ok_or_else(invalid_store_bundle)?;
        self.report.segments_completed = self.report.segments_completed.checked_add(1).ok_or_else(invalid_store_bundle)?;
        *done = true;
        self.report.bytes_downloaded = self.report.bytes_downloaded.saturating_add(downloaded);
        if index >= self.startup {
            self.report.cold_bytes_fetched = self.report.cold_bytes_fetched.saturating_add(downloaded);
        }
        Ok(())
    }

    /// Fetches, verifies, and commits the exact segment required by a cold fault.
    fn fault_fill_cold_segment(&mut self, index: u32) -> Result<bool, CliError> {
        let index = usize::try_from(index).map_err(|_| invalid_store_bundle())?;
        if index < self.startup {
            return Err(invalid_store_bundle());
        }
        let &entry = self.prefix.entries.get(index).ok_or_else(invalid_store_bundle)?;
        if *self.complete.get(index).ok_or_else(invalid_store_bundle)? {
            return Ok(false);
        }
        let heap = self.alloc;
        let cached = profile_cmd::cached_bundle_segment(self.lent, &entry)
            .map_err(|error| error.into_cli(heap))?;
        // Keep the all-CAS path free of profile I/O. On the first cold miss,
        // own the remaining matching bytes so the lock and decoded registry
        // are released before any transport request or segment decode.
        if cached.is_none() && self.cold_profile.is_none() {
            let hits = BrandedAlloc::scope(heap, |alloc| {
                profile_cmd::with_profile(self.source.cx, self.source.profile_dir, alloc, |profile| {
                    let mut hits = BundlePages::new_in(heap);
                    for (candidate, &done) in self.prefix.entries.iter().zip(self.complete.iter()).skip(self.startup) {
                        if done {
                            continue;
                        }
                        if let Some(raw) = profile_cmd::profile_segment(profile, candidate) {
                            let mut bytes = with alloc = heap { Scratch::with_capacity(raw.len()) };
                            with alloc = heap { bytes.extend_from_slice(raw); }
                            hits.push((candidate.index, bytes));
                        }
                    }
                    Ok(hits)
                })
            }).map_err(|error| error.into_cli(heap))?;
            self.cold_profile = Some(hits);
        }
        let local = cached.or_else(|| {
            let hits = self.cold_profile.as_ref()?;
            let Ok(pos) = hits.binary_search_by_key(&entry.index, |(i, _)| *i) else { return None };
            hits.get(pos).map(|(_, bytes)| bytes.as_slice())
        });
        if let Some(raw) = local {
            entry.verify_raw(raw).map_err(|error| ProfileCliError::from(error).into_cli(heap))?;
            consume_bundle_segment(self.lent, entry, raw, None)
                .map_err(|error| error.into_cli(heap))?;
            self.report.fast_path_hits = self.report.fast_path_hits.checked_add(1)
                .ok_or_else(invalid_store_bundle)?;
            self.report.bytes_saved_via_range = self.report.bytes_saved_via_range.saturating_add(entry.wire_len);
        } else {
            let wire = self.source.read(entry.wire_offset..entry.wire_end(), heap)
                .map_err(|error| error.into_cli(heap))?;
            decode_bundle_segment(self.lent, entry, wire.as_slice(), heap, None)
                .map_err(|error| error.into_cli(heap))?;
        }
        if cached.is_none() {
            self.lent.commit().map_err(|error| ProfileCliError::from(error).into_cli(heap))?;
        }
        self.complete(index, if local.is_some() { 0 } else { entry.wire_len })?;
        Ok(true)
    }

    /// Completes one remaining cold segment from cache or transport while the child runs.
    fn step_background_cold_prefetch(&mut self) -> Result<bool, CliError> {
        while self.next_cold < self.prefix.entries.len() {
            let index = self.next_cold;
            let index = u32::try_from(index).map_err(|_| invalid_store_bundle())?;
            let fetched = self.fault_fill_cold_segment(index)?;
            self.next_cold += 1;
            if fetched {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn complete_cold_prefetch(&mut self) -> Result<(), CliError> {
        while self.step_background_cold_prefetch()? {}
        Ok(())
    }
}

type BundlePages = GuardedVec<'static, (u32, Scratch<'static, u8>)>;

fn decode_bundle_segment<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    entry: BundleDirEntry,
    wire: &[u8],
    heap: StoreAlloc,
    pages: Option<&mut BundlePages>,
) -> Result<(), ProfileCliError> {
    let raw = entry.decode_raw(wire, heap)?;
    consume_bundle_segment(lent, entry, raw.as_slice(), pages)
}

fn consume_bundle_segment<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    entry: BundleDirEntry,
    raw: &[u8],
    mut executable: Option<&mut BundlePages>,
) -> Result<(), ProfileCliError> {
    for row in profile_cmd::bundle_records(entry, raw)? {
        let (key, tag, payload) = row?;
        if tag != profile_cmd::EXECUTABLE_PAGE_TAG {
            continue;
        }
        let index = profile_cmd::executable_page_index(key, tag)
            .ok_or_else(|| ProfileCliError::Transport(StreamDriverError::InvalidStoreBundle))?;
        let pages = executable.as_deref_mut()
            .ok_or_else(|| ProfileCliError::Transport(StreamDriverError::InvalidStoreBundle))?;
        let mut bytes = with alloc = pages.alloc() { Scratch::new() };
        with alloc = pages.alloc() { bytes.try_extend_from_slice(payload) }
            .map_err(|_| ProfileCliError::Transport(StreamDriverError::AllocFailure))?;
        pages.try_push((index, bytes))
            .map_err(|_| ProfileCliError::Transport(StreamDriverError::AllocFailure))?;
    }
    profile_cmd::cache_verified_bundle_segment(lent, &entry, raw)
}

#[expect(clippy::too_many_arguments, reason = "explicit profile, transport, store and launch capabilities")]
fn run_bzex01_streaming_package<'id, D: Driver, T>(
    cx: &Cx,
    fs: &Fs,
    cwd: &str,
    profile_dir: &Dir<ReadWrite>,
    lent: &Lent<D, StoreAlloc>,
    name: &str,
    expected_prefix: Option<&[u8]>,
    target: &str,
    peers: &[ConfiguredSwarmPeer],
    transport: &mut HttpStreamTransport<'_>,
    alloc: &BrandedAlloc<'id, StoreAlloc>,
    launch: impl FnOnce(&[u8], &mut Bzex01StreamingSession<'_, '_, D>) -> Result<T, CliError>,
) -> Result<(T, Bzex01StreamingReport), CliError> {
    let heap = *alloc.alloc();
    let mut source = StoreBundleSource { cx, fs, cwd, name, transport, profile_dir };
    let prefix = match expected_prefix {
        Some(signed) => {
            let length = u64::try_from(signed.len()).map_err(|_| invalid_store_bundle())?;
            let prefix = parse_bundle_prefix_checked(signed, None, StoreBundleLimits::DEFAULT, heap)
                .map_err(|_| invalid_store_bundle())?;
            // The authenticated directory already binds every extent digest.
            // Verify each local or remote extent against it before use.
            if prefix.dir_end != length {
                return Err(invalid_store_bundle());
            }
            prefix
        }
        None => profile_cmd::fetch_bundle_prefix(&mut |range| source.read(range, heap), heap)
            .map_err(|error| error.into_cli(heap))?,
    };
    if prefix.header.target.as_str() != target || prefix.entries.is_empty() {
        return Err(invalid_store_bundle());
    }
    // A zero startup count declares no partition, so verify every segment before launch.
    let startup = if prefix.header.startup_segments == 0 {
        prefix.entries.len()
    } else {
        usize::try_from(prefix.header.startup_segments).map_err(|_| invalid_store_bundle())?
    };
    let entries = prefix.entries.as_slice().get(..startup).ok_or_else(invalid_store_bundle)?;
    let mut pages = BundlePages::new_in(heap);
    let mut complete = GuardedVec::new_in(heap);
    complete.try_reserve(prefix.entries.len())
        .map_err(|_| stream_error_to_cli(&StreamDriverError::AllocFailure))?;
    for entry in entries {
        let hit = profile_cmd::cached_bundle_segment(lent, entry)
            .map_err(|error| error.into_cli(heap))?;
        if let Some(raw) = hit {
            entry.verify_raw(raw).map_err(|error| ProfileCliError::from(error).into_cli(heap))?;
            consume_bundle_segment(lent, *entry, raw, Some(&mut pages))
                .map_err(|error| error.into_cli(heap))?;
        }
        complete.push(hit.is_some());
    }
    // Avoid locking and decoding the entire installation profile on an all-CAS hit.
    if complete.contains(&false) {
        profile_cmd::with_profile(cx, profile_dir, alloc, |profile| {
            for (entry, done) in entries.iter().zip(complete.iter_mut()) {
                if *done {
                    continue;
                }
                if let Some(raw) = profile_cmd::profile_segment(profile, entry) {
                    entry.verify_raw(raw)?;
                    consume_bundle_segment(lent, *entry, raw, Some(&mut pages))?;
                    *done = true;
                }
            }
            Ok(())
        }).map_err(|error| error.into_cli(heap))?;
    }
    // The planner visits the directory once in order. Pair it with the exact
    // startup bitmap before appending cold slots.
    let mut startup_hits = complete.iter().copied().enumerate();
    let mut invalid_index = false;
    let plan = plan_missing_segment_ranges(entries, |entry| {
        match startup_hits.next() {
            Some((index, hit)) if usize::try_from(entry.index) == Ok(index) => hit,
            Some(_) | None => {
                invalid_index = true;
                false
            }
        }
    }, 0, heap).map_err(|_| invalid_store_bundle())?;
    if invalid_index || startup_hits.next().is_some() {
        return Err(invalid_store_bundle());
    }
    let mut report = Bzex01StreamingReport {
        #[cfg(all(test, feature = "fetch"))]
        cold_bytes_fetched_at_launch: 0,
        cold_bytes_fetched: 0,
        fast_path_hits: plan.cached_segments,
        #[cfg(all(test, feature = "fetch"))]
        bytes_fetched_shared: plan.range_fetch_bytes.saturating_sub(plan.missing_wire_bytes),
        bytes_saved_via_range: plan.bytes_saved_via_range,
        segments_completed: plan.cached_segments,
        #[cfg(all(test, feature = "fetch"))]
        segment_count: prefix.header.segment_count,
        #[cfg(feature = "fetch")]
        race_stats: RaceStats::ZERO,
        bytes_downloaded: 0,
    };
    let ranges = plan.ranges.as_slice();
    if source.transport.offline && source.is_http() && !ranges.is_empty() {
        return Err(stream_error_to_cli(&StreamDriverError::OfflineMiss));
    }
    // Peers address individual digests. Only a singleton plan can race a peer
    // without breaking up a merged request or serializing independent spans.
    #[cfg(feature = "fetch")]
    let race = match ranges {
        [span] if source.is_http() && !peers.is_empty() => match span.segment_indices.as_slice() {
            [index] => Some(*index),
            [] | [_, _, ..] => None,
        },
        [] | [_] | [_, _, ..] => None,
    };
    #[cfg(feature = "fetch")]
    let ranges: &[StartupRange] = if let Some(index) = race {
        let &entry = entries.get(index).ok_or_else(invalid_store_bundle)?;
        let done = complete.get_mut(index).ok_or_else(invalid_store_bundle)?;
        if *done {
            return Err(invalid_store_bundle());
        }
        let (raw, stats) = range_race::race_wire(source.transport, source.name, peers, entry)
            .map_err(|err| stream_error_to_cli(&err))?;
        consume_bundle_segment(lent, entry, raw.as_slice(), Some(&mut pages))
            .map_err(|error| error.into_cli(heap))?;
        record_race_stats(&mut report.race_stats, stats);
        *done = true;
        &[]
    } else {
        ranges
    };
    #[cfg(not(feature = "fetch"))]
    let _ = peers;
    source.read_startup_ranges(ranges, heap, |span, body| {
        for segment in span.split_response(entries, body).map_err(|_| invalid_store_bundle())? {
            let (index, entry, wire) = segment.map_err(|_| invalid_store_bundle())?;
            let done = complete.get_mut(index).ok_or_else(invalid_store_bundle)?;
            if *done {
                return Err(invalid_store_bundle());
            }
            decode_bundle_segment(lent, entry, wire, heap, Some(&mut pages))
                .map_err(|error| error.into_cli(heap))?;
            *done = true;
        }
        Ok(())
    })?;
    if complete.contains(&false) {
        return Err(invalid_store_bundle());
    }
    complete.resize(prefix.entries.len(), false);
    report.segments_completed = report.segments_completed.checked_add(plan.missing_segments).ok_or_else(invalid_store_bundle)?;
    report.bytes_downloaded = plan.range_fetch_bytes;
    let mut session = Bzex01StreamingSession {
        source, lent, prefix, complete, cold_profile: None, report, alloc: heap, startup, next_cold: startup,
    };
    lent.commit().map_err(|error| ProfileCliError::from(error).into_cli(heap))?;
    let binary = assemble_bundle_image(pages, session.prefix.header.executable_len, heap)?;
    if session.source.transport.offline && session.source.is_http() {
        // Detect an incomplete local bundle before starting a child with side effects.
        session.complete_cold_prefetch()?;
    }
    #[cfg(all(test, feature = "fetch"))]
    {
        session.report.cold_bytes_fetched_at_launch = session.report.cold_bytes_fetched;
    }
    // The launcher owns optional prefetch. Never retry a failed range after
    // the child exits, which would replace its status with a transport error.
    let result = launch(binary.as_slice(), &mut session)?;
    Ok((result, session.report()))
}

fn assemble_bundle_image(
    mut pages: BundlePages,
    executable_len: u64,
    heap: StoreAlloc,
) -> Result<Scratch<'static, u8>, CliError> {
    pages.sort_unstable_by_key(|(index, _)| *index);
    let mut binary = with alloc = heap { Scratch::new() };
    for (expected, (index, page)) in pages.iter().enumerate() {
        if u32::try_from(expected) != Ok(*index) || page.is_empty() {
            return Err(invalid_store_bundle());
        }
        with alloc = heap { binary.try_extend_from_slice(page.as_slice()) }
            .map_err(|_| stream_error_to_cli(&StreamDriverError::AllocFailure))?;
    }
    // Consecutive indices alone cannot distinguish a full image from its prefix.
    // The authenticated size covers executable pages in every partition.
    if binary.is_empty() || u64::try_from(binary.len()) != Ok(executable_len) {
        return Err(invalid_store_bundle());
    }
    Ok(binary)
}

// A held descriptor pins the inode until the child exits, including when an
// interpreter reopens a script by name. Neither launch path resolves the cache name.
#[cfg(unix)]
struct PinnedExecutable {
    file: blaze_sys::posix::io::OwnedFd,
    program: FixedString<96>,
    stamp: bstd::fs::Stamp,
}

#[cfg(unix)]
impl PinnedExecutable {
    fn checked_path(&self) -> Result<&str, CliError> {
        if executable_stamp(self.file.fd())? != self.stamp {
            return Err(invalid_store_bundle());
        }
        self.program.text().map_err(|_| invalid_store_bundle())
    }
}

#[cfg(unix)]
fn executable_stamp(fd: blaze_sys::Fd) -> Result<bstd::fs::Stamp, CliError> {
    use blaze_sys::posix::proc::{S_IFMT, S_IFREG, stat_fd};

    let stat = stat_fd(fd).map_err(|_| invalid_store_bundle())?;
    if stat.st_mode & S_IFMT != S_IFREG || stat.st_ino == 0 || stat.st_nlink > 1 {
        return Err(invalid_store_bundle());
    }
    #[cfg(target_os = "linux")]
    let dev = stat.st_dev;
    #[cfg(target_os = "macos")]
    let dev = u64::from(u32::from_ne_bytes(stat.st_dev.to_ne_bytes()));
    let bits = |value: i64| u64::from_ne_bytes(value.to_ne_bytes());
    let ns = |s: i64, n: i64| bits(s).wrapping_mul(1_000_000_000).wrapping_add(bits(n));
    Ok(bstd::fs::Stamp {
        dev,
        ino: stat.st_ino,
        len: u64::try_from(stat.st_size).map_err(|_| invalid_store_bundle())?,
        modified_ns: if stat.st_mtime < 0 {
            0
        } else {
            bits(stat.st_mtime).saturating_mul(1_000_000_000)
                .saturating_add(bits(stat.st_mtime_nsec))
        },
        changed_ns: ns(stat.st_ctime, stat.st_ctime_nsec),
    })
}

#[cfg(unix)]
fn verify_open_executable(fd: blaze_sys::Fd, expected: &[u8]) -> Result<bstd::fs::Stamp, CliError> {
    let before = executable_stamp(fd)?;
    if usize::try_from(before.len) != Ok(expected.len()) {
        return Err(invalid_store_bundle());
    }
    let mut scratch = [0; 16384];
    let mut at = 0;
    while at < expected.len() {
        let len = scratch.len().min(expected.len() - at);
        let offset = u64::try_from(at).map_err(|_| invalid_store_bundle())?;
        let buf = scratch.get_mut(..len).ok_or_else(invalid_store_bundle)?;
        let n = blaze_sys::posix::io::pread(fd, buf, offset)
            .map_err(|_| invalid_store_bundle())?;
        let end = at.checked_add(n).ok_or_else(invalid_store_bundle)?;
        let read = buf.get(..n).ok_or_else(invalid_store_bundle)?;
        if n == 0 || expected.get(at..end) != Some(read) {
            return Err(invalid_store_bundle());
        }
        at = end;
    }
    if executable_stamp(fd)? != before {
        return Err(invalid_store_bundle());
    }
    Ok(before)
}

// Linux needs no named publication or reusable receipt. Seal first, then
// authenticate exactly the object the kernel will execute.
#[cfg(target_os = "linux")]
fn sealed_executable(bytes: &[u8]) -> Result<PinnedExecutable, CliError> {
    use blaze_sys::posix::io::{MemfdExec, MemfdFlags, Seals, add_seals, memfd_create, probe_memfd_exec, write};
    use blaze_sys::posix::proc::change_mode;

    let failed = |_| stream_error_to_cli(&StreamDriverError::LaunchFailed);
    let flags = MemfdFlags::CLOSE_ON_EXEC.with(MemfdFlags::ALLOW_SEALING);
    let flags = match probe_memfd_exec().map_err(failed)? {
        MemfdExec::Supported => flags.with(MemfdFlags::EXEC),
        MemfdExec::LegacyKernel => flags,
        MemfdExec::Denied(error) => return Err(failed(error)),
    };
    let file = memfd_create(blaze_sys::Path::new(c"blaze-bundle"), flags).map_err(failed)?;
    let fd = file.fd();
    let mut remaining = bytes;
    while !remaining.is_empty() {
        let n = write(fd, remaining).map_err(failed)?;
        if n == 0 {
            return Err(invalid_store_bundle());
        }
        remaining = remaining.get(n..).ok_or_else(invalid_store_bundle)?;
    }
    change_mode(fd, 0o500).map_err(failed)?;
    add_seals(fd, Seals::WRITE.with(Seals::GROW).with(Seals::SHRINK).with(Seals::SEAL)).map_err(failed)?;
    let stamp = verify_open_executable(fd, bytes)?;
    let mut program = FixedString::new();
    // The parent keeps its CLOEXEC descriptor through wait, even for shebangs.
    let _ = program.str("/proc/").int(blaze_sys::linux::getpid()).str("/fd/").int(fd.raw());
    Ok(PinnedExecutable { file, program, stamp })
}

#[cfg(target_os = "macos")]
fn with_private_executable<T>(
    home: &str,
    bytes: &[u8],
    launch: impl FnOnce(&PinnedExecutable) -> Result<T, CliError>,
) -> Result<T, CliError> {
    use blaze_sys::posix::io::{CWD, OpenFlags, getentropy, openat, write};
    use blaze_sys::posix::proc::{Unlink, change_mode, unlink_at};

    // Never reuse a cache inode. Even chmod cannot revoke an existing writer.
    // Create without access permissions and grant only read/execute after writing.
    let failed = |_| stream_error_to_cli(&StreamDriverError::LaunchFailed);
    let mut nonce = [0; 16];
    getentropy(&mut nonce).map_err(failed)?;
    let mut hex = [0; 32];
    let mut name = FixedString::<96>::new();
    let _ = name.str(".blaze-exec-").str(blaze_hex::encode_array_str::<16, 32>(&nonce, &mut hex));
    let mut base = [0; 4096];
    let directory = blaze_sys::Path::in_buffer(home.as_bytes(), &mut base).map_err(failed)?;
    let dir = openat(
        CWD,
        directory,
        OpenFlags::READ
            .with(OpenFlags::DIRECTORY)
            .with(OpenFlags::CLOSE_ON_EXEC)
            .with(OpenFlags::NO_FOLLOW),
        0,
    )
    .map_err(failed)?;
    let mut buffer = [0; 96];
    let path = blaze_sys::Path::in_buffer(name.as_str().as_bytes(), &mut buffer).map_err(failed)?;
    let flags = OpenFlags::CLOSE_ON_EXEC.with(OpenFlags::NO_FOLLOW);
    let writer = openat(dir.fd(), path, flags.with(OpenFlags::CREATE).with(OpenFlags::EXCLUSIVE).with(OpenFlags::WRITE), 0)
        .map_err(failed)?;
    let result = (|| {
        let fd = writer.fd();
        let mut remaining = bytes;
        while !remaining.is_empty() {
            let n = write(fd, remaining).map_err(failed)?;
            if n == 0 {
                return Err(invalid_store_bundle());
            }
            remaining = remaining.get(n..).ok_or_else(invalid_store_bundle)?;
        }
        change_mode(fd, 0o500).map_err(failed)?;
        let original = executable_stamp(fd)?;
        // Keep the inode live across the handoff to the read-only descriptor.
        // Darwin volfs also pins interpreter reopens independently of the name.
        let mut program = FixedString::new();
        let _ = program.str("/.vol/").int(original.dev).str("/").int(original.ino);
        let mut lookup = [0; 96];
        let volume_path = blaze_sys::Path::in_buffer(program.as_str().as_bytes(), &mut lookup).map_err(failed)?;
        let file = openat(CWD, volume_path, flags.with(OpenFlags::READ).with(OpenFlags::NONBLOCK), 0)
            .map_err(failed)?;
        drop(writer);
        let stamp = verify_open_executable(file.fd(), bytes)?;
        if stamp.dev != original.dev || stamp.ino != original.ino {
            return Err(invalid_store_bundle());
        }
        launch(&PinnedExecutable { file, program, stamp })
    })();
    if let Err(why) = unlink_at(dir.fd(), path, Unlink::File) {
        let mut msg = FixedString::<256>::new();
        let _ = msg.str("failed to unlink private executable ").str(name.as_str())
            .str(": ").str(why.what()).str(" (errno ").int(why.raw()).str(")");
        if let Err(error) = result {
            bstd::error::ignored(error, Ignore::UnlinkFailureWins);
        }
        return Err(CliError::Prebuilt(msg));
    }
    result
}

#[cfg(target_os = "macos")]
const PREBUILT_EXEC_SUBDIR: &str = "prebuilt-exec";

#[cfg(target_os = "macos")]
fn ensure_private_exec_dir<'f>(
    cx: &Cx,
    fs: &Fs,
    home_root: HomeRoot<'_>,
    frame: &'f Frame,
) -> Result<blaze_own::String<&'f Frame>, CliError> {
    let failed = || stream_error_to_cli(&StreamDriverError::LaunchFailed);
    let home_dir = home_root.open_private(cx, fs).map_err(|_: HomeError| failed())?;
    let exec_folder = Path::new(PREBUILT_EXEC_SUBDIR).map_err(|_| failed())?;
    let look = home_dir.look(cx, &exec_folder).map_err(|_| failed())?;
    match look.look.kind {
        bstd::fs::EntryKind::Dir | bstd::fs::EntryKind::Gone => {}
        bstd::fs::EntryKind::File
        | bstd::fs::EntryKind::Link
        | bstd::fs::EntryKind::Other
        | bstd::fs::EntryKind::Unknown => return Err(failed()),
    }
    let _ = home_dir.make_private(cx, &exec_folder).map_err(|_| failed())?;
    let _ = home_root.open_private(cx, fs).map_err(|_: HomeError| failed())?;
    let _ = home_root
        .open_private_subpath(cx, fs, PREBUILT_EXEC_SUBDIR, frame)
        .map_err(|_: HomeError| failed())?;
    Ok(home_root.format_subpath(PREBUILT_EXEC_SUBDIR, frame))
}

#[expect(clippy::too_many_arguments, reason = "explicit command capabilities and stream coordinates")]
fn execute_store_bundle<D: Driver>(
    watch: &dyn blaze_screen::Watch,
    cx: &Cx,
    fs: &Fs,
    env: Option<&Env>,
    host: &Host,
    err: &Out,
    home_root: HomeRoot<'_>,
    flags: &crate::Flags<'_>,
    source: &str,
    signed_prefix: Option<&[u8]>,
    target: &str,
    command: &str,
    peers: &[ConfiguredSwarmPeer],
    transport: &mut HttpStreamTransport<'_>,
    lent: &Lent<D, StoreAlloc>,
    frame: &Frame,
) -> Result<(Status, StreamedPrebuiltReport), CliError> {
    let home = crate::store::Home::of(cx, fs, Some(home_root))?;
    let heap = transport.alloc;
    let profile = profile_cmd::open_profile_dir(cx, &home).map_err(|error| error.into_cli(heap))?;
    let cwd = profile_cmd::profile_cwd(cx, env)?;
    let peer_count = u32::try_from(peers.len()).map_err(|_| CliError::Usage("too many prebuilt peers"))?;
    let mut image_len = 0;
    let (status, report) = BrandedAlloc::scope(heap, |alloc| {
        run_bzex01_streaming_package(
            cx, fs, cwd.as_str(), &profile, lent, source, signed_prefix, target, peers, transport, alloc,
            |bytes, cold| {
                image_len = u64::try_from(bytes.len()).map_err(|_| invalid_store_bundle())?;
                let mut launch = |program: LaunchProgram<'_>| {
                    watch.see(blaze_screen::Step::Started);
                    launch_verified_executable_during(
                        cx, fs, env, host, home_root, flags, program, command, frame,
                        || {
                            // The child is running independently while the parent services cold ranges.
                            if let Err(error) = cold.complete_cold_prefetch() {
                                let message = blaze_own::text::format(frame, core::format_args!("could not finish downloading the program: {error}"));
                                let told = crate::write_run_diagnostic(cx, err, env, flags.view, flags.color, message.as_str());
                                bstd::error::ignored(error, Ignore::ChildStatusWins);
                                if let Err(unsaid) = told {
                                    bstd::error::ignored(unsaid, Ignore::ChildStatusWins);
                                }
                            }
                        },
                    )
                };
                if cx.is_simulated() {
                    use blaze_ids::extent::{ExtentKind, ExtentRef, STORE_EXTENT_ALIGNMENT};
                    let digest = ExtentRef::new(ExtentKind::Executable, STORE_EXTENT_ALIGNMENT, bytes).id.0;
                    let mut hex = [0; 64];
                    let encoded = blaze_hex::encode_array_str::<32, 64>(&digest, &mut hex);
                    let mut leaf = FixedString::<96>::new();
                    let _ = leaf.str("run-bin-").str(encoded);
                    let path = Path::new(leaf.as_str())?;
                    let mut relative = FixedString::<112>::new();
                    let _ = relative.str("profile/").str(leaf.as_str());
                    let executable = home_root.format_subpath(relative.as_str(), frame);
                    profile.publish_synced(cx, &path, Content::bytes(bytes))?;
                    return launch(LaunchProgram::Path(executable.as_str()));
                }
                with_pinned_executable(cx, fs, home_root, bytes, frame, launch)
            },
        )
    })?;
    let launch_mode = if report.bytes_downloaded == report.cold_bytes_fetched {
        LaunchMode::DirectMmap
    } else {
        LaunchMode::StreamingStartup
    };
    Ok((status, StreamedPrebuiltReport {
        launch_mode,
        chunks_verified: report.segments_completed,
        bytes_downloaded: report.bytes_downloaded,
        bytes_from_local_store: 0,
        peer_count,
        total_binary_bytes: image_len,
    }))
}

#[expect(clippy::too_many_arguments, reason = "explicit command capabilities and stream coordinates")]
pub(crate) fn execute_bzex01<D: Driver>(
    cx: &Cx,
    fs: &Fs,
    env: &Env,
    host: &Host,
    err: &Out,
    home_root: HomeRoot<'_>,
    flags: &crate::Flags<'_>,
    source: &str,
    peers: &[ConfiguredSwarmPeer],
    transport: &mut HttpStreamTransport<'_>,
    lent: &Lent<D, StoreAlloc>,
    frame: &Frame,
) -> Result<Status, CliError> {
    let command = flags.select.bin.unwrap_or("blaze-bundle");
    transport.offline = flags.offline;
    execute_store_bundle(
        &blaze_screen::Unwatched, cx, fs, Some(env), host, err, home_root, flags, source, None,
        host_target_triple(), command, peers, transport, lent, frame,
    ).map(|(status, _)| status)
}

fn with_pinned_executable(
    cx: &Cx,
    fs: &Fs,
    home_root: HomeRoot<'_>,
    bytes: &[u8],
    frame: &Frame,
    launch: impl FnOnce(LaunchProgram<'_>) -> Result<Status, CliError>,
) -> Result<Status, CliError> {
    #[cfg(target_os = "linux")]
    {
        let _ = (cx, fs, home_root, frame);
        let pinned = sealed_executable(bytes)?;
        launch(LaunchProgram::Pinned(&pinned))
    }
    #[cfg(target_os = "macos")]
    {
        let exec_dir = ensure_private_exec_dir(cx, fs, home_root, frame)?;
        with_private_executable(exec_dir.as_str(), bytes, |pinned| launch(LaunchProgram::Pinned(pinned)))
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    {
        let _ = (cx, fs, home_root, bytes, frame, launch);
        Err(stream_error_to_cli(&StreamDriverError::LaunchFailed))
    }
}

/// Streams and launches the verified image with a remote capability manifest.
/// The grants are enforced by cooperating runtimes. Spawner::start does not
/// install a kernel sandbox for arbitrary native code.
#[expect(clippy::too_many_arguments, reason = "explicit capabilities and verified launch plan at command edge (rule 75)")]
pub(crate) fn execute_verified_prebuilt<D: Driver>(
    cx: &Cx,
    fs: &Fs,
    env: Option<&Env>,
    host: &Host,
    err: &Out,
    home_root: Option<HomeRoot<'_>>,
    flags: &crate::Flags<'_>,
    watch: &dyn blaze_screen::Watch,
    artifact: &VerifiedPrebuiltArtifact,
    plan: &VerifiedStreamPlan,
    peers: &[ConfiguredSwarmPeer],
    transport: &mut HttpStreamTransport<'_>,
    chunk_store: &mut LocalCasChunkStore<'_, D>,
    frame: &Frame,
) -> Result<(Status, StreamedPrebuiltReport), CliError> {
    let Some(home_root) = home_root else {
        return Err(stream_error_to_cli(&StreamDriverError::LaunchFailed));
    };
    transport.offline = flags.offline;
    if plan.stream_mode == PrebuiltStreamMode::StoreBundleBzex01 {
        if plan.payload_url.is_empty() {
            return Err(invalid_store_bundle());
        }
        let (header, signed_prefix) = chunk_store.get_envelope(&plan.cas_envelope_key)
            .map_err(|err| stream_error_to_cli(&err))?
            .ok_or_else(|| stream_error_to_cli(&StreamDriverError::ChunkStoreFailed))?;
        if header.stream_mode != plan.stream_mode || header.payload_url != plan.payload_url
            || !ct_eq_32(&blaze_ids::b3::hash(signed_prefix), &artifact.bundle_blake3().0)
        {
            return Err(stream_error_to_cli(&StreamDriverError::InvalidPrebuiltEnvelope));
        }
        return execute_store_bundle(
            watch, cx, fs, env, host, err, home_root, flags, plan.payload_url.as_str(), Some(signed_prefix),
            artifact.target_triple(), artifact.bin(), peers, transport, chunk_store.lent, frame,
        );
    }
    let erased = blaze_own::Erased::new(frame);
    let alloc = erased.handle();

    BrandedAlloc::scope(alloc, |ba| {
        let mut binary_bytes = with alloc = alloc { Scratch::new() };
        let (executable, report) = stream_and_verify_prebuilt_payload(
            artifact,
            plan,
            peers,
            transport,
            chunk_store,
            &mut binary_bytes,
            ba,
        ).map_err(|error| stream_error_to_cli(&error))?;
        if executable.is_empty() {
            return Err(stream_error_to_cli(&StreamDriverError::BundleEmptyArtifact));
        }

        watch.see(blaze_screen::Step::Started);
        let status = launch_verified_executable(
            cx, fs, env, host, home_root, flags, executable, artifact.bin(), frame,
        )?;
        Ok((status, report))
    })
}

#[expect(clippy::too_many_arguments, reason = "explicit launch capabilities")]
pub(crate) fn launch_verified_executable(
    cx: &Cx,
    fs: &Fs,
    env: Option<&Env>,
    host: &Host,
    home_root: HomeRoot<'_>,
    flags: &crate::Flags<'_>,
    bytes: &[u8],
    arg0: &str,
    frame: &Frame,
) -> Result<Status, CliError> {
    let launch = |program: LaunchProgram<'_>| {
        launch_verified_executable_during(cx, fs, env, host, home_root, flags, program, arg0, frame, || {})
    };
    if cx.is_simulated() {
        let digest = blaze_ids::b3::hash(bytes);
        let mut hex = [0; 64];
        let leaf = blaze_hex::encode_array_str::<32, 64>(&digest, &mut hex);
        let dir = home_root
            .open_subpath(cx, fs, PREBUILT_BINS_DIR, frame)
            .map_err(|_: HomeError| stream_error_to_cli(&StreamDriverError::LaunchFailed))?;
        dir.publish_synced(cx, &Path::new(leaf)?, Content::bytes(bytes))?;
        let mut rel = FixedString::<128>::new();
        let _ = rel.str(PREBUILT_BINS_DIR).str("/").str(leaf);
        let path = home_root.format_subpath(rel.as_str(), frame);
        return launch(LaunchProgram::Path(path.as_str()));
    }
    with_pinned_executable(cx, fs, home_root, bytes, frame, launch)
}

enum LaunchProgram<'a> {
    Path(&'a str),
    #[cfg(unix)]
    Pinned(&'a PinnedExecutable),
}

/// The runtime grant wire is separate from the attenuated BLZCAP01 policy.
/// Without a proof that a grant is within the inherited ceiling, only the
/// empty wire is safe to pass alongside that ceiling.
fn checked_prebuilt_grants<'a>(
    inherited: Option<&str>,
    wire: Option<&'a str>,
) -> Result<&'a str, CliError> {
    let wire = wire.ok_or_else(|| CliError::Text { what: "missing remote prebuilt grants" })?;
    if inherited == Some("") {
        return Err(CliError::Text { what: "empty inherited BLAZE_CAP_MANIFEST path" });
    }
    if inherited.is_some() && wire.as_bytes() != crate::grant_spec::VERSION_PREFIX {
        return Err(CliError::Text {
            what: "cannot verify prebuilt --grant or --grants against inherited BLAZE_CAP_MANIFEST",
        });
    }
    Ok(wire)
}

#[expect(clippy::too_many_arguments, reason = "explicit launch capabilities")]
fn launch_verified_executable_during(
    cx: &Cx,
    fs: &Fs,
    env: Option<&Env>,
    host: &Host,
    home_root: HomeRoot<'_>,
    flags: &crate::Flags<'_>,
    program: LaunchProgram<'_>,
    arg0: &str,
    frame: &Frame,
    while_running: impl FnOnce(),
) -> Result<Status, CliError> {
    // Supply only explicit capability variables, never the ambient environment.
    let inherited_cap = crate::env_var(env, crate::cap_sandbox::BLAZE_CAP_MANIFEST_VAR)?;
    let grants_erased = blaze_own::Erased::new(frame);
    let grants_wire = crate::program::encode_grants_wire(flags, true, grants_erased.handle())?;
    let wire = checked_prebuilt_grants(inherited_cap, grants_wire.as_ref().map(|wire| wire.0.as_str()))?;
    let cap_flags = crate::cap_sandbox::CapCliFlags {
        allow_read: flags.cap_allow_read.as_slice(),
        allow_write: flags.cap_allow_write.as_slice(),
        allow_net: flags.cap_allow_net.as_slice(),
        allow_env: flags.cap_allow_env.as_slice(),
        allow_run: flags.cap_allow_run.as_slice(),
        allow_all: flags.cap_allow_all,
    };
    let caps_dir = home_root
        .open_subpath(cx, fs, PREBUILT_CAPS_DIR, frame)
        .map_err(|_: HomeError| stream_error_to_cli(&StreamDriverError::LaunchFailed))?;
    let caps_abs = home_root.format_subpath(PREBUILT_CAPS_DIR, frame);
    let cap_paths = crate::cap_sandbox::materialize_cap_launch_paths(
        cx,
        fs,
        &caps_dir,
        caps_abs.as_str(),
        inherited_cap,
        crate::cap_sandbox::CapRunKind::RemoteRun,
        cap_flags,
        true,
        frame,
    )
    .map_err(|e| crate::cap_sandbox::to_cli_error(&e))?;
    let mut launch_env = GuardedVec::new_in(frame.arena().alloc());
    crate::cap_sandbox::apply_cap_env(&mut launch_env, cap_paths);

    launch_env.push((crate::grant_spec::VAR, frame.alloc_str(wire)));

    // Spawn the verified executable with inherited stdio via `bstd::procs::Spawner` and wait!
    let spawner = host
        .spawner()
        .map_err(|_| stream_error_to_cli(&StreamDriverError::LaunchFailed))?;
    let spec = bstd::procs::RunSpec {
        program: match program {
            LaunchProgram::Path(path) => path,
            #[cfg(unix)]
            LaunchProgram::Pinned(pinned) => pinned.checked_path()?,
        },
        arg0: Some(arg0),
        args: flags.program.as_slice(),
        env: launch_env.as_slice(),
        dir: ".",
        streams: bstd::procs::Streams::INHERIT,
        own_group: false,
        parent_death: bstd::procs::ParentDeath::STRONGEST,
    };
    let held = bstd::procs::ForegroundGuard::enter()
        .map_err(|_| stream_error_to_cli(&StreamDriverError::LaunchFailed))?;
    let bstd::procs::Started { mut child, pipes: _ } = spawner
        .start(cx, &spec)
        .map_err(|_| stream_error_to_cli(&StreamDriverError::LaunchFailed))?;
    while_running();
    let exit = loop {
        match child
            .wait(bstd::Deadline::NEVER)
            .map_err(|_| stream_error_to_cli(&StreamDriverError::LaunchFailed))?
        {
            bstd::procs::Waited::Ended(exit) => break exit,
            bstd::procs::Waited::Running(still) => child = still,
        }
    };
    drop(held);
    Ok(Status(crate::run_parent::status_of(exit)))
}

#[cfg(test)]
mod tests {
    use super::checked_prebuilt_grants;
    #[cfg(feature = "fetch")]
    use core::time::Duration;
    #[cfg(feature = "fetch")]
    use blaze_cas::plain::Namespace as CasNamespace;
    #[cfg(feature = "fetch")]
    use blaze_cli_prebuilt::{
        PrebuiltEnvelopeHeader, copy_fixed_url, encode_prebuilt_envelope, format_boot_stream_url,
    };
    #[cfg(feature = "fetch")]
    use blaze_fetch::attested::{
        ArtifactKind, AttestedBuildManifest, AttestedManifestInput, EntryKind, MinimalEntry,
        OidcSlsaAttestation, OidcSlsaInput, PrebuiltSource,
        GITHUB_OIDC_ISSUER, SLSA_PROVENANCE_PREDICATE_V1, compute_slsa_predicate_digest,
    };
    #[cfg(feature = "fetch")]
    use blaze_fetch::digest::{Algo, Hashed};
    #[cfg(feature = "fetch")]
    use blaze_fetch::stream_exec::MAX_URL_BYTES;
    #[cfg(feature = "fetch")]
    use bstd::fs::Durable;
    #[cfg(feature = "fetch")]
    use super::{
        BrandedAlloc, BundlePages, CliError, Content, FixedString, Frame, HttpStreamTransport,
        LivePrebuiltDecision, LocalCasChunkStore, Path, PrebuiltPolicy, PrebuiltStreamMode,
        Scratch, Status, StoreBundleLimits, Writes, assemble_bundle_image, collect_configured_peers,
        emit_stream_bundle_to_dir, execute_verified_prebuilt, host_target_triple,
        parse_bundle_prefix_checked, profile_cmd, resolve_for_run, run_bzex01_streaming_package,
        stream_and_verify_prebuilt_payload,
    };
    #[cfg(target_os = "linux")]
    use super::sealed_executable;
    #[cfg(target_os = "macos")]
    use super::with_private_executable;
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    use super::verify_open_executable;

    #[cfg(feature = "fetch")]
    const SAMPLE_SHA: &str = "0123456789abcdef0123456789abcdef01234567";
    #[cfg(feature = "fetch")]
    const SAMPLE_TARGET: &str = "aarch64-apple-darwin";

    #[test]
    fn prebuilt_runtime_grants_cannot_bypass_an_inherited_ceiling() {
        let parent = Some("/parent.blzcap");
        bstd::test::assert_err(checked_prebuilt_grants(None, None));
        bstd::test::assert_err(checked_prebuilt_grants(Some(""), Some("1:")));
        bstd::test::assert_err(checked_prebuilt_grants(parent, Some("1:all")));
        bstd::test::assert_err(checked_prebuilt_grants(parent, Some("1:fs=/")));
        assert_eq!(checked_prebuilt_grants(parent, Some("1:")).unwrap_or_else(|e| panic!("deny all: {e:?}")), "1:");
        assert_eq!(checked_prebuilt_grants(None, Some("1:time")).unwrap_or_else(|e| panic!("explicit grant: {e:?}")), "1:time");
    }

    #[cfg(feature = "fetch")]
    use core::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    #[cfg(feature = "fetch")]
    use std::io::{Read as _, Write as _};
    #[cfg(feature = "fetch")]
    use std::net::{TcpListener, TcpStream};
    #[cfg(feature = "fetch")]
    use std::sync::Arc;

    #[cfg(target_os = "linux")]
    #[test]
    fn sealed_bundle_rejects_overwrite_and_truncation() {
        use blaze_sys::posix::io::{ftruncate, pwrite};

        let pinned = sealed_executable(b"good").unwrap_or_else(|e| panic!("sealed launch image: {e:?}"));
        assert!(pwrite(pinned.file.fd(), b"evil", 0).is_err());
        assert!(ftruncate(pinned.file.fd(), 0).is_err());
        assert_eq!(std::fs::read(pinned.checked_path().unwrap_or_else(|e| panic!("pinned: {e:?}"))).unwrap_or_else(|e| panic!("read memfd: {e:?}")), b"good");
        assert!(verify_open_executable(pinned.file.fd(), b"evil").is_err());
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn retained_cache_writer_cannot_change_the_private_image() {
        use std::os::unix::fs::FileExt as _;

        let dir = blaze_core::temp::TempDir::for_test("blaze-bundle-private-");
        let cache = std::fs::File::create(dir.path().join("cached-image")).unwrap_or_else(|e| panic!("cache writer: {e:?}"));
        cache.write_all_at(b"good", 0).unwrap_or_else(|e| panic!("publish cache image: {e:?}"));
        with_private_executable(dir.path().to_str().unwrap_or_else(|| panic!("path")), b"good", |pinned| {
            cache.write_all_at(b"evil", 0).unwrap_or_else(|e| panic!("mutate through retained writer: {e:?}"));
            assert_eq!(std::fs::read(pinned.checked_path()?).unwrap_or_else(|e| panic!("private image: {e:?}")), b"good");
            cache.set_len(0).unwrap_or_else(|e| panic!("truncate cache image: {e:?}"));
            verify_open_executable(pinned.file.fd(), b"good")?;
            Ok(())
        }).unwrap_or_else(|e| panic!("launch private image: {e:?}"));
    }

    #[cfg(feature = "fetch")]
    #[test]
    fn bzex01_fetches_merged_spans_concurrently_and_defers_bad_cached_cold_bytes() {
        use blaze_cas::plain::{Settings, seal_segment};
        use blaze_ids::ContentId;
        use blaze_keyed::exec::RecordRef;
        use blaze_own::Share as _;
        use blaze_remote::store_bundle::{StoreBundleMeta, pack_startup_store_bundle};
        use crate::store::plain_place::{self, Facts};
        use std::io::{BufRead, BufReader};

        let heap = blaze_own::testing::heap();
        let namespace = CasNamespace::PUBLIC;
        let page = |index: u32, payload: &[u8]| {
            let mut key = [0; 32];
            key[..8].copy_from_slice(b"BZEXE001");
            key[28..].copy_from_slice(&index.to_be_bytes());
            let record = RecordRef { key: ContentId(key), tag: profile_cmd::EXECUTABLE_PAGE_TAG };
            let mut raw = std::vec::Vec::new_in(heap.alloc());
            seal_segment(namespace, &[(record, payload)], &mut raw).unwrap_or_else(|e| panic!("seal page: {e:?}"));
            raw
        };
        let cold = |id: u8| {
            let mut raw = std::vec::Vec::new_in(heap.alloc());
            let record = RecordRef { key: ContentId([id; 32]), tag: blaze_keyed::kind::Tag(3) };
            seal_segment(namespace, &[(record, &b"cold"[..])], &mut raw).unwrap_or_else(|e| panic!("seal cold segment: {e:?}"));
            raw
        };
        let mut bundle = blaze_own::Vec::new_in(heap.alloc());
        // A perfectly consecutive startup prefix must not launch if the last
        // executable page was assigned to the cold partition.
        pack_startup_store_bundle(
            StoreBundleMeta { namespace, toolchain: "stable", target: SAMPLE_TARGET, cfg: "default" },
            &[&page(0, b"a"), &page(1, b"bc")], 1, &mut bundle, heap.alloc(),
        ).unwrap_or_else(|e| panic!("pack split executable: {e:?}"));
        let split = parse_bundle_prefix_checked(bundle.as_slice(), None, StoreBundleLimits::DEFAULT, heap.alloc())
            .unwrap_or_else(|e| panic!("split prefix: {e:?}"));
        assert_eq!(split.header.executable_len, 3);
        let mut partial = BundlePages::new_in(heap.alloc());
        let mut first = with alloc = heap.alloc() { Scratch::new() };
        with alloc = heap.alloc() { first.push(b'a'); }
        partial.push((0, first));
        bstd::test::assert_err(assemble_bundle_image(partial, split.header.executable_len, heap.alloc()));
        pack_startup_store_bundle(
            StoreBundleMeta { namespace, toolchain: "stable", target: SAMPLE_TARGET, cfg: "default" },
            &[&page(0, b"a"), &page(1, b"b"), &page(2, b"c"), &page(3, b"d"), &page(4, b"ef"),
              &cold(9), &cold(10), &cold(11)],
            5, &mut bundle, heap.alloc(),
        ).unwrap_or_else(|e| panic!("pack startup pages: {e:?}"));
        let prefix = parse_bundle_prefix_checked(bundle.as_slice(), None, StoreBundleLimits::DEFAULT, heap.alloc())
            .unwrap_or_else(|e| panic!("bundle prefix: {e:?}"));
        let start = usize::try_from(prefix.dir_end).unwrap_or_else(|e| panic!("prefix length: {e:?}"));
        let middle = prefix.entries[2];
        let left = usize::try_from(middle.wire_offset).unwrap_or_else(|e| panic!("cached start: {e:?}"));
        let right = usize::try_from(middle.wire_end()).unwrap_or_else(|e| panic!("cached end: {e:?}"));
        let end = usize::try_from(prefix.entries[5].wire_offset).unwrap_or_else(|e| panic!("cold boundary: {e:?}"));
        let cold_ranges = [6usize, 7].map(|i| {
            let entry = prefix.entries[i];
            (usize::try_from(entry.wire_offset).unwrap_or_else(|e| panic!("start: {e:?}")), usize::try_from(entry.wire_end()).unwrap_or_else(|e| panic!("end: {e:?}")))
        });
        let listener = TcpListener::bind("127.0.0.1:0").unwrap_or_else(|e| panic!("range listener: {e:?}"));
        let url = std::format!("http://{}/bundle", listener.local_addr().unwrap_or_else(|e| panic!("address: {e:?}")));
        let wire = bundle.as_slice().to_vec();
        let server = std::thread::spawn(move || {
            let request = || {
                let (mut socket, _) = listener.accept().unwrap_or_else(|e| panic!("range connection: {e:?}"));
                let mut input = BufReader::new(&mut socket);
                let mut line = std::string::String::new();
                let mut found = None;
                loop {
                    line.clear();
                    assert_ne!(input.read_line(&mut line).unwrap_or_else(|e| panic!("request header: {e:?}")), 0);
                    if line == "\r\n" { break; }
                    if let Some((name, value)) = line.split_once(':')
                        && name.eq_ignore_ascii_case("range")
                    {
                        let (first, last) = value.trim().strip_prefix("bytes=").unwrap_or_else(|| panic!("range")).split_once('-').unwrap_or_else(|| panic!("bounds"));
                        found = Some((first.parse::<usize>().unwrap_or_else(|e| panic!("first: {e:?}")), last.parse::<usize>().unwrap_or_else(|e| panic!("last: {e:?}")) + 1));
                    }
                }
                drop(input);
                (socket, found.unwrap_or_else(|| panic!("range header")))
            };
            let send = |mut socket: TcpStream, (first, limit): (usize, usize)| {
                let head = std::format!(
                    "HTTP/1.1 206 Partial Content\r\nContent-Length: {}\r\nContent-Range: bytes {first}-{}/{}\r\nConnection: close\r\n\r\n",
                    limit - first, limit - 1, wire.len(),
                );
                socket.write_all(head.as_bytes()).unwrap_or_else(|e| panic!("response headers: {e:?}"));
                socket.write_all(&wire[first..limit]).unwrap_or_else(|e| panic!("response body: {e:?}"));
            };
            // Neither range gets a response until both are in flight.
            let (a, first) = request();
            let (b, second) = request();
            let mut spans = [first, second];
            spans.sort_unstable();
            assert_eq!(spans, [(start, left), (right, end)]);
            send(b, second);
            send(a, first);
            for expected in cold_ranges {
                let (socket, range) = request();
                assert_eq!(range, expected);
                send(socket, range);
            }
        });
        let temp = blaze_core::temp::TempDir::for_test("blaze-merged-startup-");
        let io = bstd::test::native(temp.path()).unwrap_or_else(|e| panic!("native world: {e:?}"));
        let cx = io.cx(core::time::Duration::from_secs(15), bstd::mem::TASK_FRAME).unwrap_or_else(|e| panic!("context: {e:?}"));
        let fs = io.need_fs().unwrap_or_else(|e| panic!("filesystem: {e:?}"));
        let clock = io.need_clock().unwrap_or_else(|e| panic!("clock: {e:?}"));
        let root = fs.root();
        let profile = root.make_dir(&cx, &Path::new("profile").unwrap_or_else(|e| panic!("path: {e:?}")), Durable::Yes).unwrap_or_else(|e| panic!("profile: {e:?}"));
        let driver = root.lend(&Path::new("store").unwrap_or_else(|e| panic!("store path: {e:?}")));
        let cfg = plain_place::config(driver.dir().share(), &Settings::default(), Facts { boot: Some(1), nonce: 3704 }, heap.alloc());
        let lent = plain_place::open(driver, cfg, heap.alloc()).unwrap_or_else(|e| panic!("store: {e:?}"));
        let cached = &bundle.as_slice()[left..right];
        let raw = middle.decode_raw(cached, heap.alloc())
            .unwrap_or_else(|e| panic!("verify middle page: {e:?}"));
        profile_cmd::cache_verified_bundle_segment(&lent, &middle, raw.as_slice()).unwrap_or_else(|e| panic!("cache middle page: {e:?}"));
        // Deliberately inject corrupt storage under the genuine cold key.
        profile_cmd::cache_verified_bundle_segment(&lent, &prefix.entries[5], b"corrupt").unwrap_or_else(|e| panic!("inject corruption: {e:?}"));
        lent.commit().unwrap_or_else(|e| panic!("commit fixture: {e:?}"));
        let mut transport = HttpStreamTransport::new(&clock, heap);
        BrandedAlloc::scope(heap.alloc(), |alloc| {
            let mut launched = false;
            let result = run_bzex01_streaming_package(
                &cx, &fs, "/", &profile, &lent, &url, Some(&bundle.as_slice()[..start]),
                SAMPLE_TARGET, &[], &mut transport, alloc,
                |image, session| {
                    launched = true;
                    assert_eq!(image, b"abcdef");
                    assert_eq!(session.report().segments_completed, 5);
                    assert_eq!(session.report().fast_path_hits, 1);
                    assert_eq!(session.report().bytes_downloaded, u64::try_from(left - start + end - right).unwrap_or_else(|e| panic!("span bytes: {e:?}")));
                    bstd::test::assert_err(session.fault_fill_cold_segment(5));
                    assert!(session.cold_profile.is_none());
                    assert!(session.fault_fill_cold_segment(6).unwrap_or_else(|e| panic!("first cold miss: {e:?}")));
                    // The first miss captured an empty profile. A second lookup
                    // would try to decode this deliberately invalid replacement.
                    profile.publish_synced(&cx, &Path::new("profile.bzex01").unwrap_or_else(|e| panic!("path: {e:?}")), Content::bytes(b"invalid"))
                        .unwrap_or_else(|e| panic!("replace profile: {e:?}"));
                    assert!(session.fault_fill_cold_segment(7).unwrap_or_else(|e| panic!("second miss must reuse profile snapshot: {e:?}")));
                    bstd::test::assert_err(session.complete_cold_prefetch());
                    Ok(Status(2))
                },
            );
            assert!(launched);
            assert!(result.unwrap_or_else(|e| panic!("prefetch cannot mask the child's status: {e:?}")).0 == Status(2));
        });
        server.join().unwrap_or_else(|e| panic!("only merged startup and cold requests: {e:?}"));

        // The server has exited and the installation profile is invalid. A
        // complete CAS hit must still launch, while corrupt cold bytes must
        // fail before the offline child can have any side effects.
        transport.offline = true;
        BrandedAlloc::scope(heap.alloc(), |alloc| {
            let result = run_bzex01_streaming_package(
                &cx, &fs, "/", &profile, &lent, &url, Some(&bundle.as_slice()[..start]),
                SAMPLE_TARGET, &[], &mut transport, alloc,
                |_, _| -> Result<(), CliError> { panic!("corrupt offline bundle launched") },
            );
            bstd::test::assert_err(result);
            pack_startup_store_bundle(
                StoreBundleMeta { namespace, toolchain: "stable", target: SAMPLE_TARGET, cfg: "default" },
                &[&page(0, b"a"), &cold(10)], 1, &mut bundle, heap.alloc(),
            ).unwrap_or_else(|e| panic!("pack cached pages: {e:?}"));
            let cached = parse_bundle_prefix_checked(bundle.as_slice(), None, StoreBundleLimits::DEFAULT, heap.alloc())
                .unwrap_or_else(|e| panic!("cached prefix: {e:?}"));
            let length = usize::try_from(cached.dir_end).unwrap_or_else(|e| panic!("cached directory length: {e:?}"));
            let (_, report) = run_bzex01_streaming_package(
                &cx, &fs, "/", &profile, &lent, &url, Some(&bundle.as_slice()[..length]),
                SAMPLE_TARGET, &[], &mut transport, alloc,
                |image, _| {
                    assert_eq!(image, b"a");
                    Ok(())
                },
            ).unwrap_or_else(|e| panic!("offline launch from verified cached extents: {e:?}"));
            assert_eq!(report.bytes_downloaded, 0);
            assert_eq!(report.fast_path_hits, 2);
        });
    }

    #[cfg(feature = "fetch")]
    #[test]
    fn live_loopback_http_e2e_bzbt01_and_bzst01_p2p_resolve_stream_verify_cache_and_launch() {
        let host_target = host_target_triple();
        let pid = std::process::id();
        let mut root_dir_str = FixedString::<256>::new();
        let _ = root_dir_str
            .str("/tmp/blaze-e2e-prebuilt-")
            .int(pid);
        let root_path = std::path::PathBuf::from(root_dir_str.as_str());
        let _ = std::fs::remove_dir_all(&root_path);
        let bundle_dir_boot = root_path.join("bundle-boot");
        let bundle_dir_swarm = root_path.join("bundle-swarm");
        let home_dir = root_path.join("home");
        std::fs::create_dir_all(&bundle_dir_boot).unwrap_or_else(|e| panic!("create bundle-boot dir: {e:?}"));
        std::fs::create_dir_all(&bundle_dir_swarm).unwrap_or_else(|e| panic!("create bundle-swarm dir: {e:?}"));
        std::fs::create_dir_all(&home_dir).unwrap_or_else(|e| panic!("create home dir: {e:?}"));

        // Build a real multi-chunk (> 130 KiB -> 3 x 64 KiB chunks) POSIX shell executable so
        // `emit_stream_bundle_to_dir` produces 2 StartupSpine + 1 background chunk AND the OS can
        // actually execute the reassembled verified binary!
        let mut exe_payload = std::vec::Vec::with_capacity(140_000);
        exe_payload.extend_from_slice(b"#!/bin/sh\nexit 0\n");
        let pad_line = b"# blaze-e2e-stream-exec-padding-0123456789abcdef0123456789abcdef\n";
        while exe_payload.len() < 135_000 {
            exe_payload.extend_from_slice(pad_line);
        }

        let io = bstd::test::native(root_path.as_path()).unwrap_or_else(|e| panic!("native io: {e:?}"));
        let cx = io
            .cx(Duration::from_secs(60), bstd::mem::TASK_FRAME)
            .unwrap_or_else(|e| panic!("native cx: {e:?}"));
        let fs = io.need_fs().unwrap_or_else(|e| panic!("native fs: {e:?}"));
        let host = io.need_host().unwrap_or_else(|e| panic!("native host: {e:?}"));
        let clock = io.need_clock().unwrap_or_else(|e| panic!("native clock: {e:?}"));
        let net = io.need_net().unwrap_or_else(|e| panic!("native net: {e:?}"));
        let err = io.need_err().unwrap_or_else(|e| panic!("native err: {e:?}"));
        let frame = Frame::new(bstd::mem::Tag::Other).unwrap_or_else(|e| panic!("e2e frame: {e:?}"));
        let heap = blaze_own::testing::heap();

        let emitted_boot = emit_stream_bundle_to_dir(
            &cx,
            &fs,
            bundle_dir_boot.to_str().unwrap_or_else(|| panic!("utf8 boot dir")),
            "live-boot",
            "live-boot",
            host_target,
            exe_payload.as_slice(),
            &[],
            &frame,
        )
            .unwrap_or_else(|_e| panic!("emit BZST01/BZBT01 bundle for boot scenario"));
        assert!(emitted_boot.chunk_count >= 3, "expected >=3 chunks for multi-chunk E2E");

        let emitted_swarm = emit_stream_bundle_to_dir(
            &cx,
            &fs,
            bundle_dir_swarm.to_str().unwrap_or_else(|| panic!("utf8 swarm dir")),
            "live-swarm",
            "live-swarm",
            host_target,
            exe_payload.as_slice(),
            &[],
            &frame,
        )
            .unwrap_or_else(|_e| panic!("emit BZST01/BZBT01 bundle for swarm scenario"));
        assert!(emitted_swarm.chunk_count >= 3);

        // Read emitted bundle artifacts from disk to serve over real loopback HTTP.
        let mut boot_file_name = FixedString::<224>::new();
        let _ = boot_file_name.str("live-boot/").str(host_target).str(".bzst01.boot");
        let boot_bytes =
            std::fs::read(bundle_dir_boot.join(boot_file_name.as_str())).unwrap_or_else(|e| panic!("read .bzst01.boot: {e:?}"));

        let mut swarm_hdr_name = FixedString::<224>::new();
        let _ = swarm_hdr_name.str("live-swarm/").str(host_target).str(".bzst01.hdr");
        let mut swarm_bin_name = FixedString::<224>::new();
        let _ = swarm_bin_name.str("live-swarm/").str(host_target).str(".bzst01.bin");
        let swarm_hdr_bytes =
            std::fs::read(bundle_dir_swarm.join(swarm_hdr_name.as_str())).unwrap_or_else(|e| panic!("read .bzst01.hdr: {e:?}"));
        let swarm_bin_bytes =
            std::fs::read(bundle_dir_swarm.join(swarm_bin_name.as_str())).unwrap_or_else(|e| panic!("read .bzst01.bin: {e:?}"));

        let listener = TcpListener::bind("127.0.0.1:0").unwrap_or_else(|e| panic!("bind 127.0.0.1:0: {e:?}"));
        let port = listener.local_addr().unwrap_or_else(|e| panic!("local addr: {e:?}")).port();
        let mut origin_url = FixedString::<64>::new();
        let _ = origin_url.str("http://127.0.0.1:").int(port);

        let make_envelope = |repo: &str,
                             bin: &str,
                             mode: PrebuiltStreamMode,
                             boot_url: &str,
                             hdr_url: &str,
                             pay_url: &str,
                             attested_bytes: &[u8],
                             tamper: bool|
         -> std::vec::Vec<u8> {
            let mut wf = FixedString::<256>::new();
            let _ = wf.str(repo).str("/.github/workflows/release.yml@refs/tags/v1.0.0");
            let hashed = Hashed::of(Algo::Sha256, attested_bytes);
            let blake3 = hashed.blake3;
            let mut sha256 = [0u8; 32];
            sha256.copy_from_slice(hashed.digest.bytes());
            let predicate = compute_slsa_predicate_digest(
                repo,
                SAMPLE_SHA,
                wf.as_str(),
                host_target,
                ArtifactKind::StandaloneAot,
                &blake3,
            );
            let mut bin_entry_path = FixedString::<128>::new();
            let _ = bin_entry_path.str("bin/").str(bin);
            let e0 = MinimalEntry::try_new(
                bin_entry_path.as_str(),
                EntryKind::Executable,
                u64::try_from(exe_payload.len()).unwrap_or(0),
                blake3,
            )
                .unwrap_or_else(|_e| panic!("e0"));
            let e1 = MinimalEntry::try_new("manifest.json", EntryKind::RegularFile, 128, blake3)
                .unwrap_or_else(|_e| panic!("e1"));
            let e2 = MinimalEntry::try_new("SHA256SUMS", EntryKind::RegularFile, 64, blake3)
                .unwrap_or_else(|_e| panic!("e2"));
            let manifest = AttestedBuildManifest::try_new(
                AttestedManifestInput {
                    repo,
                    commit_sha: SAMPLE_SHA,
                    workflow_ref: wf.as_str(),
                    target_triple: host_target,
                    blaze_version: "0.2-dev",
                    package: bin,
                    bin,
                    artifact_kind: ArtifactKind::StandaloneAot,
                    bundle_blake3: blake3,
                    slsa_predicate_digest: predicate,
                },
                &[e0, e1, e2],
            )
                .unwrap_or_else(|_e| panic!("manifest"));
            let attestation = OidcSlsaAttestation::try_new(OidcSlsaInput {
                oidc_issuer: GITHUB_OIDC_ISSUER,
                predicate_type: SLSA_PROVENANCE_PREDICATE_V1,
                repo,
                commit_sha: SAMPLE_SHA,
                workflow_ref: wf.as_str(),
                target_triple: host_target,
                subject_sha256: sha256,
                subject_blake3: blake3,
                slsa_predicate_digest: predicate,
            })
                .unwrap_or_else(|_e| panic!("attestation"));
            let mut wire_payload = attested_bytes.to_vec();
            if tamper && !wire_payload.is_empty() {
                wire_payload[0] ^= 0x01;
            }
            let hdr = PrebuiltEnvelopeHeader {
                manifest,
                attestation,
                stream_mode: mode,
                boot_stream_url: copy_fixed_url(boot_url).unwrap_or_else(|_e| panic!("boot url")),
                header_url: copy_fixed_url(hdr_url).unwrap_or_else(|_e| panic!("hdr url")),
                payload_url: copy_fixed_url(pay_url).unwrap_or_else(|_e| panic!("pay url")),
                monorepo_index_url: FixedString::new(),
            };
            let erased = blaze_own::Erased::new(&frame);
            let alloc = erased.handle();
            let encoded = with alloc = alloc {
                encode_prebuilt_envelope(&hdr, wire_payload.as_slice()).unwrap_or_else(|_e| panic!("encode bzpa"))
            };
            encoded.0.as_slice().to_vec()
        };

        let boot_stream_url = format_boot_stream_url(
            origin_url.as_str(),
            "indexable-inc/live-boot",
            "live-boot",
            host_target,
        )
            .unwrap_or_else(|_e| panic!("boot stream url"));
        let mut swarm_hdr_url = FixedString::<MAX_URL_BYTES>::new();
        let _ = swarm_hdr_url.str(origin_url.as_str()).str("/bundle/").str(swarm_hdr_name.as_str());
        let mut swarm_bin_url = FixedString::<MAX_URL_BYTES>::new();
        let _ = swarm_bin_url.str(origin_url.as_str()).str("/bundle/").str(swarm_bin_name.as_str());

        // Scenario A: BZBT01 envelope carries small attested descriptor bytes while `boot_stream_url`
        // points at the live loopback HTTP `.bzst01.boot` endpoint so `BootStreamSession` fetches
        // it live over HTTP!
        let boot_env_bytes = make_envelope(
            "indexable-inc/live-boot",
            "live-boot",
            PrebuiltStreamMode::BootStreamBzbt01,
            boot_stream_url.as_str(),
            "",
            boot_stream_url.as_str(),
            &blaze_ids::b3::hash(boot_bytes.as_slice()),
            false,
        );
        // Scenario B: BZST01 envelope points at live loopback `.bzst01.hdr` + `.bzst01.bin` + P2P
        // `/v1/chunk/<64-hex>` served by the loopback peer!
        let swarm_env_bytes = make_envelope(
            "indexable-inc/live-swarm",
            "live-swarm",
            PrebuiltStreamMode::StreamBundleBzst01,
            "",
            swarm_hdr_url.as_str(),
            swarm_bin_url.as_str(),
            swarm_hdr_bytes.as_slice(),
            false,
        );
        // Scenario C: 1-bit tampered BZPA01 envelope -> MUST abort with SecurityRefusal!
        let tamper_env_bytes = make_envelope(
            "indexable-inc/live-tamper",
            "live-tamper",
            PrebuiltStreamMode::StandaloneBinary,
            "",
            "",
            "",
            b"tampered-attested-payload",
            true,
        );

        let mut boot_att_path = FixedString::<256>::new();
        let _ = boot_att_path
            .str("/v1/artifacts/indexable-inc/live-boot/")
            .str(SAMPLE_SHA)
            .str("/")
            .str(host_target)
            .str("/live-boot/attestation.bzpa");
        let mut swarm_att_path = FixedString::<256>::new();
        let _ = swarm_att_path
            .str("/v1/artifacts/indexable-inc/live-swarm/")
            .str(SAMPLE_SHA)
            .str("/")
            .str(host_target)
            .str("/live-swarm/attestation.bzpa");
        let mut tamper_att_path = FixedString::<256>::new();
        let _ = tamper_att_path
            .str("/v1/artifacts/indexable-inc/live-tamper/")
            .str(SAMPLE_SHA)
            .str("/")
            .str(host_target)
            .str("/live-tamper/attestation.bzpa");
        let mut boot_stream_path = FixedString::<256>::new();
        let _ = boot_stream_path.str("/v1/stream/indexable-inc/live-boot/").str(boot_file_name.as_str());
        let mut swarm_hdr_path = FixedString::<256>::new();
        let _ = swarm_hdr_path.str("/bundle/").str(swarm_hdr_name.as_str());
        let mut swarm_bin_path = FixedString::<256>::new();
        let _ = swarm_bin_path.str("/bundle/").str(swarm_bin_name.as_str());

        let stop = Arc::new(AtomicBool::new(false));
        let att_hits = Arc::new(AtomicUsize::new(0));
        let boot_hits = Arc::new(AtomicUsize::new(0));
        let peer_chunk_hits = Arc::new(AtomicUsize::new(0));

        let stop_srv = Arc::clone(&stop);
        let att_hits_srv = Arc::clone(&att_hits);
        let boot_hits_srv = Arc::clone(&boot_hits);
        let peer_chunk_hits_srv = Arc::clone(&peer_chunk_hits);
        let chunks_dir_swarm = bundle_dir_swarm.join("chunks");

        let server_thread = std::thread::spawn(move || {
            for stream_res in listener.incoming() {
                if stop_srv.load(Ordering::Acquire) {
                    break;
                }
                let Ok(mut stream) = stream_res else { break };
                let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
                let mut req_buf = [0u8; 4096];
                let Ok(n) = stream.read(&mut req_buf) else { continue };
                if n == 0 {
                    continue;
                }
                let Ok(head) = core::str::from_utf8(&req_buf[..n]) else { continue };
                let Some(path) = head.lines().next().and_then(|l| l.split(' ').nth(1)) else {
                    continue;
                };
                let range_hdr = head.lines().find_map(|l| {
                    let (k, v) = l.split_once(':')?;
                    if k.eq_ignore_ascii_case("range") { Some(v.trim()) } else { None }
                });

                let mut send_reply = |status_line: &str, body: &[u8], extra_hdr: Option<&str>| {
                    let mut hdr_str = FixedString::<256>::new();
                    let _ = hdr_str
                        .str("HTTP/1.1 ")
                        .str(status_line)
                        .str("\r\nContent-Length: ")
                        .int(body.len())
                        .str("\r\nConnection: close\r\n");
                    if let Some(ex) = extra_hdr {
                        let _ = hdr_str.str(ex).str("\r\n");
                    }
                    let _ = hdr_str.str("\r\n");
                    let _ = stream.write_all(hdr_str.as_bytes());
                    let _ = stream.write_all(body);
                    let _ = stream.flush();
                };

                if path == boot_att_path.as_str() {
                    att_hits_srv.fetch_add(1, Ordering::Relaxed);
                    send_reply("200 OK", boot_env_bytes.as_slice(), None);
                } else if path == swarm_att_path.as_str() {
                    att_hits_srv.fetch_add(1, Ordering::Relaxed);
                    send_reply("200 OK", swarm_env_bytes.as_slice(), None);
                } else if path == tamper_att_path.as_str() {
                    att_hits_srv.fetch_add(1, Ordering::Relaxed);
                    send_reply("200 OK", tamper_env_bytes.as_slice(), None);
                } else if path == boot_stream_path.as_str() {
                    boot_hits_srv.fetch_add(1, Ordering::Relaxed);
                    send_reply("200 OK", boot_bytes.as_slice(), None);
                } else if path == swarm_hdr_path.as_str() {
                    send_reply("200 OK", swarm_hdr_bytes.as_slice(), None);
                } else if path == swarm_bin_path.as_str() {
                    if let Some(r) = range_hdr.and_then(|v| v.strip_prefix("bytes="))
                        && let Some((a, b)) = r.split_once('-')
                        && let (Ok(first), Ok(last)) = (a.parse::<usize>(), b.parse::<usize>())
                        && first < swarm_bin_bytes.len()
                    {
                        let end = last.saturating_add(1).min(swarm_bin_bytes.len());
                        let slice = &swarm_bin_bytes[first..end];
                        let mut cr = FixedString::<128>::new();
                        let _ = cr
                            .str("Content-Range: bytes ")
                            .int(first)
                            .str("-")
                            .int(end.saturating_sub(1))
                            .str("/")
                            .int(swarm_bin_bytes.len());
                        send_reply("206 Partial Content", slice, Some(cr.as_str()));
                    } else {
                        send_reply("200 OK", swarm_bin_bytes.as_slice(), None);
                    }
                } else if let Some(hex) = path.strip_prefix("/v1/chunk/") {
                    peer_chunk_hits_srv.fetch_add(1, Ordering::Relaxed);
                    let mut fname = FixedString::<96>::new();
                    let _ = fname.str(hex).str(".blzchk");
                    match std::fs::read(chunks_dir_swarm.join(fname.as_str())) {
                        Ok(chunk_data) => send_reply("200 OK", chunk_data.as_slice(), None),
                        Err(_) => send_reply("404 Not Found", &[], None),
                    }
                } else {
                    send_reply("404 Not Found", &[], None);
                }
            }
        });

        let home_str = home_dir.to_str().unwrap_or_else(|| panic!("utf8 home"));
        let home = crate::store::Home::of(&cx, &fs, Some(crate::store::HomeRoot::UserHome(home_str))).unwrap_or_else(|_e| panic!("open e2e home"));
        let lent = home.open_store(&blaze_cas::plain::Settings::default(), crate::store::Facts { boot: Some(1), nonce: 777 }, heap.alloc())
            .unwrap_or_else(|_e| panic!("open e2e store"));
        let mut chunk_store = LocalCasChunkStore::new(&lent);
        let mut transport = HttpStreamTransport::new(&clock, heap);
        let mut flags = crate::Flags::empty();
        flags.quiet = true;

        // --- Scenario A: Live loopback HTTP BZBT01 -> BootStreamSession -> LocalCasChunkStore -> real OS launch! ---
        let mut boot_spec_arg = FixedString::<160>::new();
        let _ = boot_spec_arg.str("github:indexable-inc/live-boot@").str(SAMPLE_SHA);
        let fetching = core::cell::Cell::new(false);
        let decision_a = resolve_for_run(
            &cx,
            &|| fetching.set(true),
            Some(boot_spec_arg.as_str()),
            None,
            None,
            None,
            PrebuiltPolicy::PreferPrebuilt,
            false,
            false,
            Some(&net),
            Some(origin_url.as_str()),
            None,
            &mut transport,
            Some(&mut chunk_store),
            &frame,
        )
            .unwrap_or_else(|_e| panic!("live loopback resolve_for_run (BZBT01) must succeed"));

        let LivePrebuiltDecision::RunVerifiedPrebuilt { source: src_a, artifact: art_a, plan: plan_a } = decision_a else {
            panic!("expected RunVerifiedPrebuilt for Scenario A");
        };
        assert!(src_a == PrebuiltSource::IxEdgeR2);
        assert!(fetching.replace(false), "a cold probe should signal network activity");
        assert_eq!(att_hits.load(Ordering::Relaxed), 1);

        let (status_a, report_a) = execute_verified_prebuilt(
            &cx,
            &fs,
            None,
            &host,
            &err,
            Some(crate::store::HomeRoot::UserHome(home_str)),
            &flags,
            &blaze_screen::Unwatched,
            &art_a,
            &plan_a,
            &[],
            &mut transport,
            &mut chunk_store,
            &frame,
        )
            .unwrap_or_else(|_e| panic!("live execute_verified_prebuilt (BZBT01) must succeed"));
        assert!(status_a == Status::OK);
        assert_eq!(boot_hits.load(Ordering::Relaxed), 1);
        assert_eq!(report_a.chunks_verified, emitted_boot.chunk_count);
        assert_eq!(report_a.total_binary_bytes, u64::try_from(exe_payload.len()).unwrap_or(0));

        // Offline execution needs both the envelope and its detached boot stream.
        let decision_a2 = resolve_for_run(
            &cx,
            &|| fetching.set(true),
            Some(boot_spec_arg.as_str()),
            None,
            None,
            None,
            PrebuiltPolicy::PreferPrebuilt,
            true,
            false,
            Some(&net),
            Some(origin_url.as_str()),
            None,
            &mut transport,
            Some(&mut chunk_store),
            &frame,
        )
            .unwrap_or_else(|_e| panic!("2nd resolve_for_run must hit LocalCas"));
        let LivePrebuiltDecision::RunVerifiedPrebuilt {
            source: src_a2, artifact: art_a2, plan: plan_a2,
        } = decision_a2 else {
            panic!("expected RunVerifiedPrebuilt on 2nd run");
        };
        assert!(src_a2 == PrebuiltSource::LocalCas);
        assert!(!fetching.get(), "a local hit must not start the fetching line");
        BrandedAlloc::scope(heap.alloc(), |alloc| {
            let mut binary = with alloc = heap.alloc() { Scratch::new() };
            let (bytes, _) = stream_and_verify_prebuilt_payload(
                &art_a2, &plan_a2, &[], &mut transport, &mut chunk_store, &mut binary, alloc,
            )
                .unwrap_or_else(|_e| panic!("offline BZBT01 replay"));
            assert!(bytes == exe_payload.as_slice());
        });
        assert_eq!(boot_hits.load(Ordering::Relaxed), 1);
        assert_eq!(att_hits.load(Ordering::Relaxed), 1, "2nd run must hit LocalCas with 0 HTTP attestation requests");

        let refreshed = resolve_for_run(
            &cx, &|| fetching.set(true), Some(boot_spec_arg.as_str()), None, None, None,
            PrebuiltPolicy::PreferPrebuilt, false, true, Some(&net),
            Some(origin_url.as_str()), None, &mut transport, Some(&mut chunk_store),
            &frame,
        )
            .unwrap_or_else(|_e| panic!("refresh must revalidate the remote envelope"));
        assert!(matches!(refreshed, LivePrebuiltDecision::RunVerifiedPrebuilt {
            source: PrebuiltSource::IxEdgeR2, ..
        }));
        assert!(fetching.get(), "refresh should signal network activity");
        assert_eq!(att_hits.load(Ordering::Relaxed), 2);

        // --- Scenario B: Live loopback HTTP BZST01 + `--peer` P2P swarm -> StreamExecDriver -> real OS launch! ---
        let mut swarm_spec_arg = FixedString::<160>::new();
        let _ = swarm_spec_arg.str("github:indexable-inc/live-swarm@").str(SAMPLE_SHA);
        let decision_b = resolve_for_run(
            &cx,
            &|| {},
            Some(swarm_spec_arg.as_str()),
            None,
            None,
            None,
            PrebuiltPolicy::PreferPrebuilt,
            false,
            false,
            Some(&net),
            Some(origin_url.as_str()),
            None,
            &mut transport,
            Some(&mut chunk_store),
            &frame,
        )
            .unwrap_or_else(|_e| panic!("live loopback resolve_for_run (BZST01 + P2P) must succeed"));
        let LivePrebuiltDecision::RunVerifiedPrebuilt { source: src_b, artifact: art_b, plan: plan_b } = decision_b else {
            panic!("expected RunVerifiedPrebuilt for Scenario B");
        };
        assert!(src_b == PrebuiltSource::IxEdgeR2);

        let erased_p = blaze_own::Erased::new(&frame);
        let peers_vec = with alloc = erased_p.handle() {
            collect_configured_peers(&[origin_url.as_str()], None).unwrap_or_else(|_e| panic!("parse loopback peer"))
        };
        assert_eq!(peers_vec.len(), 1);
        assert!(peers_vec.as_slice()[0].is_lan);

        // Use a fresh store for Scenario B so chunks MUST stream over the live P2P loopback peer!
        let home_dir_b = root_path.join("home-swarm");
        std::fs::create_dir_all(&home_dir_b).unwrap_or_else(|e| panic!("create home-swarm: {e:?}"));
        let home_b_str = home_dir_b.to_str().unwrap_or_else(|| panic!("utf8 home-swarm"));
        let home_b = crate::store::Home::of(&cx, &fs, Some(crate::store::HomeRoot::UserHome(home_b_str))).unwrap_or_else(|_e| panic!("open home-swarm"));
        let lent_b = home_b.open_store(&blaze_cas::plain::Settings::default(), crate::store::Facts { boot: Some(1), nonce: 778 }, heap.alloc())
            .unwrap_or_else(|_e| panic!("open store-swarm"));
        let mut chunk_store_b = LocalCasChunkStore::new(&lent_b);

        let (status_b, report_b) = execute_verified_prebuilt(
            &cx,
            &fs,
            None,
            &host,
            &err,
            Some(crate::store::HomeRoot::UserHome(home_b_str)),
            &flags,
            &blaze_screen::Unwatched,
            &art_b,
            &plan_b,
            peers_vec.as_slice(),
            &mut transport,
            &mut chunk_store_b,
            &frame,
        )
            .unwrap_or_else(|_e| panic!("live execute_verified_prebuilt (BZST01 + P2P peer) must succeed"));
        assert!(status_b == Status::OK);
        assert_eq!(report_b.chunks_verified, emitted_swarm.chunk_count);
        assert_eq!(report_b.peer_count, 1);
        assert!(peer_chunk_hits.load(Ordering::Relaxed) >= 1, "P2P loopback peer must serve chunks");

        // --- Scenario C: Tampered attestation over live loopback HTTP MUST abort with SecurityRefusal! ---
        let mut tamper_spec_arg = FixedString::<160>::new();
        let _ = tamper_spec_arg.str("github:indexable-inc/live-tamper@").str(SAMPLE_SHA);
        let Err(err_c) = resolve_for_run(
            &cx,
            &|| {},
            Some(tamper_spec_arg.as_str()),
            None,
            None,
            None,
            PrebuiltPolicy::PreferPrebuilt,
            false,
            false,
            Some(&net),
            Some(origin_url.as_str()),
            None,
            &mut transport,
            Some(&mut chunk_store),
            &frame,
        ) else {
            panic!("tampered loopback attestation MUST abort with SecurityRefusal");
        };
        assert!(matches!(&err_c, CliError::Prebuilt(msg) if msg.as_str().contains("SECURITY REFUSAL")),
            "expected SECURITY REFUSAL, got {err_c}");
        bstd::error::ignored(err_c, crate::Ignore::AssertedFailure);

        // Clean shutdown of loopback server & temp directories.
        stop.store(true, Ordering::Release);
        let mut wake_addr = FixedString::<64>::new();
        let _ = wake_addr.str("127.0.0.1:").int(port);
        let _ = TcpStream::connect(wake_addr.as_str());
        let _ = server_thread.join();
        drop(chunk_store);
        drop(lent);
        drop(chunk_store_b);
        drop(lent_b);
        let _ = std::fs::remove_dir_all(&root_path);
    }
}
