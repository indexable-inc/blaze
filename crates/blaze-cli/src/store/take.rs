//! A fresh home takes a published set whole, once (D138; docs/plan/design/published.md).
//!
//! WHY HERE, BEFORE THE FIRST PHASE. The engine's pool workers read the store through a
//! `Snapshot` (local segments only, lock-free), which never fetches. So a set named by
//! `--origin` is taken on the coordinator's thread before the first phase is planned
//! ([`before_first_phase`], one line in engine_check.rs), and every record of it is then a local
//! hit for every worker, as if this home had made it.
//!
//! WHEN. A take runs when an origin is named and the home's `tool.<toolchain>` root is absent or
//! older than the set's generation. What the home holds of the set (store/published.rs `Seen`):
//! the generation it took (its rollback floor) and when the head was last asked, by the
//! command's handed wall clock (rule 75).
//!
//! THE FRESHNESS WINDOW ([`FRESH_NS`], ten minutes). The origin's head is asked at most once per
//! window: a command whose home holds the toolchain's root and took the set's generation with its
//! head asked less than a window ago asks the origin NOTHING. Past the window (or with the wall
//! clock stepped back past the last ask) it asks the head once: the same generation takes
//! nothing and starts the window again; a later one takes the set whole. So a second command
//! reads the head at most once, and none within the window.
//!
//! WHAT A TAKE DOES, in this order, each step stopping the command by name on a refusal:
//!
//! 1. On an already-rooted home past the freshness window, the 192-byte head is asked first so
//!    `How::Current` transfers no prefix bytes. On a fresh or unrooted home, `prefix` (the head,
//!    the manifest, every summary) is fetched directly in 1 RTT and its leading `HEAD_LEN` bytes
//!    checked as the head: signed over the set's id by a key trusted for the origin (blaze-remote
//!    trust.rs `trusted_for`), at a generation no lower than the home's floor (a rollback). Its
//!    signature is verified ONCE (rule 74), its manifest against the head's digest, and its
//!    summaries against the rows.
//! 2. Each wave of up to [`SEGMENT_IN_FLIGHT`] segments the manifest names: optionally accelerated
//!    by a LAN `blaze peer` (`HAVE_SEGZ` UDP probe + concurrent keep-alive `GET /v1/segz/<blake3>`
//!    with full BLAKE3 verification before accepting any bytes), with any remaining wave segments
//!    fetched concurrently via `Origin::read_batch`. Every segment's bytes are checked ONCE
//!    against the digest its row names (streaming BLAKE3 via `decode_wire_segment_verified`, the
//!    chain up to the signed head), and each record is put as this home's own `LOCAL` record under
//!    its own tag; a record already held with equal bytes is counted "already here". Commits are
//!    coalesced to at most one per intermediate wave, and the final wave rides step 3's single
//!    atomic commit.
//! 3. The toolchain's root names every record taken, then the floor (the generation, the ask's
//!    time); then the one commit that makes both durable. The root is named LAST: a crash
//!    anywhere before leaves no root, never half of one.
//!
//! A set that cannot be taken (an unreachable folder or host, a refused head, a segment that is
//! not its row's) stops the command by name: nothing is made in its place (rule 3). With no
//! `--origin` nothing here runs and nothing is read.

use core::fmt;
use core::net::{IpAddr, Ipv4Addr, SocketAddr};
use core::num::NonZeroUsize;
use crate::guarded::Scratch;
use core::time::Duration;

use blaze_cas::Key as CasKey;
#[cfg(test)]
use blaze_cas::plain::{ENTRY, Entry, HEADER};
use blaze_cas::plain::{Lent, LentError};
use blaze_core::Driver;
use blaze_drive::Key;
use blaze_engine::pages as engine_pages;
use blaze_ids::ContentId;
use blaze_keyed::kind::{Kind as _, ReservedTag, TestIndex, TestPostings, TestRun};
use blaze_keyed::store::{Put, StoreError};
use blaze_own::{Share, SharedAlloc};
use blaze_remote::PublicKey;
use blaze_remote::pack::{PackAction, PackFetchError, PackFetchLimits, PackFetchMachine, PackFetchPlan, PackFetchStats, PackPoll, VerifiedPackIndex};
use blaze_remote::published::set::{SetCheck, SetName, SetNameError};
use blaze_remote::read::form::{HEAD_DOMAIN, HEAD_LEN, HEAD_SIGNED, PACK_INDEX_MOST, PREFIX_MOST, decode_prefix};
use blaze_remote::read::{BatchOutcome, BatchRead, Head, HeadCheck, Namespace, Object, Origin, OriginError, Refused, SignatureWhy, Unfetched};
use blaze_remote::trust::Ledger;
#[cfg(test)]
use blaze_remote::wire_segment::decode_wire_segment;
use blaze_remote::wire_segment::{VerifiedWireSegment, WireSegmentError, decode_wire_segment_verified};
use blaze_run::guarded::GuardedVec;
use blaze_run::head as test_head;
use blaze_run::postings as test_postings;
use blaze_run::result as test_result;
use blaze_toolchain::ToolchainId;
use bstd::clock::Clock;
use bstd::cx::Cx;
use bstd::mem::TASK_FRAME;
use bstd::out::Out;
use bstd::par::{self, Grain};
use bstd::sync::chan;

use super::plain_place::{PlaceError, PlainPlace, StoreAlloc};
use super::published::{self, PublishedError};
use super::roots::{self, RootError, RootName};
use super::singleflight::{SingleflightConfig, SingleflightError, SingleflightOutcome, run_singleflight_dir};

/// Why store/take.rs drops an error on purpose ([`bstd::error::ignored`]): one variant per reason.
#[derive(Clone, Copy)]
enum Ignore {
    /// A later store error after the callback already recorded the first failure.
    AfterFirstStoreError,
    /// A secondary task or scope error observed while tearing down the overlapped verify pipeline
    /// after an earlier `TakeError` was already recorded and will be returned.
    PipelineTeardown,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::AfterFirstStoreError => "after-first-store-error: the first store refusal from this callback is returned",
            Ignore::PipelineTeardown => "pipeline-teardown: secondary task/scope failure while draining overlapped verify pipeline after an earlier TakeError was recorded",
        }
    }
}

fn keep_first_store_error(slot: &mut Option<TakeError>, err: TakeError) {
    if slot.is_none() {
        slot.get_or_insert(err);
    } else {
        bstd::error::ignored(err, Ignore::AfterFirstStoreError);
    }
}
use super::{CommandLent, FolderOrigin, Home, HttpOrigin, NamedOrigin, Opened, OriginAt};
use crate::CliError;

/// How long after its head was asked a home's set is current: within it no command asks the
/// origin anything (the module's freshness window).
pub(crate) const FRESH_NS: u64 = 10 * 60 * 1_000_000_000;
/// The most bytes one read asks: under the HTTP origin's body bound (store.rs `ORIGIN_WIRE`).
pub(crate) const READ_CHUNK: usize = 8 << 20;
/// Bounded concurrent `BZS1` segment downloads & parallel decodes per wave (rule 18; matches `ORIGIN_IN_FLIGHT`).
pub(crate) const SEGMENT_IN_FLIGHT: usize = 16;
/// Bounded concurrent `BZPK` v1 pack index fetches per batch (rule 18; matches `ORIGIN_IN_FLIGHT`).
const PACK_INDEX_IN_FLIGHT: usize = SEGMENT_IN_FLIGHT;
/// Initial ranged read size per `BZPK` v1 pack index in a parallel batch (`16 * 256 KiB = 4 MiB` peak).
/// Covers typical pack indices in one batched RTT; larger pack indices finish in one batched continuation read.
const PACK_INDEX_INITIAL_READ: usize = 256 << 10;
/// Maximum continuation batch rounds for pack indices larger than [`PACK_INDEX_INITIAL_READ`] (rule 18).
const PACK_INDEX_CONT_ROUNDS_MOST: usize = 4;
/// Bounded in-flight waves between fetch, BLAKE3 verify, and store put in [`take_counted`] (rule 18).
const PIPELINE_IN_FLIGHT: usize = 2;
/// Bounded UDP discovery window for LAN `blaze peer` `HAVE_SEGZ` probes (rule 18).
const LAN_SEGZ_PROBE_WAIT: Duration = Duration::from_millis(20);
/// Maximum concurrent keep-alive TCP workers fetching `BZS1` segments from one LAN peer (rule 18).
const LAN_SEGZ_WORKERS_MOST: usize = 4;
/// Default LAN multicast + broadcast probe targets for `blaze peer` `HAVE_SEGZ` discovery.
const DEFAULT_LAN_TARGETS: [SocketAddr; 2] = [
    SocketAddr::new(IpAddr::V4(blaze_fetch::peer::MULTICAST_GROUP), blaze_fetch::peer::DEFAULT_UDP_PORT),
    SocketAddr::new(IpAddr::V4(Ipv4Addr::BROADCAST), blaze_fetch::peer::DEFAULT_UDP_PORT),
];

/// Explicit LAN `blaze peer` discovery parameters for `BZS1` segment acceleration (rule 75).
#[derive(Clone, Copy)]
pub struct LanSegzPeer<'a> {
    pub net: &'a bstd::net::Net,
    pub targets: &'a [SocketAddr],
    pub wait: Duration,
}
/// Each read's deadline, from its start.
const READ_WAIT_NS: u64 = 30 * 1_000_000_000;
/// A segment taken whole is at most this: a published set cuts its segments at 32 MiB of
/// payloads (store/published.rs `SEGMENT_BYTES`), so twice that leaves room for its index.
pub(crate) const SEGMENT_TAKEN_MOST: u64 = 64 << 20;
/// The records and bytes one take holds at most: past either the set is refused by name.
pub(crate) const RECORDS_TAKEN_MOST: u64 = 1 << 22;
pub(crate) const BYTES_TAKEN_MOST: u64 = 8 << 30;

/// Root name under which a fetched `WorkspaceBase` published set is kept alive in `Lent`:
/// `wsbs.` followed by the 64 lowercase hex digits of its set id (69 bytes, ASCII by construction).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WorkspaceBaseRoot([u8; 69]);

#[cfg_attr(not(test), allow(dead_code, reason = "Phase-2 remote WorkspaceBase root helper wired in Phase 3"))]
impl WorkspaceBaseRoot {
    pub fn of(set: &ContentId) -> WorkspaceBaseRoot {
        let hex = published::Hex64::from_id(set);
        let mut out = [0u8; 69];
        out[..5].copy_from_slice(b"wsbs.");
        out[5..].copy_from_slice(hex.as_str().as_bytes());
        WorkspaceBaseRoot(out)
    }

    pub fn as_str(&self) -> &str {
        core::str::from_utf8(&self.0).unwrap_or("")
    }
}

/// What one command did with its named set: the profile's `published:` line and stderr's.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Taken {
    pub set: ContentId,
    /// The set's generation this home holds after the command.
    pub generation: u64,
    pub how: How,
    /// Records put by this take, and their bytes; records it found already held, equal.
    pub records: u32,
    pub bytes: u64,
    pub already: u32,
    /// The take's time, and of it the time checking segments' digests.
    pub take_ns: u64,
    pub verify_ns: u64,
    /// Reads of the origin: of its head, and of anything.
    pub head_reads: u32,
    pub reads: u32,
    /// What the LAN `blaze peer` did: decided once, at the first wave ([`PeerUse`]).
    pub peer: PeerUse,
}

/// The LAN `blaze peer` of one take, the strategy chosen ONCE (rule 78) and reported on the
/// `published:` line. The peer is an optional accelerator by design (the module's step 2; no
/// decision row in docs/plan/decisions.json names it): the origin is the source of every
/// segment, and the peer only hands over, verified, segments the origin would have sent.
///
/// - Before the first wave the route is stated: no probe at all ([`PeerUse::NotTried`]) for a
///   folder origin, a simulated command or one with no network.
/// - The first wave's `HAVE_SEGZ` probe decides: no answer or a failed probe turns the peer off
///   for the whole run, never asked again; an answer pins that one peer for the run.
/// - While on, each later wave asks the pinned peer which of its segments it holds; a segment it
///   does not hold is the origin's by this decision, not by a retry.
/// - The first failure of the pinned peer (a probe, a connection, a fetch, a segment not its
///   row's, a worker) turns it off ONCE, kept with how many failed in that wave; the origin
///   serves the rest. Nothing reconnects after a failure; a connection the peer itself closed
///   after a served segment (its `Connection: close`, past its keep-alive bound) is opened again
///   and counted.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum PeerUse {
    /// No probe: the origin is a folder, the command is simulated, or it has no network.
    NotTried,
    /// A route to a peer, not yet asked: the set named no segment.
    Unasked,
    /// The first wave's probe had no LAN peer answer within the wait.
    NoneAnswered { wait: Duration },
    /// The first wave's probe failed.
    ProbeFailed(PeerWhy),
    /// The peer at `addr` answered the first wave's probe and served `segments` segments,
    /// opening `reopened` connections it had closed itself; `off` its first failure, if any.
    On { addr: SocketAddr, segments: u32, reopened: u32, off: Option<PeerOff> },
}

/// The pinned peer's first failure, which turned it off for the rest of the run.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct PeerOff {
    pub step: PeerStep,
    /// The segment asked for; none for a probe or a worker.
    pub segment: Option<ContentId>,
    pub why: PeerWhy,
    /// The peer's failures in the wave it turned off in (each worker stops at its first).
    pub failures: u32,
}

/// Which call of the peer failed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum PeerStep {
    Probe,
    Connect,
    Fetch,
    /// A verified segment, but its count, index or namespace is not its row's.
    Row,
    /// A fetching worker task failed (its `TaskError`).
    Worker,
}

/// A [`crate::peer::SegzFetchError`] as the profile keeps it: `Taken` is held by value.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum PeerWhy {
    NotLan(IpAddr),
    EmptyQuery,
    TooManyDigests(usize),
    /// The network call failed (the peer's socket, its deadline).
    Net,
    InvalidHost,
    Http(u16),
    Response(&'static str),
    TooLarge { len: u64, most: u64 },
    /// `BZS1` wire decoding refused the segment.
    Wire,
    Digest { wanted: ContentId, got: ContentId },
    NotPublic,
    NotItsRow,
    WorkerFailed,
}

impl PeerWhy {
    /// The peer's refusal as the wave's plain words: taken by value and matched by variant, so
    /// the error is handled here, never dropped unread by a caller.
    fn of(error: crate::peer::SegzFetchError) -> PeerWhy {
        use crate::peer::SegzFetchError as E;
        match error {
            E::NotLanPeer(ip) => PeerWhy::NotLan(ip),
            E::EmptyQuery => PeerWhy::EmptyQuery,
            E::TooManyDigests(n) => PeerWhy::TooManyDigests(n),
            E::Net(_) => PeerWhy::Net,
            E::InvalidHost => PeerWhy::InvalidHost,
            E::HttpStatus(code) => PeerWhy::Http(code),
            E::BadResponse(what) => PeerWhy::Response(what),
            E::TooLarge { len, most } => PeerWhy::TooLarge { len, most },
            E::Wire(_) => PeerWhy::Wire,
            E::DigestMismatch { wanted, got } => PeerWhy::Digest { wanted, got },
            E::NotPublic(_) => PeerWhy::NotPublic,
        }
    }
}

impl fmt::Display for PeerWhy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PeerWhy::NotLan(ip) => write!(f, "{ip} is not a LAN address"),
            PeerWhy::EmptyQuery => f.write_str("an empty HAVE_SEGZ query"),
            PeerWhy::TooManyDigests(n) => write!(f, "{n} digests, past what one HAVE_SEGZ asks"),
            PeerWhy::Net => f.write_str("a network call failed"),
            PeerWhy::InvalidHost => f.write_str("its host and port are not an address"),
            PeerWhy::Http(code) => write!(f, "HTTP status {code}"),
            PeerWhy::Response(what) => write!(f, "a bad HTTP response: {what}"),
            PeerWhy::TooLarge { len, most } => write!(f, "{len} bytes, past the {most} a segment holds"),
            PeerWhy::Wire => f.write_str("its BZS1 bytes were refused"),
            PeerWhy::Digest { wanted, got } => write!(f, "the digest {got}, not {wanted}"),
            PeerWhy::NotPublic => f.write_str("a segment not PUBLIC"),
            PeerWhy::NotItsRow => f.write_str("a segment not its row's (count, index or namespace)"),
            PeerWhy::WorkerFailed => f.write_str("its worker task failed"),
        }
    }
}

impl fmt::Display for PeerUse {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PeerUse::NotTried => f.write_str("peer: off (not tried: a folder origin, a simulated command or no network)"),
            PeerUse::Unasked => f.write_str("peer: off (not asked: the set named no segment)"),
            PeerUse::NoneAnswered { wait } => write!(f, "peer: off (no LAN peer answered the first probe within {} ms)", wait.as_millis()),
            PeerUse::ProbeFailed(why) => write!(f, "peer: off (the first probe failed: {why})"),
            PeerUse::On { addr, segments, reopened, off } => {
                write!(f, "peer: {addr} served {segments} segments ({reopened} connections it closed opened again)")?;
                if let Some(off) = off {
                    write!(f, "; off at its first failure, {:?}", off.step)?;
                    if let Some(segment) = off.segment {
                        write!(f, " of segment {segment}")?;
                    }
                    write!(f, ": {} ({} failed in that wave); the origin served the rest", off.why, off.failures)?;
                }
                Ok(())
            }
        }
    }
}

impl PeerUse {
    /// Whether this wave asks a peer: before the first probe, and while the pinned peer is on.
    const fn asks(&self) -> bool {
        matches!(self, PeerUse::Unasked | PeerUse::On { off: None, .. })
    }

    /// The decision on one wave's probe: the mask of this wave's segments the pinned peer holds,
    /// if it is asked for any.
    #[must_use]
    fn after_probe(&mut self, probed: Result<Option<crate::peer::DiscoveredSegzPeer>, crate::peer::SegzFetchError>, wait: Duration) -> Option<(SocketAddr, u32)> {
        match (*self, probed) {
            (PeerUse::Unasked, Ok(Some(found))) => {
                *self = PeerUse::On { addr: found.addr, segments: 0, reopened: 0, off: None };
                Some((found.addr, found.mask))
            }
            (PeerUse::Unasked, Ok(None)) => {
                *self = PeerUse::NoneAnswered { wait };
                None
            }
            (PeerUse::Unasked, Err(error)) => {
                *self = PeerUse::ProbeFailed(PeerWhy::of(error));
                None
            }
            (PeerUse::On { addr, off: None, .. }, Ok(Some(found))) if found.addr == addr => Some((addr, found.mask)),
            // The pinned peer holds none of this wave's segments (another peer may have answered
            // best): the origin's, by the decision.
            (PeerUse::On { off: None, .. }, Ok(_)) => None,
            (PeerUse::On { off: None, .. }, Err(error)) => {
                self.served(LanWave { hits: 0, reopened: 0, failed: Some(PeerOff { step: PeerStep::Probe, segment: None, why: PeerWhy::of(error), failures: 1 }) });
                None
            }
            // Not asked ([`PeerUse::asks`]): nothing changes.
            (PeerUse::NotTried | PeerUse::NoneAnswered { .. } | PeerUse::ProbeFailed(_) | PeerUse::On { off: Some(_), .. }, _) => None,
        }
    }

    /// One wave's fetch from the pinned peer counted; its first failure turns the peer off once.
    fn served(&mut self, wave: LanWave) {
        if let PeerUse::On { segments, reopened, off, .. } = self {
            *segments = segments.saturating_add(wave.hits);
            *reopened = reopened.saturating_add(wave.reopened);
            if off.is_none() {
                *off = wave.failed;
            }
        }
    }
}

/// What one wave (or one worker's chunk of it) fetched from the pinned peer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct LanWave {
    hits: u32,
    reopened: u32,
    /// The first failure, `failures` counting every one.
    failed: Option<PeerOff>,
}

impl LanWave {
    const NONE: LanWave = LanWave { hits: 0, reopened: 0, failed: None };

    fn add(&mut self, other: LanWave) {
        self.hits = self.hits.saturating_add(other.hits);
        self.reopened = self.reopened.saturating_add(other.reopened);
        self.failed = match (self.failed, other.failed) {
            (Some(mut first), Some(more)) => {
                first.failures = first.failures.saturating_add(more.failures);
                Some(first)
            }
            (first, more) => first.or(more),
        };
    }

    fn failed(step: PeerStep, segment: Option<ContentId>, why: PeerWhy) -> LanWave {
        LanWave { hits: 0, reopened: 0, failed: Some(PeerOff { step, segment, why, failures: 1 }) }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum How {
    /// Within the freshness window: nothing asked.
    Fresh { asked_ago_ns: u64 },
    /// The head asked once: the home holds its generation; nothing taken.
    Current,
    /// The set taken whole.
    Took,
}

impl fmt::Display for Taken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "published: set {}", blaze_hex::Hex(&self.set.0[..6]))?;
        let ms = |ns: u64| crate::metric(ns) / 1e6;
        match self.how {
            How::Took => write!(
                f,
                " generation {}: {} records, {} bytes taken in {:.1} ms (verify {:.1} ms); {} already here; {}",
                self.generation,
                self.records,
                self.bytes,
                ms(self.take_ns),
                ms(self.verify_ns),
                self.already,
                self.peer
            ),
            How::Current => write!(f, " generation {}: nothing taken, the home holds it (its head asked once)", self.generation),
            How::Fresh { asked_ago_ns } => write!(
                f,
                " generation {}: nothing taken, the origin not asked (its head asked {} s ago, within the {} s window)",
                self.generation,
                asked_ago_ns / 1_000_000_000,
                FRESH_NS / 1_000_000_000
            ),
        }
    }
}

/// The planted bugs and stops of the take's tests (store/take_tests.rs): none outside a test.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TakePlant {
    /// A segment's digest unchecked: its header and footer read alone, as a ranged read sees
    /// them. A flipped payload byte is then taken as the record.
    #[cfg(test)]
    pub unverified: bool,
    /// The root named after each segment, naming what is taken so far: a stop between two
    /// segments then leaves half a root.
    #[cfg(test)]
    pub root_each_segment: bool,
    /// The take stops (as a crash would) once this many records are put or found.
    #[cfg(test)]
    pub stop_after: Option<u32>,
    /// Planted bug: defer `map_all` until after `read_to_end(Object::Prefix)` instead of mapping
    /// existing local segments before the potentially multi-read prefix fetch.
    #[cfg(test)]
    pub map_after_prefix: bool,
}

impl TakePlant {
    pub const NONE: TakePlant = TakePlant {
        #[cfg(test)]
        unverified: false,
        #[cfg(test)]
        root_each_segment: false,
        #[cfg(test)]
        stop_after: None,
        #[cfg(test)]
        map_after_prefix: false,
    };
}

/// Why a segment was refused.
#[derive(Debug)]
pub enum SegmentWhy {
    /// `BZS1` wire decoding refused it before segment verification.
    Wire(WireSegmentError),
    /// blaze-cas's check of a whole segment refused it (its digest, its form).
    Check(StoreError),
    /// A segment, but not the one its row names (another digest, count, index or namespace).
    NotItsRow,
    /// An entry of its index does not place a record inside its payloads.
    Entry { what: &'static str, at: u64 },
}

/// Why a named set was not taken: the command stops, by name (rule 3).
#[derive(Debug)]
pub enum TakeError {
    /// This blaze's toolchain and target make no set's name.
    Set(SetNameError),
    /// A read of the origin failed, came short, or was refused (the head's signature, the
    /// set, a rollback, the prefix's form or digests): blaze-remote's words, naming the object.
    Read(Unfetched),
    /// The prefix's head is not the head checked a moment before: the set was published again
    /// during the take.
    Moved,
    /// A segment's bytes, by object.
    Segment { object: Object, why: SegmentWhy },
    /// Past what a take holds.
    TooLarge { what: &'static str, len: u64, most: u64 },
    /// Other bytes under a key this home holds (rule 21).
    TwoValues { key: ContentId },
    /// A fetched `WorkspaceBase` set failed structural/digest verification before adoption.
    WorkspaceBaseInvalid { what: &'static str, key: ContentId },
    /// A fetched `SuiteReceipt` set failed verification (e.g. `Slot::Fail`, wrong `suite_cert`,
    /// non-canonical `BZTR`, or missing suite state/`BZTH`/`BZPS`) before adoption.
    ReceiptInvalid { what: &'static str, key: ContentId },
    /// A store root or pointer update failed while adopting a remote set.
    RootStore { what: &'static str, why: LentError },
    Place(PlaceError),
    Published(PublishedError),
    Root(RootError),
    /// Cross-worktree singleflight timed out waiting for a peer holding `fetch.<scope>.lock` (Rule 18).
    SingleflightTimedOut { scope: ContentId, waited_ns: u64, polls: u32 },
    /// Cross-worktree singleflight lock acquisition failed.
    SingleflightLock(StoreError),
    /// Cross-worktree singleflight lock or store path could not be formed.
    SingleflightLockPath,
    SingleflightMissingResult,
    /// A coordinated pack fetch requires a context for lock waits and reloads.
    SingleflightMissingContext,
    /// Cross-worktree singleflight backoff sleep was interrupted.
    SingleflightSleep(bstd::clock::SleepError),
    /// Segment-packed `BZPK` v1 fetch error.
    Pack(PackFetchError),
    /// The planted stop ([`TakePlant::stop_after`]).
    #[cfg(test)]
    Stopped,
}

const STOPS: &str = "the command stops: nothing is made in place of a set an --origin names (rule 3); run it again with the origin reachable, or without --origin";

impl fmt::Display for TakeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("the published set of --origin was not taken: ")?;
        match self {
            TakeError::Set(error) => write!(f, "this blaze's set name: {error}")?,
            TakeError::Read(why) => write!(f, "{why}")?,
            TakeError::Moved => f.write_str("prefix: its head is not the head read a moment before: the set was published again during the take")?,
            TakeError::Segment { object, why: SegmentWhy::Wire(error) } => write!(f, "{object}: {error}")?,
            TakeError::Segment { object, why: SegmentWhy::Check(error) } => write!(f, "{object}: {error}")?,
            TakeError::Segment { object, why: SegmentWhy::NotItsRow } => write!(f, "{object}: a segment, but not the one the manifest's row names (its digest, count, index or namespace)")?,
            TakeError::Segment { object, why: SegmentWhy::Entry { what, at } } => write!(f, "{object}: the index entry at byte {at}: {what}")?,
            TakeError::TooLarge { what, len, most } => write!(f, "{what} is {len}, past the {most} a take holds")?,
            TakeError::TwoValues { key } => write!(f, "the set's record {key} has other bytes than the one this home holds (rule 21)")?,
            TakeError::WorkspaceBaseInvalid { what, key } => write!(f, "workspace base record {key} failed verification ({what})")?,
            TakeError::ReceiptInvalid { what, key } => write!(f, "suite receipt record {key} failed verification ({what})")?,
            TakeError::RootStore { what, why } => write!(f, "adopting remote {what}: {why}")?,
            TakeError::Place(error) => write!(f, "{error}")?,
            TakeError::Published(error) => write!(f, "{error}")?,
            TakeError::Root(error) => write!(f, "{error}")?,
            TakeError::SingleflightTimedOut { scope, waited_ns, polls } => write!(
                f,
                "singleflight timed out waiting for peer fetch of {} after {:.3} ms ({polls} polls)",
                blaze_hex::Hex(&scope.0[..8]),
                crate::metric(*waited_ns) / 1e6,
            )?,
            TakeError::SingleflightLock(error) => write!(f, "singleflight lock error: {error}")?,
            TakeError::SingleflightMissingResult => f.write_str("singleflight ended without a matching result")?,
            TakeError::SingleflightLockPath => f.write_str("singleflight lock path could not be formed")?,
            TakeError::SingleflightMissingContext => f.write_str("coordinated pack fetch requires a context")?,
            TakeError::SingleflightSleep(error) => write!(f, "singleflight backoff wait interrupted: {error}")?,
            TakeError::Pack(error) => write!(f, "BZPK pack fetch: {error}")?,
            #[cfg(test)]
            TakeError::Stopped => f.write_str("stopped by the test")?,
        }
        write!(f, "; {STOPS}")
    }
}

impl From<TakeError> for CliError {
    fn from(error: TakeError) -> CliError {
        CliError::Store(super::StoreFailure::Take(error))
    }
}

/// Fast O(argc), zero-allocation pre-scan before running the full CLI flag parser in
/// [`before_first_phase`]: skips reserving a 2 MiB scratch `Frame` (`crate::flags`) and re-parsing
/// `BLAZE_APP` on the 99.9% of commands that pass neither `--origin` nor `--origin-key`.
/// Stops at `--` so passthrough program arguments never trigger flag parsing.
pub(crate) fn args_mention_origin(args: &bstd::args::Args) -> bool {
    for arg in args.each().skip(1) {
        if arg == "--" {
            break;
        }
        if arg == "--origin"
            || arg == "--origin-key"
            || arg.starts_with("--origin=")
            || arg.starts_with("--origin-key=")
        {
            return true;
        }
    }
    false
}

/// The engine's one call (engine_check.rs, before the first phase): with `--origin` named, the
/// set of this blaze's toolchain and target taken into `opened`'s store as the module says, its
/// line on `err` when records were taken and in the profile (`phases`) always. With no
/// `--origin`, nothing. The origin's ledger and `https://` client are on `heap`.
#[expect(clippy::too_many_arguments, reason = "the take's edge: each argument one specific capability or handle")]
pub(crate) fn before_first_phase(
    cx: &Cx,
    args: Option<&bstd::args::Args>,
    fs: &bstd::fs::Fs,
    net: Option<&bstd::net::Net>,
    opened: &mut Opened,
    host: &bstd::host::Host,
    rng: &mut bstd::rng::Rng,
    toolchain: ToolchainId,
    phases: &mut crate::phases::Phases,
    err: &Out,
    heap: &'static blaze_own::Heap,
) -> Result<(), CliError> {
    // A command given no argument list (a test's check called directly) names no origin.
    let Some(args) = args else { return Ok(()) };
    if !args_mention_origin(args) {
        return Ok(());
    }
    let flags = crate::flags_in(args, cx.frame())?;
    let Some(origin) = flags.origin else {
        if flags.origin_key.is_some() {
            return Err(CliError::Usage("--origin-key names the key of an --origin: name the origin too"));
        }
        return Ok(());
    };
    let hex = toolchain.hex();
    let set = SetName::new(hex.as_str(), crate::graph::TRIPLE).map_err(TakeError::Set)?;
    let id = set.id();
    let named = NamedOrigin::published(cx, fs, net, origin, flags.origin_key, set, &opened.lent, heap)?;
    let clock = phases.clock().clone();
    let lan_peer = match &named.at {
        OriginAt::Http(_) if !cx.is_simulated() => net.map(|net| LanSegzPeer {
            net,
            targets: &DEFAULT_LAN_TARGETS,
            wait: LAN_SEGZ_PROBE_WAIT,
        }),
        OriginAt::Folder(_) | OriginAt::Http(_) => None,
    };
    let lock = FetchLock {
        home: &opened.home,
        facts: super::plain_place::Facts { boot: super::boot_or_said(cx, host, err)?, nonce: super::nonce(rng) },
        pid: if cx.is_simulated() { 0 } else { host.pid() },
        config: SingleflightConfig::USUAL,
    };
    let (taken, _) = with_singleflight(
        cx,
        lock,
        &clock,
        id,
        &mut opened.lent,
        |local| check_local_fresh(local, id, TakeTarget::Toolchain(toolchain), clock.wall().as_ns()),
        |local| take_with_lan_peer(cx, &named, id, local, toolchain, &clock, lan_peer, TakePlant::NONE),
    )?;
    if taken.how == How::Took {
        err.line(cx, format_args!("blaze: {taken}"))?;
    }
    phases.published = Some(taken);
    Ok(())
}

/// Which local root and pre-adoption verification policy a remote take enforces.
#[derive(Clone, Copy)]
enum TakeTarget<'a> {
    Toolchain(ToolchainId),
    WorkspaceBase {
        expected_root: Option<Key>,
        shared: SharedAlloc<'a>,
    },
    TestReceipt {
        root_id: ContentId,
        head_ptr: CasKey,
        expected_suite_cert: [u8; 32],
    },
}

/// Verified `SuiteReceipt` state accumulated across waves before atomic adoption.
#[derive(Default)]
struct ReceiptVerifyState {
    suite_state: Option<(CasKey, CasKey, CasKey)>,
    saw_head: Option<CasKey>,
    saw_postings: Option<CasKey>,
}

/// Verifies one decoded record belonging to a remote `SuiteReceipt` BEFORE putting it into the
/// local store (rule 74): refuses `Slot::Fail`, `NotKept`, non-canonical `BZTR`, corrupt
/// `BZTH`/`BZPS`/suite state, mismatched `suite_cert`, or unexpected tags.
fn verify_test_receipt_record(
    key: ContentId,
    tag: blaze_cas::plain::Tag,
    payload: &[u8],
    expected_suite_cert: &[u8; 32],
    state: &mut ReceiptVerifyState,
) -> Result<(), TakeError> {
    if tag == TestRun::TAG {
        if payload.len() != test_result::PASS_LEN {
            return Err(TakeError::ReceiptInvalid {
                what: "remote BZTR records must be kept passes without captured output",
                key,
            });
        }
        match test_result::open(payload) {
            Ok(test_result::Verdict::Pass(passed)) if passed.kept.is_ok() => Ok(()),
            Ok(test_result::Verdict::Pass(_) | test_result::Verdict::Fail(_)) | Err(_) => Err(TakeError::ReceiptInvalid {
                what: "remote BZTR records must be kept passes",
                key,
            }),
        }
    } else if tag == TestPostings::TAG {
        test_postings::Postings::open(payload).map_err(|_| TakeError::ReceiptInvalid {
            what: "malformed BZPS postings record",
            key,
        })?;
        state.saw_postings = Some(CasKey(key));
        Ok(())
    } else if tag == TestIndex::TAG {
        if payload.get(..4) == Some(&blaze_run::head::MAGIC) {
            test_head::Head::open(payload).map_err(|_| TakeError::ReceiptInvalid {
                what: "malformed BZTH suite head record",
                key,
            })?;
            state.saw_head = Some(CasKey(key));
            Ok(())
        } else if payload.get(..4) == Some(&crate::test_cache::STATE_MAGIC) {
            let Some((head_key, postings_key)) = published::parse_bzts_v4_header(payload, expected_suite_cert) else {
                return Err(TakeError::ReceiptInvalid {
                    what: "malformed suite state header or mismatched suite_cert",
                    key,
                });
            };
            state.suite_state = Some((CasKey(key), head_key, postings_key));
            Ok(())
        } else {
            Err(TakeError::ReceiptInvalid {
                what: "unexpected TestIndex payload magic in SuiteReceipt",
                key,
            })
        }
    } else {
        Err(TakeError::ReceiptInvalid {
            what: "unexpected record tag in SuiteReceipt",
            key,
        })
    }
}

impl TakeTarget<'_> {
    fn pinned_root<D: Driver>(self, lent: &Lent<D, StoreAlloc>, set: &ContentId) -> Option<CasKey> {
        match self {
            Self::Toolchain(id) => lent.root_named(RootName::toolchain(id).as_str()),
            Self::WorkspaceBase { .. } => lent.root_named(WorkspaceBaseRoot::of(set).as_str()),
            Self::TestReceipt { root_id, .. } => lent.root_named(RootName::test_suite(&root_id).as_str()),
        }
    }

    /// Check only hits. A newer generation may replace the old root or suite state.
    fn verify_cached<D: Driver>(self, lent: &Lent<D, StoreAlloc>, pinned: CasKey) -> Result<(), TakeError> {
        match self {
            Self::Toolchain(_) | Self::WorkspaceBase { expected_root: None, .. } => Ok(()),
            Self::WorkspaceBase { expected_root: Some(root), shared } => {
                let keys = pinned_keys(lent, pinned)?.ok_or_else(|| TakeError::WorkspaceBaseInvalid {
                    what: "missing or malformed pinned workspace index",
                    key: pinned.0,
                })?;
                verify_workspace_base_root(lent, root, shared, |key| keys.binary_search(&key.0.0).is_ok())
            }
            Self::TestReceipt { head_ptr, expected_suite_cert, .. } => {
                let keys = pinned_keys(lent, pinned)?.ok_or_else(|| TakeError::ReceiptInvalid {
                    what: "missing or malformed pinned suite index",
                    key: pinned.0,
                })?;
                let state = lent.pointed(TestIndex::TAG, &head_ptr)
                    .map_err(|why| TakeError::RootStore { what: "reading cached suite head pointer", why })?
                    .ok_or_else(|| TakeError::ReceiptInvalid { what: "missing cached suite head pointer", key: head_ptr.0 })?;
                for key in [head_ptr, state] {
                    if keys.binary_search(&key.0.0).is_err() {
                        return Err(TakeError::ReceiptInvalid { what: "suite pointer or state outside pinned index", key: key.0 });
                    }
                }
                let record = lent.get(&state)
                    .map_err(|why| TakeError::RootStore { what: "reading cached suite state", why })?
                    .ok_or_else(|| TakeError::ReceiptInvalid { what: "missing cached suite state", key: state.0 })?;
                if record.tag != TestIndex::TAG || published::parse_bzts_v4_header(record.bytes, &expected_suite_cert).is_none() {
                    return Err(TakeError::ReceiptInvalid {
                        what: "malformed cached suite state or mismatched suite_cert",
                        key: state.0,
                    });
                }
                Ok(())
            }
        }
    }
}

/// Workspace bases and suite receipts each pin one sorted index.
fn pinned_keys<D: Driver>(lent: &Lent<D, StoreAlloc>, pinned: CasKey) -> Result<Option<&[[u8; 32]]>, TakeError> {
    let Some(root) = lent.get(&pinned).map_err(|why| TakeError::RootStore { what: "reading pinned root", why })? else {
        return Ok(None);
    };
    let Ok(raw) = <[u8; 32]>::try_from(root.bytes) else { return Ok(None) };
    if root.tag != ReservedTag::IndexedRoot.tag() {
        return Ok(None);
    }
    let Some(index) = lent.get(&CasKey(ContentId(raw))).map_err(|why| TakeError::RootStore { what: "reading pinned index", why })? else {
        return Ok(None);
    };
    if index.tag != ReservedTag::Index.tag() {
        return Ok(None);
    }
    let Ok(keys) = blaze_own::pod::cast_slice::<u8, [u8; 32]>(index.bytes) else { return Ok(None) };
    Ok(Some(keys))
}

/// Verifies a workspace root record against its content digest and decodes
/// its root directory (including radix sub-records when present) BEFORE pinning the local root.
fn verify_workspace_base_root<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    root_key: Key,
    shared: SharedAlloc<'_>,
    contains: impl Fn(CasKey) -> bool,
) -> Result<(), TakeError> {
    let cas = CasKey(root_key.0);
    if !contains(cas) {
        return Err(TakeError::WorkspaceBaseInvalid { what: "workspace root outside published set", key: root_key.0 });
    }
    let Some(held) = lent
        .get(&cas)
        .map_err(|why| TakeError::RootStore { what: "verifying workspace root", why })?
    else {
        return Err(TakeError::WorkspaceBaseInvalid {
            what: "expected workspace root key absent from fetched set",
            key: root_key.0,
        });
    };
    if held.bytes.get(..4) != Some(engine_pages::ROOT_MAGIC) {
        return Err(TakeError::WorkspaceBaseInvalid {
            what: "workspace root magic mismatch",
            key: root_key.0,
        });
    }
    let sealed = engine_pages::Sealed::hashed(root_key, held.bytes).map_err(|_| TakeError::WorkspaceBaseInvalid {
        what: "workspace root digest mismatch",
        key: root_key.0,
    })?;
    let mut sub_error = None;
    let decoded = engine_pages::decode_root_with(
        sealed,
        |sub_key| {
            let key = CasKey(sub_key.0);
            if !contains(key) {
                keep_first_store_error(&mut sub_error, TakeError::WorkspaceBaseInvalid {
                    what: "workspace directory sub-record outside published set",
                    key: sub_key.0,
                });
                return None;
            }
            match lent.get(&key) {
                Ok(Some(rec)) => Some(engine_pages::Sealed::hashed(sub_key, rec.bytes)),
                Ok(None) => None,
                Err(why) => {
                    keep_first_store_error(&mut sub_error, TakeError::RootStore { what: "reading workspace directory sub-record", why });
                    None
                }
            }
        },
        shared,
    );
    if let Some(error) = sub_error {
        return Err(error);
    }
    decoded.map(|_| ()).map_err(|_| TakeError::WorkspaceBaseInvalid {
        what: "workspace root failed structural decode",
        key: root_key.0,
    })
}

/// [`take_from`] over the origin `named` reaches: its folder, or its `http://` / `https://` base.
pub(crate) fn take<D: Driver>(cx: &Cx, named: &NamedOrigin, set: ContentId, lent: &Lent<D, StoreAlloc>, toolchain: ToolchainId, clock: &Clock, plant: TakePlant) -> Result<Taken, TakeError> {
    take_with_lan_peer(cx, named, set, lent, toolchain, clock, None, plant)
}

#[expect(clippy::too_many_arguments, reason = "take entry with explicit optional LAN peer acceleration (rule 75)")]
pub(crate) fn take_with_lan_peer<D: Driver>(
    cx: &Cx,
    named: &NamedOrigin,
    set: ContentId,
    lent: &Lent<D, StoreAlloc>,
    toolchain: ToolchainId,
    clock: &Clock,
    lan_peer: Option<LanSegzPeer<'_>>,
    plant: TakePlant,
) -> Result<Taken, TakeError> {
    let keys = named.check.named_keys();
    let target = TakeTarget::Toolchain(toolchain);
    // The origin's own ledger: the take's head checks and the store's later ones are one client's.
    let ledger = &named.check.ledger;
    match &named.at {
        OriginAt::Folder(folder) => take_from_inner(Some(cx), &mut FolderOrigin { cx, folder }, keys, ledger, set, lent, target, clock, lan_peer, plant),
        OriginAt::Http(at) => take_from_inner(Some(cx), &mut HttpOrigin::new(cx, at, clock), keys, ledger, set, lent, target, clock, lan_peer, plant),
    }
}

/// The set `set`, read from `origin` and believed from a key trusted for it (`keys`: those the
/// command named), taken into `lent` as the module says. The take is its own client: its checks
/// are counted in a ledger of its own, in `lent`'s allocator.
pub(crate) fn take_from<D: Driver, O: Origin + ?Sized>(origin: &mut O, keys: &[PublicKey], set: ContentId, lent: &Lent<D, StoreAlloc>, toolchain: ToolchainId, clock: &Clock, plant: TakePlant) -> Result<Taken, TakeError> {
    let ledger = Ledger::new(*lent.alloc());
    take_from_inner(None, origin, keys, &ledger, set, lent, TakeTarget::Toolchain(toolchain), clock, None, plant)
}

/// [`take_from`] coordinated across worktrees via [`run_singleflight_dir`] on `lock.home`
/// (`fetch.<set_hex16>.lock`, bounded wait via `clock`, double-checked `ReloadLocal -> CheckLocal`).
#[expect(clippy::too_many_arguments, reason = "singleflight-coordinated Origin take entry for cross-worktree coordination and tests")]
pub(crate) fn take_from_with_singleflight<O: Origin + ?Sized>(
    cx: &Cx,
    origin: &mut O,
    keys: &[PublicKey],
    set: ContentId,
    lent: &mut CommandLent,
    toolchain: ToolchainId,
    clock: &Clock,
    lock: FetchLock<'_>,
    plant: TakePlant,
) -> Result<Taken, TakeError> {
    let ledger = Ledger::new(*lent.alloc());
    let target = TakeTarget::Toolchain(toolchain);
    let (taken, _) = with_singleflight(
        cx,
        lock,
        clock,
        set,
        lent,
        |local| check_local_fresh(local, set, target, clock.wall().as_ns()),
        |local| take_from_inner(Some(cx), origin, keys, &ledger, set, local, target, clock, None, plant),
    )?;
    Ok(taken)
}

/// Fetches and verifies a signed `WorkspaceBase` published set (`ws.<workspace_id>.<triple>.<tools>`)
/// over R2 HTTPS/HTTP or a folder origin with optional LAN P2P `HAVE_SEGZ` acceleration.
///
/// Verifies the signed head (`SetCheck`), manifest/summary digests, size bounds, streaming BLAKE3
/// wire segments, and (when `expected_root` is provided) the workspace root structure BEFORE pinning
/// `wsbs.<set>` into `lent` (rule 74).
#[cfg_attr(not(test), allow(dead_code, reason = "Phase-2 remote WorkspaceBase take entry wired in Phase 3"))]
#[expect(clippy::too_many_arguments, reason = "signed WorkspaceBase take entry with explicit capabilities and optional LAN peer")]
pub fn take_workspace_base<D: Driver>(
    cx: &Cx,
    named: &NamedOrigin,
    set: ContentId,
    expected_root: Option<Key>,
    lent: &Lent<D, StoreAlloc>,
    shared: SharedAlloc<'_>,
    clock: &Clock,
    lan_peer: Option<LanSegzPeer<'_>>,
    plant: TakePlant,
) -> Result<Taken, TakeError> {
    let keys = named.check.named_keys();
    let ledger = &named.check.ledger;
    let target = TakeTarget::WorkspaceBase { expected_root, shared };
    match &named.at {
        OriginAt::Folder(folder) => take_from_inner(Some(cx), &mut FolderOrigin { cx, folder }, keys, ledger, set, lent, target, clock, lan_peer, plant),
        OriginAt::Http(at) => take_from_inner(Some(cx), &mut HttpOrigin::new(cx, at, clock), keys, ledger, set, lent, target, clock, lan_peer, plant),
    }
}

/// Direct [`Origin`] twin of [`take_workspace_base`] for sans-IO / simulated / HTTP origins.
#[cfg_attr(not(test), allow(dead_code, reason = "Phase-2 remote WorkspaceBase Origin entry wired in Phase 3"))]
#[expect(clippy::too_many_arguments, reason = "signed WorkspaceBase take over generic Origin with explicit capabilities")]
pub fn take_workspace_base_from<D: Driver, O: Origin + ?Sized>(
    cx: Option<&Cx>,
    origin: &mut O,
    keys: &[PublicKey],
    set: ContentId,
    expected_root: Option<Key>,
    lent: &Lent<D, StoreAlloc>,
    shared: SharedAlloc<'_>,
    clock: &Clock,
    lan_peer: Option<LanSegzPeer<'_>>,
    plant: TakePlant,
) -> Result<Taken, TakeError> {
    let ledger = Ledger::new(*lent.alloc());
    let target = TakeTarget::WorkspaceBase { expected_root, shared };
    take_from_inner(cx, origin, keys, &ledger, set, lent, target, clock, lan_peer, plant)
}

/// Fetches and verifies a signed `SuiteReceipt` published set
/// (`ws-tests.<workspace_id>.<suite_id>.<suite_cert>`) over R2 HTTPS/HTTP or a folder origin with
/// optional LAN P2P `HAVE_SEGZ` acceleration.
///
/// Verifies the signed head (`SetCheck`), manifest/summary digests, size limits, streaming BLAKE3
/// wire segments, suite state `suite_cert`, `BZTH`, `BZPS`, and canonical 16-byte `BZTR` v2
/// `Verdict::Pass(Ok(()))` records (refusing any `Slot::Fail` or `NotKept` record!) BEFORE
/// pointing the local checkout's suite head pointer or pinning `test.<root_id>` (rule 74).
#[cfg_attr(not(test), allow(dead_code, reason = "Phase-2 remote SuiteReceipt take entry wired in Phase 3"))]
#[expect(clippy::too_many_arguments, reason = "signed SuiteReceipt take entry with explicit capabilities and optional LAN peer")]
pub fn take_test_receipt<D: Driver>(
    cx: &Cx,
    named: &NamedOrigin,
    set: ContentId,
    checkout_hash: ContentId,
    suite_id: ContentId,
    expected_suite_cert: [u8; 32],
    lent: &Lent<D, StoreAlloc>,
    clock: &Clock,
    lan_peer: Option<LanSegzPeer<'_>>,
    plant: TakePlant,
) -> Result<Taken, TakeError> {
    let keys = named.check.named_keys();
    let ledger = &named.check.ledger;
    let checkout = crate::test_cache::CheckoutHash(checkout_hash);
    let target = TakeTarget::TestReceipt {
        root_id: crate::test_cache::checkout_suite_root_id(checkout, suite_id),
        head_ptr: crate::test_cache::suite_head_ptr_key(checkout, suite_id),
        expected_suite_cert,
    };
    match &named.at {
        OriginAt::Folder(folder) => take_from_inner(Some(cx), &mut FolderOrigin { cx, folder }, keys, ledger, set, lent, target, clock, lan_peer, plant),
        OriginAt::Http(at) => take_from_inner(Some(cx), &mut HttpOrigin::new(cx, at, clock), keys, ledger, set, lent, target, clock, lan_peer, plant),
    }
}

/// Direct [`Origin`] twin of [`take_test_receipt`] for sans-IO / simulated / HTTP origins.
#[cfg_attr(not(test), allow(dead_code, reason = "Phase-2 remote SuiteReceipt Origin entry wired in Phase 3"))]
#[expect(clippy::too_many_arguments, reason = "signed SuiteReceipt take over generic Origin with explicit capabilities")]
pub fn take_test_receipt_from<D: Driver, O: Origin + ?Sized>(
    cx: Option<&Cx>,
    origin: &mut O,
    keys: &[PublicKey],
    set: ContentId,
    checkout_hash: ContentId,
    suite_id: ContentId,
    expected_suite_cert: [u8; 32],
    lent: &Lent<D, StoreAlloc>,
    clock: &Clock,
    lan_peer: Option<LanSegzPeer<'_>>,
    plant: TakePlant,
) -> Result<Taken, TakeError> {
    let ledger = Ledger::new(*lent.alloc());
    let checkout = crate::test_cache::CheckoutHash(checkout_hash);
    let target = TakeTarget::TestReceipt {
        root_id: crate::test_cache::checkout_suite_root_id(checkout, suite_id),
        head_ptr: crate::test_cache::suite_head_ptr_key(checkout, suite_id),
        expected_suite_cert,
    };
    take_from_inner(cx, origin, keys, &ledger, set, lent, target, clock, lan_peer, plant)
}

/// Returns `Ok(Some(Taken))` when `lent` already holds `set` rooted and within `FRESH_NS`.
fn check_local_fresh<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    set: ContentId,
    target: TakeTarget<'_>,
    wall: u64,
) -> Result<Option<Taken>, TakeError> {
    let seen = published::seen(lent, &set).map_err(TakeError::Published)?;
    let rooted = target.pinned_root(lent, &set);
    if let Some(pinned) = rooted.filter(|_| seen.generation > 0 && wall >= seen.asked_wall_ns && wall - seen.asked_wall_ns < FRESH_NS) {
        target.verify_cached(lent, pinned)?;
        return Ok(Some(Taken {
            set,
            generation: seen.generation,
            how: How::Fresh { asked_ago_ns: wall - seen.asked_wall_ns },
            records: 0,
            bytes: 0,
            already: 0,
            take_ns: 0,
            verify_ns: 0,
            head_reads: 0,
            reads: 0,
            peer: PeerUse::NotTried,
        }));
    }
    Ok(None)
}

fn map_sf_err(err: SingleflightError<TakeError>) -> TakeError {
    match err {
        SingleflightError::TimedOut { scope, waited_ns, polls } => TakeError::SingleflightTimedOut { scope, waited_ns, polls },
        SingleflightError::Lock(e) => TakeError::SingleflightLock(e),
        SingleflightError::MissingResult => TakeError::SingleflightMissingResult,
        SingleflightError::LockPath => TakeError::SingleflightLockPath,
        SingleflightError::Sleep(e) => TakeError::SingleflightSleep(e),
        SingleflightError::Inner(e) => e,
    }
}

#[expect(clippy::too_many_arguments, reason = "the take's internal entry with optional parallel decode and LAN peer")]
fn take_from_inner<D: Driver, O: Origin + ?Sized>(
    cx: Option<&Cx>,
    origin: &mut O,
    keys: &[PublicKey],
    ledger: &Ledger<'_>,
    set: ContentId,
    lent: &Lent<D, StoreAlloc>,
    target: TakeTarget<'_>,
    clock: &Clock,
    lan_peer: Option<LanSegzPeer<'_>>,
    plant: TakePlant,
) -> Result<Taken, TakeError> {
    let began = now_ns(clock);
    let wall = clock.wall().as_ns();
    let seen = published::seen(lent, &set).map_err(TakeError::Published)?;
    let rooted = target.pinned_root(lent, &set);
    let mut taken = Taken { set, generation: seen.generation, how: How::Current, records: 0, bytes: 0, already: 0, take_ns: 0, verify_ns: 0, head_reads: 0, reads: 0, peer: PeerUse::NotTried };
    if let Some(pinned) = rooted.filter(|_| seen.generation > 0 && wall >= seen.asked_wall_ns && wall - seen.asked_wall_ns < FRESH_NS) {
        target.verify_cached(lent, pinned)?;
        taken.how = How::Fresh { asked_ago_ns: wall - seen.asked_wall_ns };
        return Ok(taken);
    }
    let mut counted = Counted { origin, heads: 0, reads: 0 };
    let result = take_counted(
        cx,
        &mut counted,
        keys,
        ledger,
        set,
        lent,
        target,
        clock,
        lan_peer,
        plant,
        #[cfg(test)]
        None,
        (seen.generation, wall, rooted),
        &mut taken,
    );
    taken.head_reads = counted.heads;
    taken.reads = counted.reads;
    taken.take_ns = now_ns(clock).saturating_sub(began);
    result.map(|()| taken)
}

/// A coordinated take can reopen the store for subsequent writes by this command.
pub(crate) struct FetchLock<'a> {
    home: &'a Home,
    facts: super::plain_place::Facts,
    pid: u32,
    config: SingleflightConfig,
}

/// The driver calls check, reload and fetch sequentially. Replace the command's snapshot
/// on reload so a partial hit fetches against it and a full hit leaves it ready for callers.
fn with_singleflight<T>(
    cx: &Cx,
    lock: FetchLock<'_>,
    clock: &Clock,
    scope: ContentId,
    lent: &mut CommandLent,
    mut check: impl FnMut(&CommandLent) -> Result<Option<T>, TakeError>,
    mut fetch: impl FnMut(&CommandLent) -> Result<T, TakeError>,
) -> Result<(T, SingleflightOutcome), TakeError> {
    let FetchLock { home, facts, pid, config } = lock;
    let local = core::cell::RefCell::new(lent);
    let store_path = bstd::path::Path::new(super::plain_place::STORE_DIR).map_err(|_| TakeError::SingleflightLockPath)?;
    run_singleflight_dir(
        cx,
        home.dir(),
        clock,
        scope,
        config,
        || check(&local.borrow()),
        || {
            let mut current = local.borrow_mut();
            let disk_gen = current.head_generation_on_disk()
                .map_err(|why| TakeError::RootStore { what: "singleflight head generation", why })?;
            if disk_gen > current.generation() {
                let alloc = *current.alloc();
                let driver = home.dir().lend(&store_path);
                let settings = blaze_cas::plain::Settings {
                    max_store_bytes: Some(current.cap_bytes()),
                    trusted_writer: super::TRUSTED_BUILDER,
                    ..blaze_cas::plain::Settings::default()
                };
                let cfg = super::plain_place::config(driver.dir().share(), &settings, facts, alloc);
                let fresh = super::plain_place::open_par(driver, cfg, alloc, &super::CxPar::new(cx)).map_err(TakeError::Place)?;
                home.configure_store(&fresh, &settings);
                fresh.set_pid(pid);
                fresh.set_session_pinned(home.session_lease.borrow().is_some());
                **current = fresh;
            }
            Ok(())
        },
        || fetch(&local.borrow()),
    )
    .map_err(map_sf_err)
}

/// Summary returned by [`take_packs_from`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct PackTaken {
    pub plan: PackFetchPlan,
    pub stats: PackFetchStats,
    pub records: u32,
    pub bytes: u64,
    pub already: u32,
    pub take_ns: u64,
    pub singleflight: Option<SingleflightOutcome>,
}

/// Fetches one or more `BZPK` v1 pack closures (`Object::PackIndex(pack_digest)`) via
/// [`PackFetchMachine`] + optional LAN P2P `HAVE_SEGZ` acceleration + batched `Origin::read_batch`,
/// verifying every pack index ONCE (`VerifiedPackIndex::verify`) and every segment/range ONCE
/// (`decode_wire_segment_verified` / per-record digest check, Rule 74) before committing records
/// into `lent`.
///
/// - Overlapping segments/records across `pack_digests` are deduplicated once by `PackFetchMachine`.
/// - When `needed_keys` is `Some(keys)`, already-local keys are skipped before planning so sparse
///   fetches automatically select coalesced `BLPS` range reads and dense fetches select whole `BZS1`
///   wire segments (LAN P2P first when `lan_peer` is `Some`).
/// - When `lock` is `Some`, coordinates across worktrees via [`run_singleflight_dir`].
#[expect(clippy::too_many_arguments, reason = "segment-packed BZPK v1 fetch driver with explicit origin, limits, LAN peer, and optional singleflight")]
pub(crate) fn take_packs_from<O: Origin + ?Sized>(
    cx: Option<&Cx>,
    origin: &mut O,
    pack_digests: &[ContentId],
    needed_keys: Option<&[ContentId]>,
    limits: PackFetchLimits,
    lent: &mut CommandLent,
    clock: &Clock,
    lan_peer: Option<LanSegzPeer<'_>>,
    lock: Option<FetchLock<'_>>,
) -> Result<PackTaken, TakeError> {
    let Some(first_digest) = pack_digests.first() else {
        return Ok(PackTaken {
            plan: PackFetchPlan {
                unique_segments: 0,
                unique_records: 0,
                wire_segments: 0,
                range_segments: 0,
                coalesced_ranges: 0,
                planned_wire_bytes: 0,
            },
            stats: PackFetchStats::default(),
            records: 0,
            bytes: 0,
            already: 0,
            take_ns: 0,
            singleflight: None,
        });
    };

    let mut run_once = |lent: &CommandLent| -> Result<PackTaken, TakeError> {
        let began = now_ns(clock);
        let alloc = *lent.alloc();
        let mut place = PlainPlace::new(lent, false);
        let mut counted = Counted { origin: &mut *origin, heads: 0, reads: 0 };

        // Filter out already-local keys before planning so sparse vs dense selection sees exact need.
        let mut missing_keys: Scratch<'_, ContentId> = with alloc = alloc { Scratch::new() };
        let mut already: u32 = 0;
        let effective_need: Option<&[ContentId]> = if let Some(keys) = needed_keys {
            with alloc = alloc { missing_keys.reserve(keys.len()); }
            for &k in keys {
                if !place.contains(Key(k)).map_err(TakeError::Place)? {
                    with alloc = alloc { missing_keys.push(k); }
                } else {
                    already = already.saturating_add(1);
                }
            }
            if missing_keys.is_empty() {
                return Ok(PackTaken {
                    plan: PackFetchPlan {
                        unique_segments: 0,
                        unique_records: 0,
                        wire_segments: 0,
                        range_segments: 0,
                        coalesced_ranges: 0,
                        planned_wire_bytes: 0,
                    },
                    stats: PackFetchStats::default(),
                    records: 0,
                    bytes: 0,
                    already,
                    take_ns: now_ns(clock).saturating_sub(began),
                    singleflight: None,
                });
            }
            Some(missing_keys.as_slice())
        } else {
            None
        };

        // 1. Fetch & verify every `BZPK` v1 pack index ONCE in bounded parallel batches (Rules 18, 74),
        //    registering into `PackFetchMachine` in deterministic `pack_digests` order.
        let mut machine = PackFetchMachine::new(limits, alloc);
        fetch_and_register_pack_indices(cx, &mut counted, pack_digests, effective_need, &mut machine, clock, alloc)?;

        // 2. Plan deduped segments, density strategy, and wire budget BEFORE any payload IO.
        let plan = machine.plan(lan_peer.is_some()).map_err(TakeError::Pack)?;

        // 3. Drive `PackFetchMachine::poll` loop to completion.
        let kept_alloc = blaze_mem::Kept(blaze_mem::Tag::Store);
        let mut actions: blaze_own::Vec<PackAction, StoreAlloc> = blaze_own::Vec::new_in(alloc);
        let mut pinned_peer: Option<SocketAddr> = None;
        let mut records_written: u32 = 0;
        let mut bytes_written: u64 = 0;

        loop {
            actions.clear();
            match machine.poll(now_ns(clock), &mut actions).map_err(TakeError::Pack)? {
                PackPoll::Done => break,
                PackPoll::Waiting { .. } => {}
            }

            // 3a. Handle LAN P2P probes first.
            let mut origin_wire_actions: Scratch<'_, (u32, Object, usize, u64)> = with alloc = alloc { Scratch::new() };
            let mut origin_range_actions: Scratch<'_, (u32, Object, u64, usize, u64)> = with alloc = alloc { Scratch::new() };
            let mut peer_wire_actions: Scratch<'_, (u32, ContentId, u64)> = with alloc = alloc { Scratch::new() };

            for &action in actions.as_slice() {
                match action {
                    PackAction::ProbePeers { wave_id, seg_start, seg_count } => {
                        let mask = if let (Some(cx), Some(lan)) = (cx, lan_peer) {
                            let digests = machine.probe_segments(seg_start, seg_count);
                            let (nonce, port_seed) = lan_probe_seeds(first_digest, u64::from(wave_id), 0, now_ns(clock));
                            let probed = crate::peer::probe_lan_segz(cx, lan.net, clock, nonce, port_seed, lan.targets, digests, lan.wait);
                            match probed {
                                Ok(Some(peer)) => {
                                    pinned_peer = Some(peer.addr);
                                    Some(peer.mask)
                                }
                                Ok(None) | Err(_) => None,
                            }
                        } else {
                            None
                        };
                        machine.peer_probed(wave_id, mask).map_err(TakeError::Pack)?;
                    }
                    PackAction::FetchPeerWire { id, segment, raw_len, .. } => {
                        with alloc = alloc { peer_wire_actions.push((id, segment, raw_len)); }
                    }
                    PackAction::FetchOriginWire { id, object, wire_len, deadline_ns, .. } => {
                        if wire_len > SEGMENT_TAKEN_MOST {
                            return Err(TakeError::TooLarge { what: "pack wire segment", len: wire_len, most: SEGMENT_TAKEN_MOST });
                        }
                        let len = usize::try_from(wire_len).map_err(|_| TakeError::TooLarge { what: "pack wire segment", len: wire_len, most: SEGMENT_TAKEN_MOST })?;
                        with alloc = alloc { origin_wire_actions.push((id, object, len, deadline_ns)); }
                    }
                    PackAction::FetchOriginRange { id, object, at, len, deadline_ns, .. } => {
                        if u64::from(len) > SEGMENT_TAKEN_MOST {
                            return Err(TakeError::TooLarge { what: "pack range", len: u64::from(len), most: SEGMENT_TAKEN_MOST });
                        }
                        let len_usize = bstd::int::idx(len);
                        with alloc = alloc { origin_range_actions.push((id, object, at, len_usize, deadline_ns)); }
                    }
                }
            }

            // 3b. Execute LAN peer wire fetches (fail over cleanly to origin on any error).
            if !peer_wire_actions.is_empty() {
                let mut peer_buf: blaze_own::Vec<u8, blaze_mem::Kept> = blaze_own::Vec::new_in(kept_alloc);
                let mut conn: Option<(&Cx, crate::peer::SegzPeerConn)> = None;
                let mut remaining = peer_wire_actions.len();
                let mut wire_err: Option<TakeError> = None;
                for &(id, segment, raw_len) in peer_wire_actions.as_slice() {
                    remaining = remaining.saturating_sub(1);
                    let prev = conn;
                    let (next_conn, fetched_res): (Option<(&Cx, crate::peer::SegzPeerConn)>, Result<&[u8], OriginError>) =
                        if let (Some(cx), Some(lan), Some(addr)) = (cx, lan_peer, pinned_peer) {
                            let open = match prev {
                                Some((prev_cx, open)) => {
                                    if open.is_open() {
                                        Ok(open)
                                    } else {
                                        open.finish(prev_cx, clock);
                                        crate::peer::SegzPeerConn::connect(cx, lan.net, clock, addr)
                                    }
                                }
                                None => crate::peer::SegzPeerConn::connect(cx, lan.net, clock, addr),
                            };
                            match open {
                                Ok(open) => {
                                    peer_buf.clear();
                                    // Release the verified segment's borrow before handing its wire bytes to the pack machine.
                                    let (open, ok) = {
                                        let (open, res) = open.fetch_verified(cx, clock, segment, raw_len, remaining > 0, &mut peer_buf, kept_alloc);
                                        (open, res.is_ok())
                                    };
                                    (Some((cx, open)), if ok { Ok(peer_buf.as_slice()) } else { Err(OriginError::Unreadable) })
                                }
                                Err(_) => (None, Err(OriginError::Unreadable)),
                            }
                        } else {
                            (prev, Err(OriginError::Unreadable))
                        };
                    conn = next_conn;
                    let mut put_err: Option<TakeError> = None;
                    if let Err(pack_err) = machine.wire_received(id, fetched_res, now_ns(clock), |key, tag, payload| {
                        if put_err.is_some() {
                            return;
                        }
                        match place.put_record(Key(key), false, tag, payload) {
                            Ok(Put::Same) => already = already.saturating_add(1),
                            Ok(Put::Written) => {
                                records_written = records_written.saturating_add(1);
                                bytes_written = bytes_written.saturating_add(u64::try_from(payload.len()).unwrap_or(u64::MAX));
                            }
                            Ok(Put::Other) => keep_first_store_error(&mut put_err, TakeError::TwoValues { key }),
                            Err(e) => keep_first_store_error(&mut put_err, TakeError::Place(e)),
                        }
                    }) {
                        if let Some(later) = put_err {
                            bstd::error::ignored(later, Ignore::AfterFirstStoreError);
                        }
                        wire_err = Some(TakeError::Pack(pack_err));
                        break;
                    }
                    if let Some(err) = put_err {
                        wire_err = Some(err);
                        break;
                    }
                }
                if let Some((open_cx, open)) = conn {
                    open.finish(open_cx, clock);
                }
                if let Some(err) = wire_err {
                    return Err(err);
                }
            }

            // 3c. Execute batched origin wire + coalesced range reads via ONE `Origin::read_batch`.
            let total_origin = origin_wire_actions.len() + origin_range_actions.len();
            if total_origin > 0 {
                let mut bufs: Scratch<'_, GuardedVec<'_, u8>> = with alloc = alloc { Scratch::with_capacity(total_origin) };
                for &(_, _, len, _) in origin_wire_actions.as_slice() {
                    let mut b = GuardedVec::with_capacity_in(len, super::STORE_BUFFERS.handle());
                    b.resize(len, 0);
                    with alloc = alloc { bufs.push(b); }
                }
                for &(_, _, _, len, _) in origin_range_actions.as_slice() {
                    let mut b = GuardedVec::with_capacity_in(len, super::STORE_BUFFERS.handle());
                    b.resize(len, 0);
                    with alloc = alloc { bufs.push(b); }
                }
                let mut reads: Scratch<'_, BatchRead<'_>> = with alloc = alloc { Scratch::with_capacity(total_origin) };
                let (wire_bufs, range_bufs) = bufs.as_mut_slice().split_at_mut(origin_wire_actions.len());
                for (&(id, object, _, deadline_ns), buf) in origin_wire_actions.as_slice().iter().zip(wire_bufs.iter_mut()) {
                    with alloc = alloc { reads.push(BatchRead { id, object, at: 0, into: buf.as_mut_slice(), deadline_ns }); }
                }
                for (&(id, object, at, _, deadline_ns), buf) in origin_range_actions.as_slice().iter().zip(range_bufs.iter_mut()) {
                    with alloc = alloc { reads.push(BatchRead { id, object, at, into: buf.as_mut_slice(), deadline_ns }); }
                }
                let mut outcomes: Scratch<'_, BatchOutcome> = with alloc = alloc { Scratch::with_capacity(total_origin) };
                with alloc = alloc { outcomes.resize(total_origin, BatchOutcome { result: Err(OriginError::Unreadable), at_ns: 0 }); }
                let mut now_fn = || now_ns(clock);
                counted.read_batch(reads.as_mut_slice(), &mut now_fn, outcomes.as_mut_slice());
                drop(reads);

                // Finish any partial read cleanly and deliver verified wire/range payloads into `machine`.
                let mut replies = outcomes.as_slice().iter().zip(bufs.as_mut_slice().iter_mut());
                for (&(id, object, want_len, _), (outcome, buf)) in origin_wire_actions.as_slice().iter().zip(&mut replies) {
                    let res: Result<&[u8], OriginError> = match outcome.result {
                        Ok(mut got) => {
                            got = got.min(want_len);
                            let mut err = None;
                            while got < want_len {
                                let at = u64::try_from(got).unwrap_or(u64::MAX);
                                let deadline = now_ns(clock).saturating_add(READ_WAIT_NS);
                                let dst = &mut buf.as_mut_slice()[got..want_len];
                                match counted.read(&object, at, dst, deadline) {
                                    Ok(0) => {
                                        err = Some(OriginError::Unreadable);
                                        break;
                                    }
                                    Ok(n) => got += n.min(dst.len()),
                                    Err(e) => {
                                        err = Some(e);
                                        break;
                                    }
                                }
                            }
                            match err {
                                Some(e) => Err(e),
                                None => Ok(&buf.as_slice()[..got]),
                            }
                        }
                        Err(e) => Err(e),
                    };
                    let mut put_err: Option<TakeError> = None;
                    if let Err(pack_err) = machine.wire_received(id, res, now_ns(clock), |key, tag, payload| {
                        if put_err.is_some() {
                            return;
                        }
                        match place.put_record(Key(key), false, tag, payload) {
                            Ok(Put::Same) => already = already.saturating_add(1),
                            Ok(Put::Written) => {
                                records_written = records_written.saturating_add(1);
                                bytes_written = bytes_written.saturating_add(u64::try_from(payload.len()).unwrap_or(u64::MAX));
                            }
                            Ok(Put::Other) => keep_first_store_error(&mut put_err, TakeError::TwoValues { key }),
                            Err(e) => keep_first_store_error(&mut put_err, TakeError::Place(e)),
                        }
                    }) {
                        if let Some(later) = put_err {
                            bstd::error::ignored(later, Ignore::AfterFirstStoreError);
                        }
                        return Err(TakeError::Pack(pack_err));
                    }
                    if let Some(err) = put_err {
                        return Err(err);
                    }
                }
                for (&(id, object, base_at, want_len, _), (outcome, buf)) in origin_range_actions.as_slice().iter().zip(replies) {
                    let res: Result<&[u8], OriginError> = match outcome.result {
                        Ok(mut got) => {
                            got = got.min(want_len);
                            let mut err = None;
                            while got < want_len {
                                let at = base_at.saturating_add(u64::try_from(got).unwrap_or(u64::MAX));
                                let deadline = now_ns(clock).saturating_add(READ_WAIT_NS);
                                let dst = &mut buf.as_mut_slice()[got..want_len];
                                match counted.read(&object, at, dst, deadline) {
                                    Ok(0) => {
                                        err = Some(OriginError::Unreadable);
                                        break;
                                    }
                                    Ok(n) => got += n.min(dst.len()),
                                    Err(e) => {
                                        err = Some(e);
                                        break;
                                    }
                                }
                            }
                            match err {
                                Some(e) => Err(e),
                                None => Ok(&buf.as_slice()[..got]),
                            }
                        }
                        Err(e) => Err(e),
                    };
                    let mut put_err: Option<TakeError> = None;
                    if let Err(pack_err) = machine.range_received(id, res, now_ns(clock), |key, tag, payload| {
                        if put_err.is_some() {
                            return;
                        }
                        match place.put_record(Key(key), false, tag, payload) {
                            Ok(Put::Same) => already = already.saturating_add(1),
                            Ok(Put::Written) => {
                                records_written = records_written.saturating_add(1);
                                bytes_written = bytes_written.saturating_add(u64::try_from(payload.len()).unwrap_or(u64::MAX));
                            }
                            Ok(Put::Other) => keep_first_store_error(&mut put_err, TakeError::TwoValues { key }),
                            Err(e) => keep_first_store_error(&mut put_err, TakeError::Place(e)),
                        }
                    }) {
                        if let Some(later) = put_err {
                            bstd::error::ignored(later, Ignore::AfterFirstStoreError);
                        }
                        return Err(TakeError::Pack(pack_err));
                    }
                    if let Some(err) = put_err {
                        return Err(err);
                    }
                }
            }
        }

        if records_written > 0 {
            place.commit().map_err(TakeError::Place)?;
        }

        Ok(PackTaken {
            plan,
            stats: machine.stats,
            records: records_written,
            bytes: bytes_written,
            already,
            take_ns: now_ns(clock).saturating_sub(began),
            singleflight: None,
        })
    };

    let Some(lock) = lock else {
        return run_once(lent);
    };
    let cx = cx.ok_or_else(|| TakeError::SingleflightMissingContext)?;

    let mut scope_h = blaze_ids::Hasher::new("blaze-cli pack singleflight scope 1");
    for d in pack_digests {
        scope_h.id(d);
    }
    let (mut taken, outcome) = with_singleflight(
        cx,
        lock,
        clock,
        scope_h.finish(),
        lent,
        |local| {
            let Some(keys) = needed_keys else { return Ok(None) };
            for &key in keys {
                if local.get(&CasKey(key)).map_err(|why| TakeError::RootStore { what: "pack local check", why })?.is_none() {
                    return Ok(None);
                }
            }
            Ok(Some(PackTaken {
                plan: PackFetchPlan {
                    unique_segments: 0,
                    unique_records: 0,
                    wire_segments: 0,
                    range_segments: 0,
                    coalesced_ranges: 0,
                    planned_wire_bytes: 0,
                },
                stats: PackFetchStats::default(),
                records: 0,
                bytes: 0,
                already: u32::try_from(keys.len()).unwrap_or(u32::MAX),
                take_ns: 0,
                singleflight: None,
            }))
        },
        run_once,
    )?;
    taken.singleflight = Some(outcome);
    Ok(taken)
}

/// Fetches `pack_digests` in bounded parallel batches ([`PACK_INDEX_IN_FLIGHT`]) via
/// [`Origin::read_batch`], verifies each `BZPK` v1 pack index ONCE ([`VerifiedPackIndex::verify`],
/// parallelized across `cx` workers when >1 pack is in the batch, Rule 74), and registers them
/// into `machine` in deterministic `pack_digests` order with immediate loud error propagation.
#[expect(clippy::too_many_arguments, reason = "bounded parallel BZPK v1 pack index fetch and verification helper")]
fn fetch_and_register_pack_indices<O: Origin + ?Sized>(
    cx: Option<&Cx>,
    counted: &mut Counted<'_, O>,
    pack_digests: &[ContentId],
    effective_need: Option<&[ContentId]>,
    machine: &mut PackFetchMachine<'_>,
    clock: &Clock,
    alloc: StoreAlloc,
) -> Result<(), TakeError> {
    let batch_cap = pack_digests.len().min(PACK_INDEX_IN_FLIGHT);
    let mut pack_bufs: Scratch<'_, GuardedVec<'_, u8>> =
        with alloc = alloc { Scratch::with_capacity(batch_cap) };
    for _ in 0..batch_cap {
        with alloc = alloc { pack_bufs.push(GuardedVec::new_in(super::STORE_BUFFERS.handle())); }
    }
    let bound = usize::try_from(PACK_INDEX_MOST)
        .unwrap_or(usize::MAX - 1)
        .saturating_add(1);
    let initial_want = PACK_INDEX_INITIAL_READ.min(bound);

    let mut batch_start = 0usize;
    while batch_start < pack_digests.len() {
        let batch_end = (batch_start + PACK_INDEX_IN_FLIGHT).min(pack_digests.len());
        let Some(batch) = pack_digests.get(batch_start..batch_end) else { break };
        let batch_len = batch.len();

        // Round 0: parallel initial ranged GET of all pack indices in this batch.
        let deadline = now_ns(clock).saturating_add(READ_WAIT_NS);
        let mut reads: Scratch<'_, BatchRead<'_>> = with alloc = alloc { Scratch::with_capacity(batch_len) };
        if let Some(active_bufs) = pack_bufs.as_mut_slice().get_mut(..batch_len) {
            for (i, (&pack_digest, buf)) in batch.iter().zip(active_bufs.iter_mut()).enumerate() {
                buf.clear();
                buf.resize(initial_want, 0);
                with alloc = alloc { reads.push(BatchRead {
                    id: u32::try_from(i).unwrap_or(0),
                    object: Object::PackIndex(pack_digest),
                    at: 0,
                    into: buf.as_mut_slice(),
                    deadline_ns: deadline,
                }); }
            }
        }
        let mut outcomes: Scratch<'_, BatchOutcome> = with alloc = alloc { Scratch::with_capacity(batch_len) };
        with alloc = alloc { outcomes.resize(batch_len, BatchOutcome { result: Err(OriginError::Unreadable), at_ns: 0 }); }
        let mut now_fn = || now_ns(clock);
        counted.read_batch(reads.as_mut_slice(), &mut now_fn, outcomes.as_mut_slice());
        drop(reads);

        // Inspect round-0 outcomes in deterministic `pack_digests` order.
        let mut unfinished = [false; PACK_INDEX_IN_FLIGHT];
        let mut any_unfinished = false;
        for (i, &pack_digest) in batch.iter().enumerate() {
            let object = Object::PackIndex(pack_digest);
            let outcome = outcomes
                .as_slice()
                .get(i)
                .copied()
                .unwrap_or(BatchOutcome { result: Err(OriginError::Unreadable), at_ns: 0 });
            let got = outcome
                .result
                .map_err(|error| TakeError::Read(Unfetched::Origin { object, error }))?
                .min(initial_want);
            if let Some(buf) = pack_bufs.as_mut_slice().get_mut(i) {
                buf.truncate(got);
            }
            if got == initial_want {
                if got >= bound {
                    return Err(TakeError::TooLarge {
                        what: "the pack index's length",
                        len: u64::try_from(got).unwrap_or(u64::MAX),
                        most: PACK_INDEX_MOST,
                    });
                }
                if let Some(flag) = unfinished.get_mut(i) {
                    *flag = true;
                }
                any_unfinished = true;
            }
        }

        // Bounded continuation batch rounds for pack indices larger than `PACK_INDEX_INITIAL_READ`.
        let mut cont_round = 0usize;
        while any_unfinished {
            cont_round += 1;
            if cont_round > PACK_INDEX_CONT_ROUNDS_MOST {
                return Err(TakeError::TooLarge {
                    what: "the pack index's length",
                    len: PACK_INDEX_MOST.saturating_add(1),
                    most: PACK_INDEX_MOST,
                });
            }
            let mut old_lens = [0usize; PACK_INDEX_IN_FLIGHT];
            let mut wants = [0usize; PACK_INDEX_IN_FLIGHT];
            let mut active_indices: Scratch<'_, usize> = with alloc = alloc { Scratch::with_capacity(batch_len) };
            for i in 0..batch_len {
                if !unfinished.get(i).copied().unwrap_or(false) {
                    continue;
                }
                let at = pack_bufs.as_slice().get(i).map_or(0, |buf| buf.len());
                let want = READ_CHUNK.min(bound.saturating_sub(at));
                if want == 0 {
                    return Err(TakeError::TooLarge {
                        what: "the pack index's length",
                        len: u64::try_from(at).unwrap_or(u64::MAX),
                        most: PACK_INDEX_MOST,
                    });
                }
                if let Some(slot) = old_lens.get_mut(i) {
                    *slot = at;
                }
                if let Some(slot) = wants.get_mut(i) {
                    *slot = want;
                }
                if let Some(buf) = pack_bufs.as_mut_slice().get_mut(i) {
                    buf.resize(at + want, 0);
                }
                with alloc = alloc { active_indices.push(i); }
            }
            let cont_deadline = now_ns(clock).saturating_add(READ_WAIT_NS);
            let mut cont_reads: Scratch<'_, BatchRead<'_>> =
                with alloc = alloc { Scratch::with_capacity(active_indices.len()) };
            if let Some(active_bufs) = pack_bufs.as_mut_slice().get_mut(..batch_len) {
                for (i, (&pack_digest, buf)) in batch.iter().zip(active_bufs.iter_mut()).enumerate() {
                    if !unfinished.get(i).copied().unwrap_or(false) {
                        continue;
                    }
                    let at = old_lens.get(i).copied().unwrap_or(0);
                    let want = wants.get(i).copied().unwrap_or(0);
                    if let Some(tail) = buf.as_mut_slice().get_mut(at..at + want) {
                        with alloc = alloc { cont_reads.push(BatchRead {
                            id: u32::try_from(i).unwrap_or(0),
                            object: Object::PackIndex(pack_digest),
                            at: u64::try_from(at).unwrap_or(u64::MAX),
                            into: tail,
                            deadline_ns: cont_deadline,
                        }); }
                    }
                }
            }
            let mut cont_outcomes: Scratch<'_, BatchOutcome> =
                with alloc = alloc { Scratch::with_capacity(cont_reads.len()) };
            with alloc = alloc { cont_outcomes.resize(cont_reads.len(), BatchOutcome { result: Err(OriginError::Unreadable), at_ns: 0 }); }
            let mut cont_now = || now_ns(clock);
            counted.read_batch(cont_reads.as_mut_slice(), &mut cont_now, cont_outcomes.as_mut_slice());
            drop(cont_reads);

            any_unfinished = false;
            for (&idx, outcome) in active_indices.as_slice().iter().zip(cont_outcomes.as_slice().iter()) {
                let Some(&pack_digest) = batch.get(idx) else { continue };
                let object = Object::PackIndex(pack_digest);
                let at = old_lens.get(idx).copied().unwrap_or(0);
                let want = wants.get(idx).copied().unwrap_or(0);
                let got = outcome
                    .result
                    .map_err(|error| TakeError::Read(Unfetched::Origin { object, error }))?
                    .min(want);
                let new_len = at + got;
                if let Some(buf) = pack_bufs.as_mut_slice().get_mut(idx) {
                    buf.truncate(new_len);
                }
                if got < want {
                    if let Some(flag) = unfinished.get_mut(idx) {
                        *flag = false;
                    }
                } else if new_len >= bound {
                    return Err(TakeError::TooLarge {
                        what: "the pack index's length",
                        len: u64::try_from(new_len).unwrap_or(u64::MAX),
                        most: PACK_INDEX_MOST,
                    });
                } else {
                    any_unfinished = true;
                }
            }
        }

        // Verify all fetched pack indices in this batch ONCE (parallelized across `cx` workers
        // when >1 pack is present, Rule 74), then register in deterministic `pack_digests` order.
        let mut verify_inputs: Scratch<'_, (ContentId, &[u8])> =
            with alloc = alloc { Scratch::with_capacity(batch_len) };
        for (i, &pack_digest) in batch.iter().enumerate() {
            let bytes = pack_bufs.as_slice().get(i).map_or(&[][..], GuardedVec::as_slice);
            with alloc = alloc { verify_inputs.push((pack_digest, bytes)); }
        }
        let mut verified_slots: Scratch<'_, Option<Result<VerifiedPackIndex<'_>, Refused>>> =
            with alloc = alloc { Scratch::with_capacity(batch_len) };
        for _ in 0..batch_len {
            with alloc = alloc { verified_slots.push(None); }
        }
        if let Some(cx) = cx.filter(|_| batch_len > 1) {
            let scope = cx.scope();
            let grain = Grain::new(NonZeroUsize::MIN, TASK_FRAME);
            let mapped = par::map_into(
                cx,
                &scope,
                verify_inputs.as_slice(),
                verified_slots.as_mut_slice(),
                grain,
                |&(digest, bytes)| Some(VerifiedPackIndex::verify(bytes, digest, Namespace::PUBLIC)),
            );
            let joined = scope.join(cx);
            if mapped.is_err() || joined.is_err() {
                let object = batch.first().map_or(Object::Prefix, |&d| Object::PackIndex(d));
                return Err(TakeError::Read(Unfetched::Origin { object, error: OriginError::Unreadable }));
            }
        } else {
            for (&(digest, bytes), slot) in verify_inputs.as_slice().iter().zip(verified_slots.as_mut_slice().iter_mut()) {
                *slot = Some(VerifiedPackIndex::verify(bytes, digest, Namespace::PUBLIC));
            }
        }

        for (i, slot) in verified_slots.as_mut_slice().iter_mut().enumerate() {
            let Some(&pack_digest) = batch.get(i) else { continue };
            match slot.take() {
                Some(Ok(verified)) => machine.add_pack(verified, effective_need).map_err(TakeError::Pack)?,
                Some(Err(why)) => return Err(TakeError::Read(Unfetched::Refused(why))),
                None => {
                    return Err(TakeError::Read(Unfetched::Origin {
                        object: Object::PackIndex(pack_digest),
                        error: OriginError::Unreadable,
                    }));
                }
            }
        }

        batch_start = batch_end;
    }
    Ok(())
}

/// One verified record's slice inside [`OwnedVerifiedSegment::payloads`].
#[derive(Clone, Copy)]
struct VerifiedRecordRange {
    key: ContentId,
    tag: blaze_cas::plain::Tag,
    start: usize,
    len: usize,
}

/// Proof-carrying owned verified segment (Rule 74): can ONLY be constructed from a
/// [`VerifiedWireSegment`] whose streaming `BLPS` BLAKE3 digest and manifest row metadata have
/// already passed verification. Carries no borrowed wire slice so it crosses the bounded
/// `bstd::sync::chan::OwnedChan` safely with zero `unsafe` while releasing compressed wire buffers
/// immediately on the verifier worker.
struct OwnedVerifiedSegment {
    payloads: std::vec::Vec<u8, blaze_mem::Kept>,
    records: std::vec::Vec<VerifiedRecordRange, blaze_mem::Kept>,
}

impl OwnedVerifiedSegment {
    fn from_verified(verified: &VerifiedWireSegment<'_, blaze_mem::Kept>, kept_alloc: blaze_mem::Kept) -> OwnedVerifiedSegment {
        let mut total_bytes = 0usize;
        for (_, _, payload) in verified.iter() {
            total_bytes = total_bytes.saturating_add(payload.len());
        }
        let mut payloads: std::vec::Vec<u8, blaze_mem::Kept> = std::vec::Vec::with_capacity_in(total_bytes, kept_alloc);
        let mut records: std::vec::Vec<VerifiedRecordRange, blaze_mem::Kept> =
            std::vec::Vec::with_capacity_in(verified.len(), kept_alloc);
        for (key, tag, payload) in verified.iter() {
            let start = payloads.len();
            payloads.extend_from_slice(payload);
            records.push(VerifiedRecordRange { key, tag, start, len: payload.len() });
        }
        OwnedVerifiedSegment { payloads, records }
    }

    fn iter(&self) -> impl Iterator<Item = (ContentId, blaze_cas::plain::Tag, &[u8])> + '_ {
        self.records.as_slice().iter().filter_map(|rec| {
            let end = rec.start.checked_add(rec.len)?;
            let payload = self.payloads.as_slice().get(rec.start..end)?;
            Some((rec.key, rec.tag, payload))
        })
    }
}

/// Message delivered from one wave's verifier task through the bounded `store.take.verified` channel.
struct VerifiedWaveMsg {
    wave_idx: usize,
    wave_end: usize,
    verify_ns: u64,
    outcome: Result<std::vec::Vec<OwnedVerifiedSegment, blaze_mem::Kept>, (Object, SegmentWhy)>,
}

/// Linear handle for one in-flight wave verifier task.
struct PendingWave<'s> {
    wave_idx: usize,
    first_obj: Object,
    task: bstd::task::Task<'s, ()>,
}

/// Deterministic test-only overlap probe verifying that wave `k+1` fetch runs concurrently while
/// wave `k` BLAKE3 verification executes on a worker thread.
#[cfg(test)]
struct OverlapProbe {
    verify_in_flight: core::sync::atomic::AtomicUsize,
    verify_waves_entered: core::sync::atomic::AtomicUsize,
    hold_wave0_verify: core::sync::atomic::AtomicBool,
    fetch_wave1_started: core::sync::atomic::AtomicBool,
    overlap_observed: core::sync::atomic::AtomicBool,
}

#[cfg(test)]
struct VerifyProbeGuard<'a>(&'a OverlapProbe);

#[cfg(test)]
impl Drop for VerifyProbeGuard<'_> {
    fn drop(&mut self) {
        self.0.verify_in_flight.fetch_sub(1, core::sync::atomic::Ordering::Release);
    }
}

#[cfg(test)]
impl OverlapProbe {
    fn new(hold_wave0_verify: bool) -> OverlapProbe {
        OverlapProbe {
            verify_in_flight: core::sync::atomic::AtomicUsize::new(0),
            verify_waves_entered: core::sync::atomic::AtomicUsize::new(0),
            hold_wave0_verify: core::sync::atomic::AtomicBool::new(hold_wave0_verify),
            fetch_wave1_started: core::sync::atomic::AtomicBool::new(false),
            overlap_observed: core::sync::atomic::AtomicBool::new(false),
        }
    }

    fn enter_verify(&self, wave_idx: usize, clock: &Clock) -> VerifyProbeGuard<'_> {
        self.verify_in_flight.fetch_add(1, core::sync::atomic::Ordering::AcqRel);
        self.verify_waves_entered.fetch_add(1, core::sync::atomic::Ordering::AcqRel);
        if wave_idx == 0 && self.hold_wave0_verify.load(core::sync::atomic::Ordering::Acquire) {
            // Bounded wait (2 s max) so a broken wave-barrier regression fails fast instead of hanging (Rule 18).
            let deadline = now_ns(clock).saturating_add(2_000_000_000);
            let mut spins = 0u32;
            while !self.fetch_wave1_started.load(core::sync::atomic::Ordering::Acquire) {
                spins = spins.saturating_add(1);
                if spins > 2_000_000 || now_ns(clock) >= deadline {
                    break;
                }
                std::thread::yield_now();
            }
        }
        VerifyProbeGuard(self)
    }
}

/// Validates declared row lengths, optionally fetches advertised segments from a verified LAN
/// `blaze peer`, and downloads all remaining wave segments via [`Origin::read_batch`].
#[expect(clippy::too_many_arguments, reason = "wave fetch helper with explicit origin, peer, clock, and allocators")]
fn fetch_wave_bytes<O: Origin + ?Sized>(
    origin: &mut Counted<'_, O>,
    set: &ContentId,
    generation: u64,
    wave_start: usize,
    wave_rows: &[blaze_remote::read::form::Row],
    clock: &Clock,
    lan: Option<(&Cx, LanSegzPeer<'_>)>,
    taken: &mut Taken,
    kept_alloc: blaze_mem::Kept,
    alloc: StoreAlloc,
) -> Result<
    (
        std::vec::Vec<Option<OwnedVerifiedSegment>, blaze_mem::Kept>,
        std::vec::Vec<(usize, blaze_remote::read::form::Row, std::vec::Vec<u8, blaze_mem::Kept>), blaze_mem::Kept>,
    ),
    TakeError,
> {
    let wave_len = wave_rows.len();

    // Validate every row's declared lengths BEFORE allocating or fetching any bytes.
    let mut wire_lens: Scratch<'_, usize> = with alloc = alloc { Scratch::with_capacity(wave_len) };
    for row in wave_rows {
        if row.len > SEGMENT_TAKEN_MOST {
            return Err(TakeError::TooLarge { what: "a segment's length", len: row.len, most: SEGMENT_TAKEN_MOST });
        }
        if row.wire_len > SEGMENT_TAKEN_MOST {
            return Err(TakeError::TooLarge { what: "a wire segment's length", len: row.wire_len, most: SEGMENT_TAKEN_MOST });
        }
        let wire_len = usize::try_from(row.wire_len)
            .map_err(|_| TakeError::TooLarge { what: "a wire segment's length", len: row.wire_len, most: SEGMENT_TAKEN_MOST })?;
        with alloc = alloc { wire_lens.push(wire_len); }
    }

    // Optional LAN `blaze peer` P2P `BZS1` acceleration (zero-trust: full canonical BLPS BLAKE3
    // digest + `Namespace::PUBLIC` + row metadata verified BEFORE acceptance).
    let mut lan_owned: std::vec::Vec<Option<OwnedVerifiedSegment>, blaze_mem::Kept> =
        std::vec::Vec::with_capacity_in(wave_len, kept_alloc);
    for _ in 0..wave_len {
        lan_owned.push(None);
    }
    let mut lan_hit_mask = 0u32;
    if let Some((cx, lan_cfg)) = lan.filter(|_| taken.peer.asks() && !wave_rows.is_empty()) {
        let mut digests: Scratch<'_, ContentId> = with alloc = alloc { Scratch::with_capacity(wave_len) };
        for row in wave_rows {
            with alloc = alloc { digests.push(row.segment); }
        }
        let (nonce, port_seed) = lan_probe_seeds(set, generation, wave_start, now_ns(clock));
        let probed = crate::peer::probe_lan_segz(cx, lan_cfg.net, clock, nonce, port_seed, lan_cfg.targets, digests.as_slice(), lan_cfg.wait);
        if let Some((peer_addr, peer_mask)) = taken.peer.after_probe(probed, lan_cfg.wait) {
            let mut lan_wire_bufs: Scratch<'_, blaze_own::Vec<u8, blaze_mem::Kept>> =
                with alloc = alloc { Scratch::with_capacity(wave_len) };
            for _ in 0..wave_len {
                with alloc = alloc { lan_wire_bufs.push(blaze_own::Vec::new_in(kept_alloc)); }
            }
            let mut lan_decoded: Scratch<'_, Option<VerifiedWireSegment<'_, blaze_mem::Kept>>> =
                with alloc = alloc { Scratch::with_capacity(wave_len) };
            for _ in 0..wave_len {
                with alloc = alloc { lan_decoded.push(None); }
            }
            let verifying_lan = now_ns(clock);
            let wave = fetch_wave_from_lan_peer(
                cx,
                lan_cfg.net,
                clock,
                peer_addr,
                peer_mask,
                wave_rows,
                lan_wire_bufs.as_mut_slice(),
                lan_decoded.as_mut_slice(),
                &mut lan_hit_mask,
                kept_alloc,
                alloc,
            );
            for (slot_out, decoded_opt) in lan_owned.as_mut_slice().iter_mut().zip(lan_decoded.as_slice().iter()) {
                if let Some(verified) = decoded_opt {
                    *slot_out = Some(OwnedVerifiedSegment::from_verified(verified, kept_alloc));
                }
            }
            taken.verify_ns = taken.verify_ns.saturating_add(now_ns(clock).saturating_sub(verifying_lan));
            taken.peer.served(wave);
        }
    }

    // Parallel wave download of remaining `segz-<digest>` wire segments via `Origin::read_batch`.
    let mut origin_items: std::vec::Vec<(usize, blaze_remote::read::form::Row, std::vec::Vec<u8, blaze_mem::Kept>), blaze_mem::Kept> =
        std::vec::Vec::with_capacity_in(wave_len, kept_alloc);
    for (i, row) in wave_rows.iter().enumerate() {
        let lan_hit = u32::try_from(i)
            .ok()
            .map_or(false, |bit| bit < 32 && (lan_hit_mask & (1u32 << bit)) != 0);
        if lan_hit {
            continue;
        }
        let wire_len = wire_lens.as_slice().get(i).copied().unwrap_or(0);
        let mut buf: std::vec::Vec<u8, blaze_mem::Kept> = std::vec::Vec::with_capacity_in(wire_len, kept_alloc);
        buf.resize(wire_len, 0);
        origin_items.push((i, *row, buf));
    }

    if !origin_items.is_empty() {
        let deadline = now_ns(clock).saturating_add(READ_WAIT_NS);
        let mut reads: Scratch<'_, BatchRead<'_>> = with alloc = alloc { Scratch::with_capacity(origin_items.len()) };
        for (i, row, buf) in origin_items.as_mut_slice().iter_mut() {
            with alloc = alloc { reads.push(BatchRead {
                id: u32::try_from(*i).unwrap_or(0),
                object: Object::SegmentWire(row.segment),
                at: 0,
                into: buf.as_mut_slice(),
                deadline_ns: deadline,
            }); }
        }
        let mut outcomes: Scratch<'_, BatchOutcome> = with alloc = alloc { Scratch::with_capacity(reads.len()) };
        with alloc = alloc { outcomes.resize(reads.len(), BatchOutcome { result: Err(OriginError::Unreadable), at_ns: 0 }); }
        let mut now_fn = || now_ns(clock);
        origin.read_batch(reads.as_mut_slice(), &mut now_fn, outcomes.as_mut_slice());
        drop(reads);

        // Check outcomes in row order; finish any partial read cleanly or fail by name.
        for ((_, row, buf), outcome) in origin_items.as_mut_slice().iter_mut().zip(outcomes.as_slice().iter()) {
            let object = Object::SegmentWire(row.segment);
            let wire_len = buf.len();
            let mut got = outcome
                .result
                .map_err(|error| TakeError::Read(Unfetched::Origin { object, error }))?
                .min(wire_len);
            if got == 0 && wire_len > 0 {
                return Err(TakeError::Read(Unfetched::Short { object, got: 0, wanted: row.wire_len }));
            }
            while got < wire_len {
                let Some(tail) = buf.as_mut_slice().get_mut(got..wire_len) else { break };
                let at_u64 = u64::try_from(got).unwrap_or(u64::MAX);
                let n = read_at(origin, object, at_u64, tail, clock)?;
                if n == 0 {
                    return Err(TakeError::Read(Unfetched::Short { object, got: at_u64, wanted: row.wire_len }));
                }
                got += n;
            }
        }
    }

    Ok((lan_owned, origin_items))
}

/// Verifies every origin-fetched segment in one wave via streaming BLAKE3 (`verify_wave_segment`,
/// fanned out across `cx` workers when >1 segment is present), wraps verified outputs into
/// proof-carrying [`OwnedVerifiedSegment`]s, merges with already-verified LAN hits in exact
/// manifest row order, and drops all raw compressed wire buffers before returning.
fn verify_wave_owned(
    cx: &Cx,
    wave_len: usize,
    mut lan_owned: std::vec::Vec<Option<OwnedVerifiedSegment>, blaze_mem::Kept>,
    origin_items: std::vec::Vec<(usize, blaze_remote::read::form::Row, std::vec::Vec<u8, blaze_mem::Kept>), blaze_mem::Kept>,
    kept_alloc: blaze_mem::Kept,
) -> Result<std::vec::Vec<OwnedVerifiedSegment, blaze_mem::Kept>, (Object, SegmentWhy)> {
    if !origin_items.is_empty() {
        let erased = blaze_own::Erased::new(kept_alloc);
        let mut origin_results = GuardedVec::with_capacity_in(origin_items.len(), erased.handle());
        for _ in 0..origin_items.len() {
            origin_results.push(None);
        }
        if origin_items.len() > 1 {
            let scope = cx.scope();
            let grain = Grain::new(NonZeroUsize::MIN, TASK_FRAME);
            let mapped = par::map_into(
                cx,
                &scope,
                origin_items.as_slice(),
                origin_results.as_mut_slice(),
                grain,
                |(_, row, wire)| {
                    Some(
                        verify_wave_segment(row, wire.as_slice(), kept_alloc)
                            .map(|verified| OwnedVerifiedSegment::from_verified(&verified, kept_alloc)),
                    )
                },
            );
            let joined = scope.join(cx);
            if mapped.is_err() || joined.is_err() {
                let object = origin_items
                    .as_slice()
                    .first()
                    .map_or(Object::Prefix, |(_, row, _)| Object::SegmentWire(row.segment));
                return Err((object, SegmentWhy::NotItsRow));
            }
        } else if let (Some((_, row, wire)), Some(slot)) = (origin_items.as_slice().first(), origin_results.as_mut_slice().first_mut()) {
            *slot = Some(
                verify_wave_segment(row, wire.as_slice(), kept_alloc)
                    .map(|verified| OwnedVerifiedSegment::from_verified(&verified, kept_alloc)),
            );
        }

        for ((idx, row, _), slot) in origin_items.as_slice().iter().zip(origin_results.as_mut_slice().iter_mut()) {
            let object = Object::SegmentWire(row.segment);
            match slot.take() {
                Some(Ok(owned)) => {
                    if let Some(target) = lan_owned.as_mut_slice().get_mut(*idx) {
                        *target = Some(owned);
                    }
                }
                Some(Err(why)) => return Err((object, why)),
                None => return Err((object, SegmentWhy::NotItsRow)),
            }
        }
    }

    let mut out: std::vec::Vec<OwnedVerifiedSegment, blaze_mem::Kept> = std::vec::Vec::with_capacity_in(wave_len, kept_alloc);
    for slot in lan_owned.as_mut_slice().iter_mut() {
        let Some(owned) = slot.take() else {
            return Err((Object::Prefix, SegmentWhy::NotItsRow));
        };
        out.push(owned);
    }
    Ok(out)
}

/// Single-threaded twin of [`verify_wave_owned`] used when `take_counted` has no `Cx`.
fn verify_wave_owned_serial(
    wave_len: usize,
    mut lan_owned: std::vec::Vec<Option<OwnedVerifiedSegment>, blaze_mem::Kept>,
    origin_items: std::vec::Vec<(usize, blaze_remote::read::form::Row, std::vec::Vec<u8, blaze_mem::Kept>), blaze_mem::Kept>,
    kept_alloc: blaze_mem::Kept,
) -> Result<std::vec::Vec<OwnedVerifiedSegment, blaze_mem::Kept>, (Object, SegmentWhy)> {
    for (idx, row, wire) in origin_items.as_slice() {
        let object = Object::SegmentWire(row.segment);
        let verified = verify_wave_segment(row, wire.as_slice(), kept_alloc).map_err(|why| (object, why))?;
        let owned = OwnedVerifiedSegment::from_verified(&verified, kept_alloc);
        if let Some(target) = lan_owned.as_mut_slice().get_mut(*idx) {
            *target = Some(owned);
        }
    }
    let mut out: std::vec::Vec<OwnedVerifiedSegment, blaze_mem::Kept> = std::vec::Vec::with_capacity_in(wave_len, kept_alloc);
    for slot in lan_owned.as_mut_slice().iter_mut() {
        let Some(owned) = slot.take() else {
            return Err((Object::Prefix, SegmentWhy::NotItsRow));
        };
        out.push(owned);
    }
    Ok(out)
}

/// Puts every verified record of one wave into `place` in exact manifest row order (enforcing
/// `SuiteReceipt` pre-put checks before any bytes reach `place.put_record`), coalescing at most
/// one commit per intermediate wave.
#[expect(clippy::too_many_arguments, reason = "verified wave store-put stage with explicit place, target, and tally")]
fn put_verified_wave<D: Driver>(
    verified_segs: &[OwnedVerifiedSegment],
    wave_end: usize,
    total_rows: usize,
    target: TakeTarget<'_>,
    lent: &Lent<D, StoreAlloc>,
    place: &mut PlainPlace<'_, D>,
    kept: &mut blaze_own::cap::Vec<CasKey>,
    receipt_verify: &mut ReceiptVerifyState,
    taken: &mut Taken,
    plant: TakePlant,
    alloc: StoreAlloc,
) -> Result<(), TakeError> {
    let _ = (lent, plant, alloc);
    for verified in verified_segs {
        if let TakeTarget::TestReceipt { expected_suite_cert, .. } = target {
            for (key, tag, payload) in verified.iter() {
                verify_test_receipt_record(key, tag, payload, &expected_suite_cert, receipt_verify)?;
            }
        }
        for (key, tag, payload) in verified.iter() {
            #[cfg(test)]
            if plant.stop_after == Some(taken.records + taken.already) {
                return Err(TakeError::Stopped);
            }
            match place.put_record(Key(key), false, tag, payload).map_err(TakeError::Place)? {
                Put::Same => taken.already += 1,
                Put::Written => {
                    taken.records += 1;
                    taken.bytes += u64::try_from(payload.len()).unwrap_or(u64::MAX);
                }
                Put::Other => return Err(TakeError::TwoValues { key }),
            }
            with alloc = alloc { kept.push(CasKey(key)); }
        }
        #[cfg(test)]
        if plant.root_each_segment {
            place.commit().map_err(TakeError::Place)?;
            let mut so_far: Scratch<'_, CasKey> = with alloc = alloc { Scratch::with_capacity(kept.len()) };
            with alloc = alloc { so_far.extend_from_slice(kept.as_slice()); }
            so_far.as_mut_slice().sort_unstable();
            so_far.dedup();
            if let TakeTarget::Toolchain(toolchain) = target {
                roots::keep_toolchain(lent, toolchain, so_far.as_slice(), &[]).map_err(TakeError::Root)?;
            }
            place.commit().map_err(TakeError::Place)?;
        }
    }
    // Coalesce commits: at most ONE commit per intermediate wave (no root names them yet),
    // letting the final wave ride step 3's single atomic commit with the root & floor.
    if wave_end < total_rows {
        place.commit().map_err(TakeError::Place)?;
    }
    Ok(())
}

/// Joins one in-flight wave verifier task (Rule 20: fails immediately on worker panic without
/// blocking on the channel), retrieves its [`VerifiedWaveMsg`] in strict FIFO wave order
/// (stashing at most one out-of-order next wave), and puts its verified records into `place`.
#[expect(clippy::too_many_arguments, reason = "bounded FIFO pipeline wave drain stage")]
fn drain_wave<D: Driver>(
    cx: &Cx,
    pending: PendingWave<'_>,
    stashed_next: &mut Option<VerifiedWaveMsg>,
    verified_chan: &chan::OwnedChan<VerifiedWaveMsg, blaze_mem::Kept>,
    total_rows: usize,
    target: TakeTarget<'_>,
    lent: &Lent<D, StoreAlloc>,
    place: &mut PlainPlace<'_, D>,
    kept: &mut blaze_own::cap::Vec<CasKey>,
    receipt_verify: &mut ReceiptVerifyState,
    taken: &mut Taken,
    plant: TakePlant,
    alloc: StoreAlloc,
) -> Result<(), TakeError> {
    let PendingWave { wave_idx: expected_idx, first_obj, task } = pending;
    if task.join(cx).is_err() {
        return Err(TakeError::Segment { object: first_obj, why: SegmentWhy::NotItsRow });
    }

    let mut matched: Option<VerifiedWaveMsg> = None;
    if let Some(stashed) = stashed_next.take() {
        if stashed.wave_idx == expected_idx {
            matched = Some(stashed);
        } else {
            *stashed_next = Some(stashed);
        }
    }
    if matched.is_none() {
        // Bounded to `PIPELINE_IN_FLIGHT` receives: at most one next wave can overtake `expected_idx`.
        for _ in 0..PIPELINE_IN_FLIGHT {
            let Ok(msg) = verified_chan.recv(cx) else {
                return Err(TakeError::Segment { object: first_obj, why: SegmentWhy::NotItsRow });
            };
            if msg.wave_idx == expected_idx {
                matched = Some(msg);
                break;
            }
            *stashed_next = Some(msg);
        }
    }

    let Some(msg) = matched else {
        return Err(TakeError::Segment { object: first_obj, why: SegmentWhy::NotItsRow });
    };
    taken.verify_ns = taken.verify_ns.saturating_add(msg.verify_ns);
    let verified_segs = msg.outcome.map_err(|(object, why)| TakeError::Segment { object, why })?;
    put_verified_wave(
        verified_segs.as_slice(),
        msg.wave_end,
        total_rows,
        target,
        lent,
        place,
        kept,
        receipt_verify,
        taken,
        plant,
        alloc,
    )
}

#[cfg(test)]
#[expect(clippy::too_many_arguments, reason = "test-only entry point exposing Cx and OverlapProbe for pipeline overlap tests")]
fn take_from_observed<D: Driver, O: Origin + ?Sized>(
    cx: Option<&Cx>,
    origin: &mut O,
    keys: &[PublicKey],
    set: ContentId,
    lent: &Lent<D, StoreAlloc>,
    toolchain: ToolchainId,
    clock: &Clock,
    plant: TakePlant,
    probe: Option<&OverlapProbe>,
) -> Result<Taken, TakeError> {
    let ledger = Ledger::new(*lent.alloc());
    let began = now_ns(clock);
    let wall = clock.wall().as_ns();
    let seen = published::seen(lent, &set).map_err(TakeError::Published)?;
    let rooted = lent.root_named(RootName::toolchain(toolchain).as_str());
    let mut taken = Taken {
        set,
        generation: seen.generation,
        how: How::Current,
        records: 0,
        bytes: 0,
        already: 0,
        take_ns: 0,
        verify_ns: 0,
        head_reads: 0,
        reads: 0,
        peer: PeerUse::NotTried,
    };
    if rooted.is_some() && seen.generation > 0 && wall >= seen.asked_wall_ns && wall - seen.asked_wall_ns < FRESH_NS {
        taken.how = How::Fresh { asked_ago_ns: wall - seen.asked_wall_ns };
        return Ok(taken);
    }
    let mut counted = Counted { origin, heads: 0, reads: 0 };
    let result = take_counted(
        cx,
        &mut counted,
        keys,
        &ledger,
        set,
        lent,
        TakeTarget::Toolchain(toolchain),
        clock,
        None,
        plant,
        probe,
        (seen.generation, wall, rooted),
        &mut taken,
    );
    taken.head_reads = counted.heads;
    taken.reads = counted.reads;
    taken.take_ns = now_ns(clock).saturating_sub(began);
    result.map(|()| taken)
}

#[expect(clippy::too_many_arguments, reason = "the take's edge, its counted origin, optional LAN peer, and its tally")]
fn take_counted<D: Driver, O: Origin + ?Sized>(
    cx: Option<&Cx>,
    origin: &mut Counted<'_, O>,
    keys: &[PublicKey],
    ledger: &Ledger<'_>,
    set: ContentId,
    lent: &Lent<D, StoreAlloc>,
    target: TakeTarget<'_>,
    clock: &Clock,
    lan_peer: Option<LanSegzPeer<'_>>,
    plant: TakePlant,
    #[cfg(test)] probe: Option<&OverlapProbe>,
    (floor, wall, rooted): (u64, u64, Option<CasKey>),
    taken: &mut Taken,
) -> Result<(), TakeError> {
    // The plant is read in a test alone.
    let _ = plant;
    let refused = |why: Refused| TakeError::Read(Unfetched::Refused(why));
    let alloc = *lent.alloc();
    let mut place = PlainPlace::new(lent, false);
    let mut bytes = with alloc = alloc { Scratch::new() };
    let map_existing = |place: &PlainPlace<'_, D>| -> Result<(), TakeError> {
        // Map any existing local segments within `GRACE_NS` before potentially multi-read origin
        // prefix and segment fetches can run past the grace window and trip `LATE_MAP` (rule 54).
        match cx {
            Some(cx) => place.map_all_par_for_maintenance(&super::CxPar::new(cx)),
            None => place.map_all_for_maintenance(),
        }
        .map_err(TakeError::Place)
    };
    #[cfg(test)]
    let map_before_prefix = !plant.map_after_prefix;
    #[cfg(not(test))]
    let map_before_prefix = true;
    // 1. Head + prefix:
    //    - On an already-rooted home past the freshness window, ask the 192-byte Head first so
    //      `How::Current` transfers zero prefix bytes.
    //    - On a fresh or unrooted home, fetch `Object::Prefix` directly in 1 RTT and parse its
    //      leading `HEAD_LEN` bytes as `Head` (1 Ed25519 verification, rule 74).
    let (head, checked) = if let Some(pinned) = rooted.filter(|_| floor > 0) {
        let mut head_bytes = [0u8; HEAD_LEN + 1];
        let n = read_at(origin, Object::Head, 0, &mut head_bytes, clock)?;
        let head = Head::decode(&head_bytes[..n], Namespace::PUBLIC, &SetCheck { set, keys, seen: floor, ledger }).map_err(refused)?;
        let mut checked = [0u8; HEAD_LEN];
        checked.copy_from_slice(&head_bytes[..HEAD_LEN]);
        if head.generation == floor {
            target.verify_cached(lent, pinned)?;
            published::keep_floor(&mut place, &set, floor, wall).map_err(TakeError::Published)?;
            place.commit().map_err(TakeError::Place)?;
            taken.how = How::Current;
            return Ok(());
        }
        if map_before_prefix {
            map_existing(&place)?;
        }
        read_to_end(origin, Object::Prefix, PREFIX_MOST, &mut bytes, clock, alloc)?;
        if bytes.as_slice().get(..HEAD_LEN) != Some(checked.as_slice()) {
            return Err(TakeError::Moved);
        }
        (head, checked)
    } else {
        if map_before_prefix {
            map_existing(&place)?;
        }
        read_to_end(origin, Object::Prefix, PREFIX_MOST, &mut bytes, clock, alloc)?;
        let head_slice = bytes.as_slice().get(..HEAD_LEN).unwrap_or(bytes.as_slice());
        let head = Head::decode(head_slice, Namespace::PUBLIC, &SetCheck { set, keys, seen: floor, ledger }).map_err(refused)?;
        let mut checked = [0u8; HEAD_LEN];
        checked.copy_from_slice(head_slice);
        (head, checked)
    };
    let prefixed = decode_prefix(bytes.as_slice(), PREFIX_MOST, Namespace::PUBLIC, &SameHead(&checked), alloc).map_err(refused)?;
    let records_named = prefixed.rows.iter().map(|row| u64::from(row.count)).sum::<u64>();
    if records_named > RECORDS_TAKEN_MOST {
        return Err(TakeError::TooLarge { what: "the set's records", len: records_named, most: RECORDS_TAKEN_MOST });
    }
    let bytes_named = prefixed.rows.iter().map(|row| row.len).sum::<u64>();
    if bytes_named > BYTES_TAKEN_MOST {
        return Err(TakeError::TooLarge { what: "the set's segments' bytes", len: bytes_named, most: BYTES_TAKEN_MOST });
    }
    drop(bytes);
    // 2. Segments fetched in bounded parallel waves (`SEGMENT_IN_FLIGHT = 16`) through a bounded
    //    overlapped pipeline (`PIPELINE_IN_FLIGHT = 2`, `bstd::sync::chan::owned` +
    //    `scope.may_overlap`, Rules 18, 20, 74): wave `k+1` downloads via `Origin::read_batch`
    //    concurrently while worker threads BLAKE3-verify wave `k`, and verified wave `k` puts into
    //    `place` concurrently while wave `k+1` verifies. ZERO unverified bytes can ever reach
    //    `place.put_record` (enforced by the proof type `OwnedVerifiedSegment`).
    let records_cap = usize::try_from(records_named).unwrap_or(0);
    let mut kept: Scratch<'_, CasKey> = with alloc = alloc { Scratch::with_capacity(records_cap) };
    let mut receipt_verify = ReceiptVerifyState::default();
    let kept_alloc = blaze_mem::Kept(blaze_mem::Tag::Store);

    // The peer's route, stated before the first wave ([`PeerUse`]).
    #[cfg(test)]
    let skip_lan = plant.unverified;
    #[cfg(not(test))]
    let skip_lan = false;
    let lan = match (cx, lan_peer) {
        (Some(cx), Some(lan)) if !skip_lan => {
            taken.peer = PeerUse::Unasked;
            Some((cx, lan))
        }
        (None, _) | (Some(_), None) | (Some(_), Some(_)) => {
            taken.peer = PeerUse::NotTried;
            None
        }
    };

    let rows = prefixed.rows.as_slice();
    #[cfg(test)]
    if plant.map_after_prefix && !rows.is_empty() {
        map_existing(&place)?;
    }

    // Planted-bug test path: unverified decode without BLAKE3 digest verification.
    #[cfg(test)]
    let ran_unverified = if plant.unverified {
        let _ = probe;
        let mut wave_start = 0usize;
        let mut segment: blaze_own::Vec<u8, StoreAlloc> = blaze_own::Vec::new_in(alloc);
        while wave_start < rows.len() {
            let wave_end = (wave_start + SEGMENT_IN_FLIGHT).min(rows.len());
            let Some(wave_rows) = rows.get(wave_start..wave_end) else { break };
            let (_, origin_items) = fetch_wave_bytes(origin, &set, head.generation, wave_start, wave_rows, clock, None, taken, kept_alloc, alloc)?;
            for (_, row, wire_buf) in origin_items.as_slice() {
                let object = Object::SegmentWire(row.segment);
                decode_wire_segment(wire_buf.as_slice(), row.len, &mut segment, alloc).map_err(|why| TakeError::Segment { object, why: SegmentWhy::Wire(why) })?;
                let len = segment.len();
                let verifying = now_ns(clock);
                let Some(described) = (len >= HEADER + blaze_cas::plain::FOOTER)
                    .then(|| blaze_cas::plain::describe(&segment[..HEADER], &segment[len - blaze_cas::plain::FOOTER..], u64::try_from(len).unwrap_or(u64::MAX)))
                    .flatten()
                else {
                    return Err(TakeError::Segment { object, why: SegmentWhy::NotItsRow });
                };
                taken.verify_ns = taken.verify_ns.saturating_add(now_ns(clock).saturating_sub(verifying));
                if described.digest != row.segment || described.count != row.count || described.index_at != row.index_at || described.namespace != Namespace::PUBLIC {
                    return Err(TakeError::Segment { object, why: SegmentWhy::NotItsRow });
                }
                let index_at = usize::try_from(described.index_at).map_err(|_| TakeError::Segment { object, why: SegmentWhy::NotItsRow })?;
                for idx in 0..usize::try_from(described.count).unwrap_or(0) {
                    let at = index_at + idx * ENTRY;
                    let entry_at = u64::try_from(at).unwrap_or(u64::MAX);
                    let bad = |what| TakeError::Segment { object, why: SegmentWhy::Entry { what, at: entry_at } };
                    let entry = segment.get(at..at + ENTRY).ok_or_else(|| bad("past the segment's end")).and_then(|b| Entry::decode(b).map_err(bad))?;
                    let end = entry.at.checked_add(u64::from(entry.len)).filter(|end| entry.at >= u64::try_from(HEADER).unwrap_or(128) && *end <= described.index_at).ok_or_else(|| bad("its record is outside the payloads"))?;
                    let start_u = usize::try_from(entry.at).map_err(|_| bad("offset overflow"))?;
                    let end_u = usize::try_from(end).map_err(|_| bad("end overflow"))?;
                    let payload = segment.get(start_u..end_u).ok_or_else(|| bad("payload slice"))?;
                    if plant.stop_after == Some(taken.records + taken.already) {
                        return Err(TakeError::Stopped);
                    }
                    match place.put_record(Key(entry.key), false, entry.tag, payload).map_err(TakeError::Place)? {
                        Put::Same => taken.already += 1,
                        Put::Written => {
                            taken.records += 1;
                            taken.bytes += u64::from(entry.len);
                        }
                        Put::Other => return Err(TakeError::TwoValues { key: entry.key }),
                    }
                    with alloc = alloc { kept.push(CasKey(entry.key)); }
                }
                if plant.root_each_segment {
                    place.commit().map_err(TakeError::Place)?;
                    let mut so_far: Scratch<'_, CasKey> = with alloc = alloc { Scratch::with_capacity(kept.len()) };
                    with alloc = alloc { so_far.extend_from_slice(kept.as_slice()); }
                    so_far.as_mut_slice().sort_unstable();
                    so_far.dedup();
                    if let TakeTarget::Toolchain(toolchain) = target {
                        roots::keep_toolchain(lent, toolchain, so_far.as_slice(), &[]).map_err(TakeError::Root)?;
                    }
                    place.commit().map_err(TakeError::Place)?;
                }
            }
            if wave_end < rows.len() {
                place.commit().map_err(TakeError::Place)?;
            }
            wave_start = wave_end;
        }
        true
    } else {
        false
    };
    #[cfg(not(test))]
    let ran_unverified = false;

    if !ran_unverified && !rows.is_empty() {
        if let Some(cx) = cx {
            let Some(cap) = NonZeroUsize::new(PIPELINE_IN_FLIGHT) else {
                return Err(TakeError::TooLarge { what: "pipeline capacity", len: 0, most: 1 });
            };
            let verified_chan: chan::OwnedChan<VerifiedWaveMsg, blaze_mem::Kept> =
                chan::owned("store.take.verified", cap, kept_alloc);
            let verified_chan_ref = &verified_chan;
            let scope = cx.scope();
            let mut in_flight: Option<PendingWave<'_>> = None;
            let mut stashed_next: Option<VerifiedWaveMsg> = None;
            let mut pipeline_res: Result<(), TakeError> = Ok(());

            let mut wave_start = 0usize;
            let mut wave_idx = 0usize;
            while wave_start < rows.len() {
                let wave_end = (wave_start + SEGMENT_IN_FLIGHT).min(rows.len());
                let Some(wave_rows) = rows.get(wave_start..wave_end) else { break };
                let wave_len = wave_rows.len();

                // Stage 1 (Fetch wave `wave_idx`): runs concurrently on main thread while worker
                // threads BLAKE3-verify wave `wave_idx - 1` (`in_flight`).
                let (lan_owned, origin_items) = match fetch_wave_bytes(
                    origin,
                    &set,
                    head.generation,
                    wave_start,
                    wave_rows,
                    clock,
                    lan,
                    taken,
                    kept_alloc,
                    alloc,
                ) {
                    Ok(pair) => pair,
                    Err(err) => {
                        pipeline_res = Err(err);
                        break;
                    }
                };

                // Stage 2 (Verify wave `wave_idx`): spawned immediately onto `scope.may_overlap`
                // while bounded channel (`PIPELINE_IN_FLIGHT = 2`) has guaranteed room.
                let first_obj = wave_rows.first().map_or(Object::Prefix, |r| Object::SegmentWire(r.segment));
                let cur_wave_idx = wave_idx;
                let task = scope.may_overlap("take-verify-wave", TASK_FRAME, move |wcx| -> Result<(), &'static str> {
                    #[cfg(test)]
                    let _probe_guard = probe.map(|p| p.enter_verify(cur_wave_idx, clock));
                    let verifying = now_ns(clock);
                    let outcome = verify_wave_owned(wcx, wave_len, lan_owned, origin_items, kept_alloc);
                    let elapsed_ns = now_ns(clock).saturating_sub(verifying);
                    let msg = VerifiedWaveMsg {
                        wave_idx: cur_wave_idx,
                        wave_end,
                        verify_ns: elapsed_ns,
                        outcome,
                    };
                    verified_chan_ref
                        .send(wcx, msg)
                        .map_err(|_| "store.take.verified channel closed or stopped")
                });
                let new_pending = PendingWave { wave_idx: cur_wave_idx, first_obj, task };

                // Stage 3 (Drain & Put wave `wave_idx - 1`): runs concurrently while worker
                // threads BLAKE3-verify `new_pending` (wave `wave_idx`). Move `in_flight` directly
                // (never `.take()`) so MIR emits zero drop glue on the linear `Task`.
                let old = in_flight;
                in_flight = Some(new_pending);
                if let Some(old) = old {
                    if let Err(err) = drain_wave(
                        cx,
                        old,
                        &mut stashed_next,
                        verified_chan_ref,
                        rows.len(),
                        target,
                        lent,
                        &mut place,
                        &mut kept,
                        &mut receipt_verify,
                        taken,
                        plant,
                        alloc,
                    ) {
                        pipeline_res = Err(err);
                        break;
                    }
                }

                wave_start = wave_end;
                wave_idx += 1;
            }

            let leftover = if pipeline_res.is_ok() {
                if let Some(last) = in_flight {
                    if let Err(err) = drain_wave(
                        cx,
                        last,
                        &mut stashed_next,
                        verified_chan_ref,
                        rows.len(),
                        target,
                        lent,
                        &mut place,
                        &mut kept,
                        &mut receipt_verify,
                        taken,
                        plant,
                        alloc,
                    ) {
                        if let Err(prev) = blaze_own::replace_linear(&mut pipeline_res, Err(err)) {
                            bstd::error::ignored(prev, Ignore::PipelineTeardown);
                        }
                    }
                }
                None
            } else {
                in_flight
            };

            // Unconditional linear teardown: close channel, join any leftover verifier task, and
            // join `scope` before returning `pipeline_res` (Rule 20).
            verified_chan.close();
            if let Some(leftover) = leftover {
                if let Err(err) = leftover.task.join(cx) {
                    bstd::error::ignored(err, Ignore::PipelineTeardown);
                }
            }
            drop(stashed_next);
            if let Err(err) = scope.join(cx) {
                if pipeline_res.is_ok() {
                    let object = rows.first().map_or(Object::Prefix, |r| Object::SegmentWire(r.segment));
                    if let Err(prev) = blaze_own::replace_linear(
                        &mut pipeline_res,
                        Err(TakeError::Segment { object, why: SegmentWhy::NotItsRow }),
                    ) {
                        bstd::error::ignored(prev, Ignore::PipelineTeardown);
                    }
                }
                bstd::error::ignored(err, Ignore::PipelineTeardown);
            }
            pipeline_res?;
        } else {
            #[cfg(test)]
            let _ = probe;
            let mut wave_start = 0usize;
            while wave_start < rows.len() {
                let wave_end = (wave_start + SEGMENT_IN_FLIGHT).min(rows.len());
                let Some(wave_rows) = rows.get(wave_start..wave_end) else { break };
                let (lan_owned, origin_items) = fetch_wave_bytes(
                    origin,
                    &set,
                    head.generation,
                    wave_start,
                    wave_rows,
                    clock,
                    None,
                    taken,
                    kept_alloc,
                    alloc,
                )?;
                let verifying = now_ns(clock);
                let verified_segs = verify_wave_owned_serial(wave_rows.len(), lan_owned, origin_items, kept_alloc)
                    .map_err(|(object, why)| TakeError::Segment { object, why })?;
                taken.verify_ns = taken.verify_ns.saturating_add(now_ns(clock).saturating_sub(verifying));
                put_verified_wave(
                    verified_segs.as_slice(),
                    wave_end,
                    rows.len(),
                    target,
                    lent,
                    &mut place,
                    &mut kept,
                    &mut receipt_verify,
                    taken,
                    plant,
                    alloc,
                )?;
                wave_start = wave_end;
            }
        }
    }
    // 3. Pre-adoption semantic check (when applicable), root LAST, then the floor, then the single
    //    atomic commit that makes everything durable.
    kept.as_mut_slice().sort_unstable();
    kept.dedup();
    match target {
        TakeTarget::Toolchain(toolchain) => {
            roots::keep_toolchain(lent, toolchain, kept.as_slice(), &[]).map_err(TakeError::Root)?;
        }
        TakeTarget::WorkspaceBase { expected_root, shared } => {
            if let Some(root_key) = expected_root {
                verify_workspace_base_root(lent, root_key, shared, |key| kept.as_slice().binary_search(&key).is_ok())?;
            }
            let ws_root = WorkspaceBaseRoot::of(&set);
            let index = lent
                .index(kept.as_slice())
                .map_err(|why| TakeError::RootStore { what: "workspace base index", why })?;
            lent.root_through(ws_root.as_str(), &[index], roots::TOOLCHAIN_LIFE_NS)
                .map_err(|why| TakeError::RootStore { what: "workspace base root", why })?;
        }
        TakeTarget::TestReceipt { root_id, head_ptr, .. } => {
            let Some((state_key, expected_head, expected_postings)) = receipt_verify.suite_state else {
                return Err(TakeError::ReceiptInvalid {
                    what: "SuiteReceipt missing verified suite state record",
                    key: set,
                });
            };
            if receipt_verify.saw_head != Some(expected_head) {
                return Err(TakeError::ReceiptInvalid {
                    what: "SuiteReceipt missing BZTH head referenced by suite state",
                    key: expected_head.0,
                });
            }
            if receipt_verify.saw_postings != Some(expected_postings) {
                return Err(TakeError::ReceiptInvalid {
                    what: "SuiteReceipt missing BZPS postings referenced by suite state",
                    key: expected_postings.0,
                });
            }
            lent.point(TestIndex::TAG, &head_ptr, &state_key)
                .map_err(|why| TakeError::RootStore { what: "test receipt suite head pointer", why })?;
            with alloc = alloc { kept.push(head_ptr); }
            kept.as_mut_slice().sort_unstable();
            kept.dedup();
            roots::keep_test_suite(lent, &root_id, kept.as_slice()).map_err(TakeError::Root)?;
        }
    }
    published::keep_floor(&mut place, &set, head.generation, wall).map_err(TakeError::Published)?;
    place.commit().map_err(TakeError::Place)?;
    taken.generation = head.generation;
    taken.how = How::Took;
    Ok(())
}

/// Derives deterministic per-wave `(nonce, port_seed)` for a LAN `HAVE_SEGZ` probe (rule 75).
fn lan_probe_seeds(set: &ContentId, generation: u64, wave_start: usize, now_ns: u64) -> (u64, u64) {
    let mut buf = [0u8; 56];
    buf[..32].copy_from_slice(&set.0);
    buf[32..40].copy_from_slice(&generation.to_le_bytes());
    buf[40..48].copy_from_slice(&u64::try_from(wave_start).unwrap_or(0).to_le_bytes());
    buf[48..56].copy_from_slice(&now_ns.to_le_bytes());
    let hash = blaze_blake3::hash(&buf);
    let nonce = u64::from_le_bytes([hash[0], hash[1], hash[2], hash[3], hash[4], hash[5], hash[6], hash[7]]);
    let port_seed = u64::from_le_bytes([hash[8], hash[9], hash[10], hash[11], hash[12], hash[13], hash[14], hash[15]]);
    (nonce, port_seed)
}

/// Fetches all segments advertised in `peer_mask` from a LAN `blaze peer` using up to
/// [`LAN_SEGZ_WORKERS_MOST`] concurrent HTTP/1.1 keep-alive TCP connections, cryptographically
/// verifying each segment's full canonical `BLPS` BLAKE3 digest and manifest row metadata before
/// recording a hit. Each worker stops at its first failure ([`PeerUse`]); the wave's first and
/// their count come back for the caller to turn the peer off once.
#[expect(clippy::too_many_arguments, reason = "parallel keep-alive LAN peer wave fetcher")]
#[must_use]
fn fetch_wave_from_lan_peer<'w>(
    cx: &Cx,
    net: &bstd::net::Net,
    clock: &Clock,
    peer_addr: SocketAddr,
    peer_mask: u32,
    wave_rows: &[blaze_remote::read::form::Row],
    lan_bufs: &'w mut [blaze_own::Vec<u8, blaze_mem::Kept>],
    lan_decoded: &mut [Option<VerifiedWireSegment<'w, blaze_mem::Kept>>],
    lan_hit_mask: &mut u32,
    kept_alloc: blaze_mem::Kept,
    alloc: StoreAlloc,
) -> LanWave {
    let mut wave = LanWave::NONE;
    let mut took = |chunk: LanChunk<'w>, wave: &mut LanWave| {
        for (idx, verified) in chunk.hits {
            if let Some(slot) = lan_decoded.get_mut(idx) {
                *slot = Some(verified);
                if idx < 32 {
                    *lan_hit_mask |= 1u32 << idx;
                }
            }
        }
        wave.add(chunk.counted);
    };
    let matched = (0..wave_rows.len())
        .filter(|&i| u32::try_from(i).ok().map_or(false, |bit| bit < 32 && (peer_mask & (1u32 << bit)) != 0))
        .count();
    if matched == 0 {
        return wave;
    }
    let scope = cx.scope();
    let avail = usize::try_from(scope.workers()).unwrap_or(1);
    let worker_count = matched.min(LAN_SEGZ_WORKERS_MOST).min(avail).max(1);
    if worker_count <= 1 {
        // The scope was made to ask its workers; it holds no task.
        if scope.join(cx).is_err() {
            wave.add(LanWave::failed(PeerStep::Worker, None, PeerWhy::WorkerFailed));
        }
        took(fetch_lan_chunk(cx, net, clock, peer_addr, peer_mask, 0, wave_rows, lan_bufs, kept_alloc), &mut wave);
        return wave;
    }

    let mut tasks = with alloc = alloc { blaze_own::cap::Vec::with_capacity(worker_count) };
    let mut rem_rows = wave_rows;
    let mut rem_bufs = lan_bufs;
    let mut offset = 0usize;
    let mut rem_workers = worker_count;
    while rem_workers > 0 && !rem_rows.is_empty() {
        let take_len = 1 + (rem_rows.len() - 1) / rem_workers;
        let (rows_chunk, next_rows) = rem_rows.split_at(take_len);
        let (bufs_chunk, next_bufs) = rem_bufs.split_at_mut(take_len);
        let chunk_offset = offset;
        rem_rows = next_rows;
        rem_bufs = next_bufs;
        offset += take_len;
        rem_workers -= 1;

        let has_match = (0..rows_chunk.len()).any(|local_i| {
            u32::try_from(chunk_offset + local_i)
                .ok()
                .map_or(false, |bit| bit < 32 && (peer_mask & (1u32 << bit)) != 0)
        });
        if !has_match {
            continue;
        }
        let task = scope.may_overlap("take-lan-segz", TASK_FRAME, move |worker_cx| -> Result<_, core::convert::Infallible> {
            Ok(fetch_lan_chunk(
                worker_cx,
                net,
                clock,
                peer_addr,
                peer_mask,
                chunk_offset,
                rows_chunk,
                bufs_chunk,
                kept_alloc,
            ))
        });
        with alloc = alloc { tasks.push(task); }
    }
    // At most four handles. Move them out in spawn order to preserve the first failure.
    while !tasks.is_empty() {
        let task = tasks.remove_shift(0);
        match task.join(cx) {
            Ok(chunk) => took(chunk, &mut wave),
            Err(_) => wave.add(LanWave::failed(PeerStep::Worker, None, PeerWhy::WorkerFailed)),
        }
    }
    with alloc = alloc { tasks.free(); }
    if scope.join(cx).is_err() {
        wave.add(LanWave::failed(PeerStep::Worker, None, PeerWhy::WorkerFailed));
    }
    wave
}

/// One worker's segments from the pinned peer, and its count (at most one failure: it stops there).
struct LanChunk<'w> {
    hits: std::vec::Vec<(usize, VerifiedWireSegment<'w, blaze_mem::Kept>), blaze_mem::Kept>,
    counted: LanWave,
}

/// One worker's keep-alive fetches of its wanted rows from the pinned peer: it stops at its first
/// failure and never reconnects after one; a connection the peer closed after a served segment
/// (its stated `Connection: close`) is opened again and counted ([`PeerUse`]).
#[expect(clippy::too_many_arguments, reason = "one keep-alive worker chunk for LAN peer BZS1 fetch")]
fn fetch_lan_chunk<'w>(
    cx: &Cx,
    net: &bstd::net::Net,
    clock: &Clock,
    peer_addr: SocketAddr,
    peer_mask: u32,
    chunk_offset: usize,
    rows_chunk: &[blaze_remote::read::form::Row],
    bufs_chunk: &'w mut [blaze_own::Vec<u8, blaze_mem::Kept>],
    kept_alloc: blaze_mem::Kept,
) -> LanChunk<'w> {
    let mut chunk = LanChunk { hits: std::vec::Vec::with_capacity_in(rows_chunk.len(), kept_alloc), counted: LanWave::NONE };
    let wanted = |local_i: usize| {
        u32::try_from(chunk_offset + local_i)
            .ok()
            .map_or(false, |bit| bit < 32 && (peer_mask & (1u32 << bit)) != 0)
    };
    let mut remaining = (0..rows_chunk.len()).filter(|&local_i| wanted(local_i)).count();
    let mut conn: Option<crate::peer::SegzPeerConn> = None;
    for (local_i, (row, buf)) in rows_chunk.iter().zip(bufs_chunk.iter_mut()).enumerate() {
        if !wanted(local_i) {
            continue;
        }
        // `conn` is moved here and set again on every path that goes on (a `take` and a later
        // `conn = Some(..)` overwrote a live value as far as the drop is concerned).
        let open = match conn {
            Some(open) if open.is_open() => open,
            was => {
                // `was` is a connection closed by the peer after the segment it served: taken
                // apart (its socket already gone), never dropped whole.
                if let Some(closed) = was {
                    closed.finish(cx, clock);
                    chunk.counted.reopened = chunk.counted.reopened.saturating_add(1);
                }
                match crate::peer::SegzPeerConn::connect(cx, net, clock, peer_addr) {
                    Ok(open) => open,
                    Err(error) => {
                        chunk.counted.add(LanWave::failed(PeerStep::Connect, Some(row.segment), PeerWhy::of(error)));
                        conn = None;
                        break;
                    }
                }
            }
        };
        let keep_alive = remaining > 1;
        remaining -= 1;
        let (open, fetched) = open.fetch_verified(cx, clock, row.segment, row.len, keep_alive, buf, kept_alloc);
        conn = Some(open);
        match fetched {
            Ok(verified) => {
                let described = verified.described();
                if described.digest == row.segment && described.count == row.count && described.index_at == row.index_at && described.namespace == Namespace::PUBLIC {
                    chunk.hits.push((chunk_offset + local_i, verified));
                    chunk.counted.hits = chunk.counted.hits.saturating_add(1);
                } else {
                    chunk.counted.add(LanWave::failed(PeerStep::Row, Some(row.segment), PeerWhy::NotItsRow));
                    break;
                }
            }
            Err(error) => {
                chunk.counted.add(LanWave::failed(PeerStep::Fetch, Some(row.segment), PeerWhy::of(error)));
                break;
            }
        }
    }
    if let Some(open) = conn {
        open.finish(cx, clock);
    }
    chunk
}

/// Decodes and streaming-verifies one `BZS1` wire segment against its manifest row's exact
/// BLAKE3 digest, record count, index offset, and `PUBLIC` namespace (zero redundant BLPS copy).
fn verify_wave_segment<'w>(
    row: &blaze_remote::read::form::Row,
    wire: &'w [u8],
    kept_alloc: blaze_mem::Kept,
) -> Result<VerifiedWireSegment<'w, blaze_mem::Kept>, SegmentWhy> {
    let verified = decode_wire_segment_verified(wire, row.len, kept_alloc).map_err(SegmentWhy::Wire)?;
    let described = verified.described();
    if described.digest != row.segment
        || described.count != row.count
        || described.index_at != row.index_at
        || described.namespace != Namespace::PUBLIC
    {
        return Err(SegmentWhy::NotItsRow);
    }
    Ok(verified)
}

/// The check of the prefix's head: equal, byte for byte, to the head checked by [`SetCheck`]
/// just before (compared by the caller), so its signature is that check's proof, not checked a
/// second time (rule 74). Anything else is refused.
struct SameHead<'h>(&'h [u8; HEAD_LEN]);

impl HeadCheck for SameHead<'_> {
    fn check(&self, _namespace: Namespace, signer: &PublicKey, domain: &'static str, message: &[u8], signature: &[u8; 64]) -> Result<(), SignatureWhy> {
        let held = self.0;
        let same = domain == HEAD_DOMAIN && message == &held[..HEAD_SIGNED] && signature[..] == held[HEAD_SIGNED..] && signer.0[..] == held[64..96];
        if same { Ok(()) } else { Err(SignatureWhy::UnknownSigner) }
    }
}

/// An origin whose reads are counted: of the head, and of anything.
struct Counted<'o, O: Origin + ?Sized> {
    origin: &'o mut O,
    heads: u32,
    reads: u32,
}

impl<O: Origin + ?Sized> Origin for Counted<'_, O> {
    fn read(&mut self, object: &Object, at: u64, into: &mut [u8], deadline_ns: u64) -> Result<usize, OriginError> {
        self.reads += 1;
        if *object == Object::Head {
            self.heads += 1;
        }
        self.origin.read(object, at, into, deadline_ns)
    }

    fn read_batch(
        &mut self,
        reads: &mut [BatchRead<'_>],
        clock: &mut dyn FnMut() -> u64,
        outcomes: &mut [BatchOutcome],
    ) {
        for req in reads.iter() {
            self.reads += 1;
            if req.object == Object::Head {
                self.heads += 1;
            }
        }
        self.origin.read_batch(reads, clock, outcomes);
    }
}

fn now_ns(clock: &Clock) -> u64 {
    u64::try_from(clock.now().since_start().as_nanos()).unwrap_or(u64::MAX)
}

/// One read of `into.len()` bytes at most of `object` from `at`, by a deadline [`READ_WAIT_NS`]
/// away: how many came.
fn read_at<O: Origin + ?Sized>(origin: &mut O, object: Object, at: u64, into: &mut [u8], clock: &Clock) -> Result<usize, TakeError> {
    let deadline = now_ns(clock).saturating_add(READ_WAIT_NS);
    let n = origin.read(&object, at, into, deadline).map_err(|error| TakeError::Read(Unfetched::Origin { object, error }))?;
    Ok(n.min(into.len()))
}

/// `object` whole into `into`, at most `most` bytes (one past it is refused), in reads of at
/// most [`READ_CHUNK`]: its end is the first read that comes short.
fn read_to_end<O: Origin + ?Sized>(origin: &mut O, object: Object, most: u64, into: &mut blaze_own::cap::Vec<u8>, clock: &Clock, alloc: StoreAlloc) -> Result<(), TakeError> {
    into.clear();
    let bound = usize::try_from(most).unwrap_or(usize::MAX).saturating_add(1);
    loop {
        let at = into.len();
        let want = READ_CHUNK.min(bound - at);
        let at_u64 = u64::try_from(at).unwrap_or(u64::MAX);
        if want == 0 {
            return Err(TakeError::TooLarge { what: "the prefix's length", len: at_u64, most });
        }
        with alloc = alloc { into.resize(at + want, 0); }
        let n = read_at(origin, object, at_u64, &mut into.as_mut_slice()[at..], clock)?;
        into.truncate(at + n);
        if n < want {
            return Ok(());
        }
    }
}

/// A fresh home takes the set whole once; its second command takes nothing; a flipped byte is
/// refused (planted: taken unverified); a take stopped anywhere, syncs failing, is finished by the
/// next command and never leaves half a root (a DST); over HTTP equal to the folder.
#[cfg(test)]
#[path = "take_tests.rs"]
mod tests;

/// The take over HTTP, from the simulated server serving the folder: byte-equal to the folder's.
#[cfg(test)]
#[path = "take_http_tests.rs"]
mod http_tests;

#[cfg(test)]
mod pipeline_tests {
    use blaze_run::guarded::GuardedVec;
    use blaze_remote::trust::Signer;
    use bstd::mem::TASK_FRAME;
    use bstd::test::BUDGET;

    use super::super::FolderOrigin;
    use super::super::published_e2e_tests::{N, SEED, TOOLCHAIN, developer_home, path, set_path};
    use super::tests::{named_by_root, set_id, world};
    use super::{How, SEGMENT_IN_FLIGHT, TakePlant, take_from};

    #[test]
    fn fresh_home_fetches_prefix_in_one_rtt_and_coalesces_single_wave_commit() {
        let world = world(89);
        let cx = world.io.cx(BUDGET, TASK_FRAME).expect("root context");
        let segments = world.objects.iter().filter(|(name, _)| name.starts_with("seg-")).count();
        assert!(segments >= 4 && segments <= SEGMENT_IN_FLIGHT, "expected 4..={SEGMENT_IN_FLIGHT} segments, got {segments}");

        let (_home, lent) = developer_home(&world.io, &cx, "/b", 6);
        let gen_before = lent.generation();
        let clock = world.io.need_clock().expect("clock");
        let dir = world.io.need_fs().expect("fs").open_dir(&cx, &path(&set_path("o"))).expect("origin dir");
        let pub_key = Signer::from_seed(&SEED).public();
        let taken = take_from(&mut FolderOrigin { cx: &cx, folder: &dir }, &[pub_key], set_id(), &lent, TOOLCHAIN, &clock, TakePlant::NONE)
            .expect("take set");

        assert_eq!(taken.how, How::Took);
        assert_eq!(taken.records, N);
        assert_eq!(taken.head_reads, 0, "fresh take must fetch Object::Prefix directly in 1 RTT without a prior Object::Head RTT");
        assert_eq!(usize::try_from(taken.reads).unwrap_or(0), 1 + segments, "expected 1 prefix read + {segments} segment reads");
        assert_eq!(
            lent.generation() - gen_before,
            1,
            "single-wave take must coalesce all segment puts + root + floor into ONE atomic commit"
        );
        assert_eq!(named_by_root(&lent, &world.records), Ok(Some(usize::try_from(N).unwrap_or(0))));
    }

    /// A slow `Object::Prefix` fetch exceeding `GRACE_NS` on a store that already holds unmapped
    /// local segments MUST NOT trip `LATE_MAP`:
    /// - Negative control (`TakePlant::map_after_prefix`): deferring `map_all` until after
    ///   `read_to_end(Object::Prefix)` trips `LATE_MAP` on both unrooted and rooted-upgrade takes.
    /// - Positive (`TakePlant::NONE`): existing local segments are mapped BEFORE `Object::Prefix`
    ///   is fetched, so both unrooted and rooted-upgrade takes succeed past `GRACE_NS`.
    #[test]
    fn slow_prefix_fetch_past_grace_maps_existing_segments_before_prefix_read() {
        use core::time::Duration;
        use blaze_cas::plain::GRACE_NS;
        use blaze_drive::Key;
        use blaze_ids::ContentId;
        use blaze_remote::read::{Object, Origin, OriginError};
        use super::super::plain_place::PlainPlace;
        use super::super::published_e2e_tests::{plant, planted};
        use super::super::CommandLent;
        use super::tests::{SMALL_SEGMENTS, publish_sized};
        use super::FRESH_NS;

        struct SlowPrefixOrigin<'a> {
            inner: FolderOrigin<'a>,
            io: &'a bstd::io::Io,
            lent: &'a CommandLent,
            delay: Duration,
            mapped_at_prefix: Option<(u32, u32)>,
        }

        impl Origin for SlowPrefixOrigin<'_> {
            fn read(&mut self, object: &Object, at: u64, into: &mut [u8], deadline_ns: u64) -> Result<usize, OriginError> {
                let is_prefix = matches!(object, Object::Prefix);
                if is_prefix && self.mapped_at_prefix.is_none() {
                    self.mapped_at_prefix = Some(self.lent.mapped_of_named());
                }
                let got = self.inner.read(object, at, into, deadline_ns)?;
                if is_prefix {
                    self.io.with_sim(|sim| sim.advance(self.delay)).expect("advance sim past GRACE_NS");
                }
                Ok(got)
            }
        }

        /// `LATE_MAP` (blaze-cas core/probe.rs `ask_map`: a map asked past the grace of the
        /// open) as `take_from` returns it: `map_existing` -> `PlaceError::Lent` ->
        /// `LentError::Store { why: StoreError::Lost }`. Matched by variant, so the error is
        /// consumed and any other refusal fails the control by name.
        #[track_caller]
        fn assert_late_map(err: super::TakeError) {
            match err {
                super::TakeError::Place(super::PlaceError::Lent(blaze_cas::plain::LentError::Store {
                    why: super::StoreError::Lost { what, .. },
                    ..
                })) => assert!(what.contains("more than the grace period after the open"), "expected LATE_MAP, got: {what}"),
                other => panic!("expected LATE_MAP (TakeError::Place(Lent(Store(Lost)))), got: {other}"),
            }
        }

        let past_grace = Duration::from_nanos(GRACE_NS + 5_000_000_000);
        let pub_key = Signer::from_seed(&SEED).public();
        let world = world(91);

        // Seed `/b` with one unrelated local segment so reopening `/b` starts with `mapped == 0, named == 1`.
        {
            let cx = world.io.cx(BUDGET, TASK_FRAME).expect("root context");
            let (_home, lent) = developer_home(&world.io, &cx, "/b", 10);
            let mut place = PlainPlace::new(&lent, false);
            let key = Key(ContentId([0xA5; 32]));
            place.put(key, false, b"existing local record").expect("put seed record");
            place.pin("test.existing.segment", &[key]).expect("pin seed record");
            place.commit().expect("commit seed segment");
        }

        // --- Case 1: unrooted home with existing committed segment ---
        // Negative control: mapping after `Object::Prefix` trips `LATE_MAP`.
        {
            let cx = world.io.cx(BUDGET, TASK_FRAME).expect("root context");
            let (_home, lent) = developer_home(&world.io, &cx, "/b", 11);
            assert_eq!(lent.mapped_of_named(), (0, 1), "reopened store starts lazy with 1 unmapped segment");
            let clock = world.io.need_clock().expect("clock");
            let dir = world.io.need_fs().expect("fs").open_dir(&cx, &path(&set_path("o"))).expect("origin dir");
            let mut origin = SlowPrefixOrigin {
                inner: FolderOrigin { cx: &cx, folder: &dir },
                io: &world.io,
                lent: &lent,
                delay: past_grace,
                mapped_at_prefix: None,
            };
            // The planted map_after_prefix must fail with LATE_MAP when the prefix exceeds GRACE_NS.
            let err = bstd::test::expect_err(take_from(&mut origin, &[pub_key], set_id(), &lent, TOOLCHAIN, &clock, TakePlant { map_after_prefix: true, ..TakePlant::NONE }));
            assert_eq!(origin.mapped_at_prefix, Some((0, 1)), "planted control left segment unmapped during prefix read");
            assert_late_map(err);
        }

        // Positive: mapping before `Object::Prefix` maps existing segments inside `GRACE_NS` and succeeds.
        {
            let cx = world.io.cx(BUDGET, TASK_FRAME).expect("root context");
            let (_home, lent) = developer_home(&world.io, &cx, "/b", 12);
            assert_eq!(lent.mapped_of_named(), (0, 1), "reopened store starts lazy with 1 unmapped segment");
            let clock = world.io.need_clock().expect("clock");
            let dir = world.io.need_fs().expect("fs").open_dir(&cx, &path(&set_path("o"))).expect("origin dir");
            let mut origin = SlowPrefixOrigin {
                inner: FolderOrigin { cx: &cx, folder: &dir },
                io: &world.io,
                lent: &lent,
                delay: past_grace,
                mapped_at_prefix: None,
            };
            let taken = take_from(&mut origin, &[pub_key], set_id(), &lent, TOOLCHAIN, &clock, TakePlant::NONE)
                .expect("unrooted take with slow prefix past GRACE_NS must succeed");
            assert_eq!(origin.mapped_at_prefix, Some((1, 1)), "existing segment must be mapped BEFORE prefix fetch");
            assert_eq!(taken.how, How::Took);
            assert_eq!(taken.records, N);
            assert_eq!(named_by_root(&lent, &world.records), Ok(Some(usize::try_from(N).unwrap_or(0))));
        }

        // --- Case 2: rooted home past freshness window when origin publishes a newer generation ---
        let updated_records = planted(0..N + 1, 8);
        {
            let cx = world.io.cx(BUDGET, TASK_FRAME).expect("root context");
            let (_a2, lent_a2) = plant(&world.io, &cx, "/a2", &updated_records, false);
            let _ = publish_sized(&world.io, &cx, &lent_a2, "o", SMALL_SEGMENTS);
        }
        world.io.with_sim(|sim| sim.advance(Duration::from_nanos(FRESH_NS + 1_000_000_000))).expect("advance past FRESH_NS");

        // Negative control on rooted generation upgrade:
        {
            let cx = world.io.cx(BUDGET, TASK_FRAME).expect("root context");
            let (_home, lent) = developer_home(&world.io, &cx, "/b", 13);
            let (mapped_open, named_open) = lent.mapped_of_named();
            assert_eq!(mapped_open, 0);
            assert!(named_open >= 2, "rooted store holds multiple committed segments, got {named_open}");
            let clock = world.io.need_clock().expect("clock");
            let dir = world.io.need_fs().expect("fs").open_dir(&cx, &path(&set_path("o"))).expect("origin dir");
            let mut origin = SlowPrefixOrigin {
                inner: FolderOrigin { cx: &cx, folder: &dir },
                io: &world.io,
                lent: &lent,
                delay: past_grace,
                mapped_at_prefix: None,
            };
            // The planted map_after_prefix on a rooted upgrade must fail with LATE_MAP.
            let err = bstd::test::expect_err(take_from(&mut origin, &[pub_key], set_id(), &lent, TOOLCHAIN, &clock, TakePlant { map_after_prefix: true, ..TakePlant::NONE }));
            let (mapped_at_prefix, named_at_prefix) = origin.mapped_at_prefix.expect("prefix was fetched");
            assert!(mapped_at_prefix < named_at_prefix, "planted control left segment(s) unmapped at prefix fetch ({mapped_at_prefix}/{named_at_prefix})");
            assert_late_map(err);
        }

        // Positive on rooted generation upgrade:
        {
            let cx = world.io.cx(BUDGET, TASK_FRAME).expect("root context");
            let (_home, lent) = developer_home(&world.io, &cx, "/b", 14);
            let clock = world.io.need_clock().expect("clock");
            let dir = world.io.need_fs().expect("fs").open_dir(&cx, &path(&set_path("o"))).expect("origin dir");
            let mut origin = SlowPrefixOrigin {
                inner: FolderOrigin { cx: &cx, folder: &dir },
                io: &world.io,
                lent: &lent,
                delay: past_grace,
                mapped_at_prefix: None,
            };
            let taken = take_from(&mut origin, &[pub_key], set_id(), &lent, TOOLCHAIN, &clock, TakePlant::NONE)
                .expect("rooted upgrade with slow prefix past GRACE_NS must succeed");
            let (mapped_at_prefix, named_at_prefix) = origin.mapped_at_prefix.expect("prefix was fetched");
            assert!(named_at_prefix >= 2);
            assert_eq!(mapped_at_prefix, named_at_prefix, "all existing segments must be mapped BEFORE prefix fetch on rooted upgrade");
            assert_eq!(taken.how, How::Took);
            assert_eq!(taken.generation, 2, "origin bumped to generation 2");
            assert_eq!(taken.head_reads, 1, "rooted upgrade must still check Object::Head first");
            assert_eq!(taken.records, 1, "only the 1 newly published record is written on gen-2 upgrade");
            assert_eq!(taken.already, N, "the {N} gen-1 records are already present");
            assert!(
                matches!(named_by_root(&lent, &updated_records), Ok(Some(count)) if count >= usize::try_from(N + 1).unwrap_or(0)),
                "every rooted record must verify against updated_records"
            );
        }
    }

    #[test]
    fn workspace_base_signed_publish_and_take_round_trip_and_tamper_controls() {
        use blaze_cas::Key as CasKey;
        use blaze_cas::plain::Settings;
        use blaze_drive::{Key as DriveKey, Kind as DriveKind, Name as DriveName};
        use blaze_engine::{Answer, Gen, Phase, Row, Stage, pages::{self as engine_pages, Kept}, task_table::TaskTable};
        use blaze_ids::ContentId;
        use blaze_keyed::kind::ReservedTag;
        use blaze_own::Vec as OwnVec;
        use blaze_remote::published::set::SetName;
        use bstd::fs::FsKind;
        use bstd::io::{Io, Limits, SimWorld};

        use super::super::plain_place::PlainPlace;
        use super::super::published::{self, Hex64, Walked, folder};
        use super::super::{Facts, Home};
        use super::{TakeError, WorkspaceBaseRoot, take_workspace_base_from};

        let io = Io::simulated(SimWorld::new(97, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("root cx");
        let fs = io.need_fs().expect("fs");
        let clock = io.need_clock().expect("clock");
        let alloc = blaze_own::testing::heap().alloc();
        let shared = blaze_own::testing::heap().shared();

        let ws_id = ContentId([0x31; 32]);
        let tools_id = ContentId([0x32; 32]);
        let triple = "aarch64-apple-darwin";
        let set_key = published::workspace_base_set_key(ws_id, triple, tools_id).expect("ws set key");
        let set_key_hex = Hex64::from_id(&set_key);
        let set_name = SetName::new(set_key_hex.as_str(), triple).expect("SetName");
        let set_id = published::workspace_base_set_id(ws_id, triple, tools_id).expect("set id");
        assert_eq!(set_id, set_name.id());

        // 1. Trusted CI home builds & publishes a compact workspace root + BEP7 + BEXT + task records workspace base.
        let ci_home = Home::of(&cx, &fs, Some(crate::store::HomeRoot::UserHome("/ci-ws"))).expect("ci home");
        let ci_lent = ci_home
            .open_store(&Settings { trusted_writer: true, ..Settings::default() }, Facts { boot: Some(1), nonce: 21 }, alloc)
            .expect("ci store");

        let scope_name = DriveName::new(DriveKind::CrateScope, ContentId([0x41; 32]));
        let body_name = DriveName::new(DriveKind::BodyCheck, ContentId([0x42; 32]));
        let file_name = DriveName::new(DriveKind::FileItems, ContentId([0x43; 32]));
        let scope_bytes = b"remote-crate-scope-record";
        let body_bytes = b"remote-body-check-record";
        let scope_key = blaze_drive::key::content_key(scope_bytes);
        let body_key = blaze_drive::key::content_key(body_bytes);

        let mut kept = Kept::new_in(shared);
        kept.answer = Answer::new_in(shared);
        kept.answer.serial = Gen(1);
        for (name, key) in [(scope_name, scope_key), (body_name, body_key)] {
            kept.answer.by_file.entry(file_name).or_insert_with(|| OwnVec::new_in(shared)).push(name);
            kept.answer.rows.insert(
                name,
                Row {
                    key,
                    phase: Phase::new(Stage::Names, 0),
                    file: file_name,
                    source: ContentId([0x44; 32]),
                    out: key.0,
                    serial: Gen(1),
                    findings: 0,
                    inline: false,
                    failed: false,
                    defines: OwnVec::new_in(shared),
                    reads: OwnVec::new_in(shared),
                    by_cell: OwnVec::new_in(shared),
                },
            );
            kept.records.insert(name, key);
        }
        for members in kept.answer.by_file.values_mut() {
            members.sort_unstable();
        }
        let mut tasks = TaskTable::new_in(shared);
        let encoded = bstd::test::expect_ok(engine_pages::encode_compact(&kept, &mut tasks, None, shared));
        {
            let mut place = PlainPlace::new(&ci_lent, true);
            for (k, bytes) in encoded.puts.iter() {
                place.put_record(*k, true, ReservedTag::Drive.tag(), bytes.as_slice()).expect("put page/root");
            }
            place.put_record(scope_key, true, ReservedTag::Drive.tag(), scope_bytes).expect("put scope");
            place.put_record(body_key, true, ReservedTag::Drive.tag(), body_bytes).expect("put body");
            place.commit().expect("commit ci");
        }

        let mut walked: OwnVec<Walked<'_>, super::StoreAlloc> = OwnVec::new_in(alloc);
        published::walk_workspace_base(&ci_lent, encoded.root, shared, &mut walked).expect("walk ws base");

        let signer = Signer::from_seed(&SEED);
        let origin_root = match fs.root().make_dir_synced(&cx, &path("o-ws")) {
            Ok(dir) => dir,
            Err(e) if e.kind == FsKind::Exists => fs.root().subdir(&path("o-ws")),
            Err(e) => panic!("origin dir: {e}"),
        };
        let set_dir = folder::set_dir(&cx, &origin_root, &set_name).expect("set dir");
        let erased = blaze_own::Erased::new(cx.frame());
        let plan = folder::plan(&cx, &set_dir, &set_name, walked.as_slice(), &signer, erased.handle()).expect("plan");
        folder::write(&cx, &set_dir, &plan, folder::Order::HeadLast, usize::MAX).expect("write");

        // 2. Developer fresh home takes the signed WorkspaceBase.
        let (_dev_home, dev_lent) = developer_home(&io, &cx, "/dev-ws", 22);
        let pub_key = signer.public();
        let taken = take_workspace_base_from(
            Some(&cx),
            &mut FolderOrigin { cx: &cx, folder: &set_dir },
            &[pub_key],
            set_id,
            Some(encoded.root),
            &dev_lent,
            shared,
            &clock,
            None,
            TakePlant::NONE,
        )
        .expect("take workspace base");
        assert_eq!(taken.how, How::Took);
        assert_eq!(usize::try_from(taken.records).unwrap_or(0), walked.len());
        assert!(dev_lent.root_named(WorkspaceBaseRoot::of(&set_id).as_str()).is_some(), "wsbs root pinned");
        assert_eq!(dev_lent.get(&CasKey(scope_key.0)).expect("get scope").map(|r| r.bytes), Some(&scope_bytes[..]));
        assert_eq!(dev_lent.get(&CasKey(body_key.0)).expect("get body").map(|r| r.bytes), Some(&body_bytes[..]));

        // Second take within freshness window asks origin nothing.
        let fresh = take_workspace_base_from(
            Some(&cx),
            &mut FolderOrigin { cx: &cx, folder: &set_dir },
            &[pub_key],
            set_id,
            Some(encoded.root),
            &dev_lent,
            shared,
            &clock,
            None,
            TakePlant::NONE,
        )
        .expect("fresh ws take");
        assert!(matches!(fresh.how, How::Fresh { .. }));
        assert_eq!(fresh.reads, 0);

        // A warm home must still honor the requested root, even for the same set.
        let cached_wrong_root = take_workspace_base_from(
            Some(&cx),
            &mut FolderOrigin { cx: &cx, folder: &set_dir },
            &[pub_key],
            set_id,
            Some(DriveKey(ContentId([0xff; 32]))),
            &dev_lent,
            shared,
            &clock,
            None,
            TakePlant::NONE,
        );
        let error = bstd::test::expect_err(cached_wrong_root);
        assert!(matches!(&error, TakeError::WorkspaceBaseInvalid { .. }), "expected WorkspaceBaseInvalid, got {error:?}");
        bstd::error::ignored(error, crate::Ignore::AssertedFailure);

        // A valid root already in the local store cannot stand in for a fetched root.
        let (_bad_home, bad_lent) = developer_home(&io, &cx, "/dev-ws-bad", 23);
        let unrelated = bstd::test::expect_ok(engine_pages::encode_compact(
            &Kept::new_in(shared), &mut TaskTable::new_in(shared), None, shared,
        ));
        assert_ne!(unrelated.root, encoded.root);
        {
            let mut place = PlainPlace::new(&bad_lent, true);
            for (key, bytes) in unrelated.puts.iter() {
                bstd::test::expect_ok(place.put_record(*key, true, ReservedTag::Drive.tag(), bytes.as_slice()));
            }
            bstd::test::expect_ok(place.commit());
        }
        let wrong_root = take_workspace_base_from(
            Some(&cx),
            &mut FolderOrigin { cx: &cx, folder: &set_dir },
            &[pub_key],
            set_id,
            Some(unrelated.root),
            &bad_lent,
            shared,
            &clock,
            None,
            TakePlant::NONE,
        );
        match bstd::test::expect_err(wrong_root) {
            TakeError::WorkspaceBaseInvalid { .. } => {}
            other => panic!("expected WorkspaceBaseInvalid, got {other:?}"),
        }
        assert!(bad_lent.root_named(WorkspaceBaseRoot::of(&set_id).as_str()).is_none(), "refused ws base left no root");
    }

    #[test]
    fn test_receipt_signed_publish_and_take_round_trip_and_refuses_slot_fail_or_wrong_cert() {
        use blaze_cas::Key as CasKey;
        use blaze_cas::plain::{Namespace, Settings};
        use blaze_drive::Key as DriveKey;
        use blaze_ids::ContentId;
        use blaze_keyed::kind::{Kind as _, TestIndex, TestPostings, TestRun};
        use blaze_own::Vec as OwnVec;
        use blaze_remote::published::set::SetName;
        use blaze_run::head::{self as test_head, HeadRow};
        use blaze_run::plan::{Address, Last};
        use blaze_run::postings::{self as test_postings, Ask, FnName};
        use blaze_run::result::{Captured, Ended, Failed, PASS_LEN, Passed, Slot, Verdict};
        use blaze_run::{CheckoutKey, TestId};
        use bstd::fs::FsKind;
        use bstd::io::{Io, Limits, SimWorld};

        use super::super::plain_place::PlainPlace;
        use super::super::published::{self, Hex64, TEST_RECEIPT_TARGET, Walked, folder};
        use super::super::{Facts, Home};
        use super::{TakeError, take_test_receipt_from};
        use crate::test_cache::{CheckoutHash, result_slot_key, suite_head_ptr_key};

        let io = Io::simulated(SimWorld::new(99, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("root cx");
        let fs = io.need_fs().expect("fs");
        let clock = io.need_clock().expect("clock");
        let alloc = blaze_own::testing::heap().alloc();

        let ws_id = ContentId([0x51; 32]);
        let suite_id = ContentId([0x52; 32]);
        let suite_cert = [0x53; 32];
        let ci_checkout = ContentId([0x54; 32]);
        let dev_checkout = ContentId([0x55; 32]);

        let set_key = published::test_receipt_set_key(ws_id, suite_id, suite_cert);
        let set_key_hex = Hex64::from_id(&set_key);
        let set_name = SetName::new(set_key_hex.as_str(), TEST_RECEIPT_TARGET).expect("SetName");
        let set_id = published::test_receipt_set_id(ws_id, suite_id, suite_cert).expect("receipt set id");

        let t1 = TestId([0x61; 32]);
        let addr1 = Address([0x62; 32]);
        let fn1 = Ask::Fn(FnName([0x63; 32]));
        let head_bytes = test_head::encode(&[HeadRow { test: t1, last: Last::Passed { address: addr1 }, micros: 10, asks: &[fn1] }], &[], alloc)
            .expect("BZTH");
        let postings_bytes = test_postings::encode(&[(fn1, t1)], alloc).expect("BZPS");
        let pass_bytes = Verdict::Pass(Passed::KEPT).encode(alloc).expect("BZTR pass");
        assert_eq!(pass_bytes.len(), PASS_LEN);

        let head_key = CasKey(ContentId::of("take receipt test BZTH", head_bytes.as_slice()));
        let postings_key = CasKey(ContentId::of("take receipt test BZPS", postings_bytes.as_slice()));
        let mut state_bytes = GuardedVec::new_in(alloc);
        state_bytes.extend_from_slice(&crate::test_cache::STATE_MAGIC);
        state_bytes.extend_from_slice(&4u32.to_le_bytes());
        state_bytes.extend_from_slice(&[0x11; 32]);
        state_bytes.extend_from_slice(&suite_cert);
        state_bytes.extend_from_slice(&[0x22; 32]);
        state_bytes.extend_from_slice(&head_key.0.0);
        state_bytes.extend_from_slice(&postings_key.0.0);
        state_bytes.extend_from_slice(&[0u8; 4 * 7]);
        let state_key = CasKey(ContentId::of("take receipt test suite state", state_bytes.as_slice()));
        let pass_key = result_slot_key(addr1, Slot::Pass);

        // 1. CI home publishes valid SuiteReceipt.
        let ci_home = Home::of(&cx, &fs, Some(crate::store::HomeRoot::UserHome("/ci-tr"))).expect("ci home");
        let ci_lent = ci_home
            .open_store(&Settings { trusted_writer: true, ..Settings::default() }, Facts { boot: Some(1), nonce: 31 }, alloc)
            .expect("ci store");
        {
            let mut place = PlainPlace::new(&ci_lent, true);
            place.put_record(DriveKey(head_key.0), true, TestIndex::TAG, head_bytes.as_slice()).expect("put BZTH");
            place.put_record(DriveKey(postings_key.0), true, TestPostings::TAG, postings_bytes.as_slice()).expect("put BZPS");
            bstd::test::expect_ok(place.put_record(DriveKey(state_key.0), true, TestIndex::TAG, state_bytes.as_slice()));
            place.put_record(DriveKey(pass_key.0), true, TestRun::TAG, pass_bytes.as_slice()).expect("put BZTR");
            let ci_ptr = suite_head_ptr_key(CheckoutHash(ci_checkout), suite_id);
            ci_lent.point(TestIndex::TAG, &ci_ptr, &state_key).expect("point");
            place.commit().expect("commit");
        }
        let mut walked: OwnVec<Walked<'_>, super::StoreAlloc> = OwnVec::new_in(alloc);
        published::walk_test_receipts(&ci_lent, ci_checkout, suite_id, suite_cert, &mut walked).expect("walk receipts");

        let signer = Signer::from_seed(&SEED);
        let origin_root = match fs.root().make_dir_synced(&cx, &path("o-tr")) {
            Ok(dir) => dir,
            Err(e) if e.kind == FsKind::Exists => fs.root().subdir(&path("o-tr")),
            Err(e) => panic!("origin dir: {e}"),
        };
        let set_dir = folder::set_dir(&cx, &origin_root, &set_name).expect("set dir");
        let erased = blaze_own::Erased::new(cx.frame());
        let plan = folder::plan(&cx, &set_dir, &set_name, walked.as_slice(), &signer, erased.handle()).expect("plan");
        folder::write(&cx, &set_dir, &plan, folder::Order::HeadLast, usize::MAX).expect("write");

        // 2. Developer fresh home takes the signed SuiteReceipt.
        let (_dev_home, dev_lent) = developer_home(&io, &cx, "/dev-tr", 32);
        let pub_key = signer.public();
        let taken = take_test_receipt_from(
            Some(&cx),
            &mut FolderOrigin { cx: &cx, folder: &set_dir },
            &[pub_key],
            set_id,
            dev_checkout,
            suite_id,
            suite_cert,
            &dev_lent,
            &clock,
            None,
            TakePlant::NONE,
        )
        .expect("take test receipt");
        assert_eq!(taken.how, How::Took);
        assert_eq!(taken.records, 4, "suite state + BZTH + BZPS + 1 canonical 16-byte BZTR v2 pass");
        let dev_ptr = suite_head_ptr_key(CheckoutHash(dev_checkout), suite_id);
        assert_eq!(dev_lent.pointed(TestIndex::TAG, &dev_ptr).expect("pointed"), Some(state_key));
        let got_pass = dev_lent.get(&pass_key).expect("get pass").expect("pass present");
        assert_eq!(got_pass.bytes, pass_bytes.as_slice());

        let cached = |cert| take_test_receipt_from(
            Some(&cx),
            &mut FolderOrigin { cx: &cx, folder: &set_dir },
            &[pub_key],
            set_id,
            dev_checkout,
            suite_id,
            cert,
            &dev_lent,
            &clock,
            None,
            TakePlant::NONE,
        );
        let error = bstd::test::expect_err(cached([0xee; 32]));
        assert!(matches!(&error, TakeError::ReceiptInvalid { .. }), "expected ReceiptInvalid, got {error:?}");
        bstd::error::ignored(error, crate::Ignore::AssertedFailure);
        assert!(matches!(bstd::test::expect_ok(cached(suite_cert)).how, How::Fresh { .. }));

        // 3. CONTROL A: mismatched expected_suite_cert refused with ZERO pointer/root set.
        let (_wrong_cert_home, wrong_cert_lent) = developer_home(&io, &cx, "/dev-tr-cert", 33);
        let err_cert = take_test_receipt_from(
            Some(&cx),
            &mut FolderOrigin { cx: &cx, folder: &set_dir },
            &[pub_key],
            set_id,
            dev_checkout,
            suite_id,
            [0xee; 32],
            &wrong_cert_lent,
            &clock,
            None,
            TakePlant::NONE,
        );
        match bstd::test::expect_err(err_cert) {
            TakeError::ReceiptInvalid { .. } => {}
            other => panic!("expected ReceiptInvalid, got {other:?}"),
        }
        assert_eq!(wrong_cert_lent.pointed(TestIndex::TAG, &dev_ptr).expect("no ptr"), None);

        // 4. CONTROL B: forged remote set carrying a `Slot::Fail` BZTR record is refused BEFORE
        //    adopting into local store.
        let fail_bytes = Verdict::Fail(Failed {
            run: CheckoutKey([0x99; 32]),
            micros: 500,
            ended: Ended::DidNotPanic,
            output: Captured::NONE,
        })
        .encode(alloc)
        .expect("encode fail");
        let fail_key = result_slot_key(addr1, Slot::Failure);
        let mut forged = GuardedVec::new_in(alloc);
        for w in walked.iter() {
            forged.push(*w);
        }
        forged.push(Walked {
            key: fail_key.0,
            tag: TestRun::TAG,
            namespace: Namespace::PUBLIC,
            bytes: fail_bytes.as_slice(),
        });
        let forged_root = match fs.root().make_dir_synced(&cx, &path("o-tr-forged")) {
            Ok(dir) => dir,
            Err(e) if e.kind == FsKind::Exists => fs.root().subdir(&path("o-tr-forged")),
            Err(e) => panic!("forged origin dir: {e}"),
        };
        let forged_dir = folder::set_dir(&cx, &forged_root, &set_name).expect("forged set dir");
        let forged_erased = blaze_own::Erased::new(cx.frame());
        let forged_plan = folder::plan(&cx, &forged_dir, &set_name, forged.as_slice(), &signer, forged_erased.handle())
            .expect("forged plan");
        folder::write(&cx, &forged_dir, &forged_plan, folder::Order::HeadLast, usize::MAX).expect("forged write");

        let (_forged_home, forged_lent) = developer_home(&io, &cx, "/dev-tr-forged", 34);
        let err_fail = take_test_receipt_from(
            Some(&cx),
            &mut FolderOrigin { cx: &cx, folder: &forged_dir },
            &[pub_key],
            set_id,
            dev_checkout,
            suite_id,
            suite_cert,
            &forged_lent,
            &clock,
            None,
            TakePlant::NONE,
        );
        match bstd::test::expect_err(err_fail) {
            TakeError::ReceiptInvalid { .. } => {}
            other => panic!("expected ReceiptInvalid, got {other:?}"),
        }
        assert_eq!(forged_lent.pointed(TestIndex::TAG, &dev_ptr).expect("no ptr on fail"), None);
        assert!(forged_lent.get(&fail_key).expect("no fail put").is_none());
    }

    struct BatchRecordingOrigin<'a> {
        inner: FolderOrigin<'a>,
        pack_batch_sizes: GuardedVec<'static, usize>,
    }

    impl blaze_remote::read::Origin for BatchRecordingOrigin<'_> {
        fn read(
            &mut self,
            object: &blaze_remote::read::Object,
            at: u64,
            into: &mut [u8],
            deadline_ns: u64,
        ) -> Result<usize, blaze_remote::read::OriginError> {
            self.inner.read(object, at, into, deadline_ns)
        }

        fn read_batch(
            &mut self,
            reads: &mut [blaze_remote::read::BatchRead<'_>],
            clock: &mut dyn FnMut() -> u64,
            outcomes: &mut [blaze_remote::read::BatchOutcome],
        ) {
            let pack_reads = reads
                .iter()
                .filter(|r| matches!(r.object, blaze_remote::read::Object::PackIndex(_)))
                .count();
            if pack_reads > 0 {
                self.pack_batch_sizes.push(pack_reads);
            }
            self.inner.read_batch(reads, clock, outcomes);
        }
    }

    fn take_packs_expect_ok(
        cx: Option<&bstd::cx::Cx>,
        origin: &mut dyn blaze_remote::read::Origin,
        digests: &[blaze_ids::ContentId],
        lent: &mut super::CommandLent,
        clock: &bstd::clock::Clock,
        label: &str,
    ) -> super::PackTaken {
        match super::take_packs_from(
            cx,
            origin,
            digests,
            None,
            blaze_remote::pack::PackFetchLimits::DEFAULT,
            lent,
            clock,
            None,
            None,
        ) {
            Ok(v) => v,
            Err(e) => panic!("{label}: {e:?}"),
        }
    }

    fn assert_lent_empty<B>(
        lent: &blaze_cas::plain::Lent<bstd::io::LentDriver, super::StoreAlloc>,
        public: &[(blaze_ids::ContentId, B)],
        msg: &str,
    ) {
        for (key, _) in public {
            let got = match lent.get(&blaze_cas::Key(*key)) {
                Ok(v) => v,
                Err(e) => panic!("get: {e:?}"),
            };
            assert!(got.is_none(), "{msg}");
        }
    }

    fn assert_lent_matches<B: AsRef<[u8]>>(
        lent_seq: &blaze_cas::plain::Lent<bstd::io::LentDriver, super::StoreAlloc>,
        lent_par: &blaze_cas::plain::Lent<bstd::io::LentDriver, super::StoreAlloc>,
        public: &[(blaze_ids::ContentId, B)],
    ) {
        for (key, expected) in public {
            let got_seq = match lent_seq.get(&blaze_cas::Key(*key)) {
                Ok(v) => v.expect("seq present"),
                Err(e) => panic!("seq get: {e:?}"),
            };
            let got_par = match lent_par.get(&blaze_cas::Key(*key)) {
                Ok(v) => v.expect("par present"),
                Err(e) => panic!("par get: {e:?}"),
            };
            assert_eq!(got_par.bytes, got_seq.bytes);
            assert_eq!(got_par.bytes, expected.as_ref());
            assert_eq!(got_par.tag, got_seq.tag);
        }
    }

    #[test]
    fn parallel_take_packs_from_batches_pack_indices_matches_sequential_and_rejects_tamper_or_missing() {
        use blaze_ids::ContentId;
        use blaze_remote::pack::PackFetchLimits;
        use blaze_remote::read::{Object, OriginError, Refused, Unfetched};
        use bstd::fs::Content;
        use bstd::io::{Io, Limits, SimWorld};

        use super::super::published::{self, folder::{self, Order}};
        use super::super::published_e2e_tests::{N, SEED, TOOLCHAIN, developer_home, path, plant, planted, set_name};
        use super::tests::SMALL_SEGMENTS;
        use super::{PACK_INDEX_IN_FLIGHT, TakeError, take_packs_from};

        let io = Io::simulated(SimWorld::new(103, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
        let clock = io.need_clock().expect("clock");
        let fs = io.need_fs().expect("fs");
        let heap = blaze_own::testing::heap();

        let records = planted(0..N, 4);
        let root = fs.root().make_dir_synced(&cx, &path("o-packs")).expect("origin root");
        let hex = TOOLCHAIN.hex();
        let set = set_name(&hex);
        let dir = match folder::set_dir(&cx, &root, &set) {
            Ok(v) => v,
            Err(e) => panic!("set dir: {e:?}"),
        };
        let (plan, pack0) = {
            let (_a, lent_a) = plant(&io, &cx, "/a", &records, false);
            let mut walked = std::vec::Vec::new_in(*lent_a.alloc());
            if let Err(e) = published::walk_toolchain(&lent_a, TOOLCHAIN, &mut walked) {
                panic!("walk_toolchain: {e:?}");
            }
            let closure0 = ContentId::of("parallel pack test", &[0u8]);
            match folder::plan_with_pack(
                &cx,
                &dir,
                &set,
                &walked,
                &Signer::from_seed(&SEED),
                SMALL_SEGMENTS,
                closure0,
                heap.alloc(),
            ) {
                Ok(v) => v,
                Err(e) => panic!("plan_with_pack: {e:?}"),
            }
        };
        if let Err(e) = folder::write(&cx, &dir, &plan, Order::HeadLast, usize::MAX) {
            panic!("write plan: {e:?}");
        }

        // Emit 20 distinct BZPK v1 pack indices over the sealed segments (16 in batch 0 + 4 in batch 1).
        let total_packs = PACK_INDEX_IN_FLIGHT + 4;
        let mut pack_digests = GuardedVec::with_capacity_in(total_packs, heap.alloc());
        let mut pack_objects = GuardedVec::with_capacity_in(total_packs, heap.alloc());
        pack_digests.push(pack0);
        let pack0_sealed = plan
            .objects
            .iter()
            .find(|o| o.object == Object::PackIndex(pack0))
            .expect("pack0 object");
        pack_objects.push((pack0_sealed.object, pack0_sealed.bytes.to_vec()));
        for idx in 1..total_packs {
            let tag_bytes = u64::try_from(idx).unwrap_or(0).to_le_bytes();
            let closure = ContentId::of("parallel pack test", &tag_bytes);
            let sealed = match folder::seal_pack_index(closure, &plan, heap.alloc()) {
                Ok(v) => v,
                Err(e) => panic!("seal pack: {e:?}"),
            };
            let Object::PackIndex(id) = sealed.object else {
                panic!("expected PackIndex object");
            };
            let name = sealed.object.name();
            dir.publish_synced(&cx, &path(name.as_str()), Content::bytes(&sealed.bytes))
                .expect("write extra pack");
            pack_digests.push(id);
            pack_objects.push((sealed.object, sealed.bytes.to_vec()));
        }

        // 1. Sequential baseline (1 pack at a time, cx = None) vs parallel batched fetch across 20 packs.
        {
            let (_h_seq, mut lent_seq) = developer_home(&io, &cx, "/dev-seq", 401);
            let seq = take_packs_expect_ok(
                None,
                &mut FolderOrigin { cx: &cx, folder: &dir },
                &[pack0],
                &mut lent_seq,
                &clock,
                "sequential baseline pack fetch",
            );
            let (_h_par, mut lent_par) = developer_home(&io, &cx, "/dev-par", 402);
            let mut recorder = BatchRecordingOrigin {
                inner: FolderOrigin { cx: &cx, folder: &dir },
                pack_batch_sizes: GuardedVec::new_in(heap.alloc()),
            };
            let par_taken = take_packs_expect_ok(
                Some(&cx),
                &mut recorder,
                &pack_digests,
                &mut lent_par,
                &clock,
                "parallel batched pack fetch",
            );
            assert_eq!(
                recorder.pack_batch_sizes.as_slice(),
                &[PACK_INDEX_IN_FLIGHT, 4],
                "pack indices must be fetched in bounded parallel batches of {PACK_INDEX_IN_FLIGHT} + 4 instead of serially"
            );
            assert_eq!(par_taken.records, seq.records);
            assert_eq!(par_taken.bytes, seq.bytes);
            assert_eq!(par_taken.plan.unique_segments, seq.plan.unique_segments);
            assert_eq!(par_taken.plan.unique_records, seq.plan.unique_records);
            assert_lent_matches(&lent_seq, &lent_par, &records.public);
        }

        // 3. Tamper control: corrupt 1 byte of pack #17 (middle of batch 2) -> Refused::Digest, 0 puts.
        {
            let (tamper_obj, tamper_orig) = &pack_objects[PACK_INDEX_IN_FLIGHT + 1];
            let mut bad_bytes = tamper_orig.clone();
            let last = bad_bytes.len().saturating_sub(1);
            bad_bytes[last] ^= 0x80;
            let tamper_name = tamper_obj.name();
            dir.publish_synced(&cx, &path(tamper_name.as_str()), Content::bytes(&bad_bytes))
                .expect("write tampered pack");
            let (_h_bad, mut lent_bad) = developer_home(&io, &cx, "/dev-bad", 403);
            let tampered = take_packs_from(
                Some(&cx),
                &mut FolderOrigin { cx: &cx, folder: &dir },
                &pack_digests,
                None,
                PackFetchLimits::DEFAULT,
                &mut lent_bad,
                &clock,
                None,
                None,
            );
            match tampered {
                Err(TakeError::Read(Unfetched::Refused(Refused::Digest { object }))) if object == *tamper_obj => {}
                other => panic!(
                    "tampered pack in batch 2 must fail loudly with Refused::Digest naming that pack, got {other:?}"
                ),
            }
            assert_lent_empty(&lent_bad, &records.public, "tampered pack batch must put 0 records");
            dir.publish_synced(&cx, &path(tamper_name.as_str()), Content::bytes(tamper_orig))
                .expect("restore pack");
        }

        // 4. Missing control: omit pack #5 (middle of batch 1) -> OriginError::Missing, 0 puts.
        {
            let missing_id = ContentId::of("missing pack index", b"absent");
            let mut with_missing = pack_digests.clone();
            with_missing[5] = missing_id;
            let (_h_miss, mut lent_miss) = developer_home(&io, &cx, "/dev-miss", 404);
            let missing = take_packs_from(
                Some(&cx),
                &mut FolderOrigin { cx: &cx, folder: &dir },
                &with_missing,
                None,
                PackFetchLimits::DEFAULT,
                &mut lent_miss,
                &clock,
                None,
                None,
            );
            match missing {
                Err(TakeError::Read(Unfetched::Origin { object, error: OriginError::Missing }))
                    if object == Object::PackIndex(missing_id) => {}
                other => panic!(
                    "missing pack index must fail loudly with OriginError::Missing, got {other:?}"
                ),
            }
            assert_lent_empty(&lent_miss, &records.public, "missing pack batch must put 0 records");
        }
    }

    struct MemOverlapOrigin<'a, S, B> {
        objects: &'a [(S, B)],
        probe: Option<&'a super::OverlapProbe>,
        clock: &'a bstd::clock::Clock,
        wave_batch_sizes: GuardedVec<'static, usize>,
        wave_calls: usize,
    }

    impl<S: AsRef<str>, B: AsRef<[u8]>> MemOverlapOrigin<'_, S, B> {
        fn lookup(&self, object: &blaze_remote::read::Object) -> Result<&[u8], blaze_remote::read::OriginError> {
            let name = object.name();
            let wanted = name.as_str();
            self.objects
                .iter()
                .find(|(n, _)| n.as_ref() == wanted)
                .map(|(_, b)| b.as_ref())
                .ok_or(blaze_remote::read::OriginError::Missing)
        }
    }

    impl<S: AsRef<str>, B: AsRef<[u8]>> blaze_remote::read::Origin for MemOverlapOrigin<'_, S, B> {
        fn read(
            &mut self,
            object: &blaze_remote::read::Object,
            at: u64,
            into: &mut [u8],
            _deadline_ns: u64,
        ) -> Result<usize, blaze_remote::read::OriginError> {
            let bytes = self.lookup(object)?;
            let start = usize::try_from(at).unwrap_or(usize::MAX);
            if start >= bytes.len() {
                return Ok(0);
            }
            let avail = &bytes[start..];
            let n = avail.len().min(into.len());
            into[..n].copy_from_slice(&avail[..n]);
            Ok(n)
        }

        fn read_batch(
            &mut self,
            reads: &mut [blaze_remote::read::BatchRead<'_>],
            clock: &mut dyn FnMut() -> u64,
            outcomes: &mut [blaze_remote::read::BatchOutcome],
        ) {
            use core::sync::atomic::Ordering;

            let wave_idx = self.wave_calls;
            self.wave_calls += 1;
            self.wave_batch_sizes.push(reads.len());

            // On wave 1 fetch, verify that wave 0's BLAKE3 verification is concurrently active
            // on a worker thread, then release wave 0's verifier!
            if wave_idx == 1
                && let Some(probe) = self.probe
            {
                let deadline = super::now_ns(self.clock).saturating_add(2_000_000_000);
                let mut spins = 0u32;
                while probe.verify_in_flight.load(Ordering::Acquire) == 0 {
                    spins = spins.saturating_add(1);
                    if spins > 2_000_000 || super::now_ns(self.clock) >= deadline {
                        break;
                    }
                    std::thread::yield_now();
                }
                if probe.verify_in_flight.load(Ordering::Acquire) > 0 {
                    probe.overlap_observed.store(true, Ordering::Release);
                }
                probe.fetch_wave1_started.store(true, Ordering::Release);
            }

            for (req, out) in reads.iter_mut().zip(outcomes.iter_mut()) {
                let result = self.read(&req.object, req.at, req.into, req.deadline_ns);
                *out = blaze_remote::read::BatchOutcome { result, at_ns: clock() };
            }
        }
    }

    fn forge_wave1_tamper<S: AsRef<str>, B: AsRef<[u8]>>(
        objects: &[(S, B)],
        target_val: &[u8],
        alloc: super::StoreAlloc,
    ) -> (GuardedVec<'static, (blaze_own::String<super::StoreAlloc>, std::vec::Vec<u8, super::StoreAlloc>)>, bool) {
        let (raw_seg_name, raw_seg_bytes) = objects
            .iter()
            .find(|(n, b)| n.as_ref().starts_with("seg-") && super::super::published_e2e_tests::contains(b.as_ref(), target_val))
            .expect("raw segment holding target record");
        let mut wire_seg_name = blaze_own::String::new_in(alloc);
        wire_seg_name.push_str("segz-");
        wire_seg_name.push_str(raw_seg_name.as_ref().strip_prefix("seg-").expect("seg- prefix"));
        let orig_wire = objects
            .iter()
            .find(|(n, _)| n.as_ref() == wire_seg_name.as_str())
            .expect("wire segment")
            .1
            .as_ref();

        let orig_desc = blaze_cas::plain::check_segment(raw_seg_bytes.as_ref()).expect("check original segment");
        let entry_off = usize::try_from(orig_desc.index_at).expect("index_at");
        let entry = blaze_cas::plain::Entry::decode(&raw_seg_bytes.as_ref()[entry_off..entry_off + blaze_cas::plain::ENTRY])
            .expect("decode entry");
        let p_start = usize::try_from(entry.at).expect("entry at");
        let p_len = usize::try_from(entry.len).expect("entry len");
        let mut flipped_payload = GuardedVec::from_slice_in(&raw_seg_bytes.as_ref()[p_start..p_start + p_len], alloc);
        flipped_payload[0] ^= 0x40;
        let mut forged_raw = Vec::new();
        blaze_cas::plain::seal_segment(
            orig_desc.namespace,
            &[(blaze_keyed::exec::RecordRef { key: entry.key, tag: entry.tag }, flipped_payload.as_slice())],
            &mut forged_raw,
        )
        .expect("reseal forged segment");
        let mut forged_wire: blaze_own::Vec<u8, super::StoreAlloc> = blaze_own::Vec::new_in(alloc);
        blaze_remote::wire_segment::encode_wire_segment(&forged_raw, &mut forged_wire, alloc)
            .expect("encode forged wire");
        forged_wire.as_mut_slice()[32..64].copy_from_slice(&orig_desc.digest.0);

        let exact_forged = forged_wire.len() == orig_wire.len();
        if !exact_forged {
            forged_wire.clear();
            forged_wire.extend_from_slice(orig_wire);
            let last = forged_wire.len().saturating_sub(1);
            forged_wire[last] ^= 0x40;
        }
        let mut tampered_objects = GuardedVec::with_capacity_in(objects.len(), alloc);
        for (n, b) in objects {
            let mut name = blaze_own::String::new_in(alloc);
            name.push_str(n.as_ref());
            let mut bytes = std::vec::Vec::new_in(alloc);
            if n.as_ref() == wire_seg_name.as_str() {
                bytes.extend_from_slice(forged_wire.as_slice());
            } else {
                bytes.extend_from_slice(b.as_ref());
            }
            tampered_objects.push((name, bytes));
        }
        (tampered_objects, exact_forged)
    }

    #[test]
    fn overlapped_take_counted_matches_sequential_overlaps_waves_and_refuses_tamper() {
        use core::num::NonZeroU32;
        use core::sync::atomic::Ordering;

        use blaze_cas::Key as CasKey;
        use bstd::io::{Io, Limits, SimWorld};

        use super::super::published_e2e_tests::{SEED, TOOLCHAIN, developer_home, plant, planted};
        use super::tests::{named_by_root, publish_sized, rooted, set_id};
        use super::{How, OverlapProbe, SEGMENT_IN_FLIGHT, SegmentWhy, TakeError, TakePlant, take_from_observed};

        // 1. Publish a 3-wave set (40 segments = 16 + 16 + 8) in a simulated world.
        let total_records: u32 = u32::try_from(SEGMENT_IN_FLIGHT * 2 + 8).unwrap_or(40);
        let sim_io = Io::simulated(SimWorld::new(107, Limits::USUAL));
        let sim_cx = sim_io.cx(BUDGET, TASK_FRAME).expect("sim cx");
        let records = planted(0..total_records, 2);
        let objects = {
            let (_a, lent_a) = plant(&sim_io, &sim_cx, "/a", &records, false);
            publish_sized(&sim_io, &sim_cx, &lent_a, "o", 1)
        };
        let wire_seg_count = objects.iter().filter(|(n, _)| n.starts_with("segz-")).count();
        assert_eq!(
            wire_seg_count,
            usize::try_from(total_records).unwrap_or(40),
            "expected {total_records} segments across 3 waves, got {wire_seg_count}"
        );
        let pub_key = Signer::from_seed(&SEED).public();
        let sim_clock = sim_io.need_clock().expect("sim clock");

        let alloc = blaze_own::testing::heap().alloc();
        // 2. Sequential baseline (`cx = None`).
        let (_h_seq, lent_seq) = developer_home(&sim_io, &sim_cx, "/dev-seq", 501);
        let mut seq_origin = MemOverlapOrigin {
            objects: &objects,
            probe: None,
            clock: &sim_clock,
            wave_batch_sizes: GuardedVec::new_in(alloc),
            wave_calls: 0,
        };
        let seq_taken = match take_from_observed(
            None,
            &mut seq_origin,
            &[pub_key],
            set_id(),
            &lent_seq,
            TOOLCHAIN,
            &sim_clock,
            TakePlant::NONE,
            None,
        ) {
            Ok(v) => v,
            Err(e) => panic!("sequential 3-wave take: {e:?}"),
        };
        assert_eq!(seq_taken.how, How::Took);
        assert_eq!(seq_taken.records, total_records);

        // 3. Overlapped pipeline on a real multi-worker pool (`with_test_workers(4)`), proving wave 1
        //    fetch executes concurrently while wave 0 BLAKE3 verification is running!
        let temp_root = std::env::temp_dir();
        let native_io: Io = bstd::test::native(&temp_root).expect("native world for multi-worker pool");
        let native_clock = native_io.need_clock().expect("native clock");
        let workers = NonZeroU32::new(4).expect("four workers");
        let target_record_idx = SEGMENT_IN_FLIGHT + 2;
        let (target_key, target_val) = &records.public[target_record_idx];
        let (tampered_objects, exact_forged) = forge_wave1_tamper(&objects, target_val, alloc);

        native_io.with_test_workers(workers, |native_cx| {
            let (_h_pipe, lent_pipe) = developer_home(&sim_io, &sim_cx, "/dev-pipe", 502);
            let probe = OverlapProbe::new(true);
            let mut pipe_origin = MemOverlapOrigin {
                objects: &objects,
                probe: Some(&probe),
                clock: &native_clock,
                wave_batch_sizes: GuardedVec::new_in(alloc),
                wave_calls: 0,
            };
            let pipe_taken = match take_from_observed(
                Some(native_cx),
                &mut pipe_origin,
                &[pub_key],
                set_id(),
                &lent_pipe,
                TOOLCHAIN,
                &native_clock,
                TakePlant::NONE,
                Some(&probe),
            ) {
                Ok(v) => v,
                Err(e) => panic!("overlapped 3-wave take: {e:?}"),
            };

            assert!(
                probe.overlap_observed.load(Ordering::Acquire),
                "wave 1 Origin::read_batch MUST overlap concurrently with wave 0 BLAKE3 verify worker"
            );
            assert_eq!(
                probe.verify_waves_entered.load(Ordering::Acquire),
                3,
                "all 3 waves must enter overlapped verifier"
            );
            assert_eq!(pipe_origin.wave_batch_sizes.as_slice(), &[SEGMENT_IN_FLIGHT, SEGMENT_IN_FLIGHT, 8]);
            assert_eq!(pipe_taken.how, seq_taken.how);
            assert_eq!(pipe_taken.generation, seq_taken.generation);
            assert_eq!(pipe_taken.records, seq_taken.records);
            assert_eq!(pipe_taken.bytes, seq_taken.bytes);
            assert_eq!(pipe_taken.already, seq_taken.already);
            assert_eq!(pipe_taken.reads, seq_taken.reads);
            assert_eq!(pipe_taken.head_reads, seq_taken.head_reads);
            assert_eq!(
                named_by_root(&lent_pipe, &records),
                Ok(Some(usize::try_from(total_records).unwrap_or(40)))
            );
            assert_lent_matches(&lent_seq, &lent_pipe, &records.public);

            // 4. Overlapped verified pipeline MUST refuse tampered wave-1 segment, leave NO root, and NEVER
            // put the tampered record into the store!
            let (_h_tamp, lent_tamp) = developer_home(&sim_io, &sim_cx, "/dev-tamp", 503);
            let mut tamp_origin = MemOverlapOrigin {
                objects: &tampered_objects,
                probe: None,
                clock: &native_clock,
                wave_batch_sizes: GuardedVec::new_in(alloc),
                wave_calls: 0,
            };
            let tamp_res = take_from_observed(
                Some(native_cx),
                &mut tamp_origin,
                &[pub_key],
                set_id(),
                &lent_tamp,
                TOOLCHAIN,
                &native_clock,
                TakePlant::NONE,
                None,
            );
            match tamp_res {
                Err(TakeError::Segment { why: SegmentWhy::Check(_) | SegmentWhy::Wire(_), .. }) => {}
                other => panic!(
                    "overlapped pipeline MUST refuse tampered wave-1 segment by BLAKE3 check, got {other:?}"
                ),
            }
            assert!(!rooted(&lent_tamp), "refused overlapped take must leave no root");
            let got_tamp = match lent_tamp.get(&CasKey(*target_key)) {
                Ok(v) => v,
                Err(e) => panic!("get: {e:?}"),
            };
            assert!(
                got_tamp.is_none(),
                "ZERO unverified bytes from tampered segment may ever reach place.put_record"
            );

            // Planted-bug control: when forged_wire matched exact wire_len, skipping BLAKE3 verification
            // (`TakePlant::unverified = true`) accepts the forged payload, proving the check is load-bearing.
            if exact_forged {
                let (_h_ctrl, lent_ctrl) = developer_home(&sim_io, &sim_cx, "/dev-ctrl", 504);
                let mut ctrl_origin = MemOverlapOrigin {
                    objects: &tampered_objects,
                    probe: None,
                    clock: &native_clock,
                    wave_batch_sizes: GuardedVec::new_in(alloc),
                    wave_calls: 0,
                };
                let _ctrl_taken = match take_from_observed(
                    Some(native_cx),
                    &mut ctrl_origin,
                    &[pub_key],
                    set_id(),
                    &lent_ctrl,
                    TOOLCHAIN,
                    &native_clock,
                    TakePlant { unverified: true, ..TakePlant::NONE },
                    None,
                ) {
                    Ok(v) => v,
                    Err(e) => panic!("planted unverified control should accept forged payload: {e:?}"),
                };
                let corrupted = match lent_ctrl.get(&CasKey(*target_key)) {
                    Ok(v) => v.expect("present"),
                    Err(e) => panic!("get: {e:?}"),
                };
                assert_ne!(corrupted.bytes, target_val.as_slice(), "planted unverified control must contain flipped bytes");
            }
        });
    }
}

/// The LAN peer is decided once and turned off once ([`PeerUse`]): no answer or a failed first
/// probe keeps it off for the run, unasked; the pinned peer's first failure turns it off, kept
/// with its count; a later wave never asks it again; another peer answering best is not taken.
#[cfg(test)]
mod peer_use_tests {
    use core::net::{IpAddr, Ipv4Addr, SocketAddr};
    use core::time::Duration;

    use blaze_ids::ContentId;

    use super::{LanWave, PeerOff, PeerStep, PeerUse, PeerWhy};
    use crate::peer::{DiscoveredSegzPeer, SegzFetchError};

    const WAIT: Duration = Duration::from_millis(20);

    fn at(last: u8) -> SocketAddr {
        SocketAddr::new(IpAddr::V4(Ipv4Addr::new(192, 168, 1, last)), 4000)
    }

    fn found(last: u8, mask: u32) -> Result<Option<DiscoveredSegzPeer>, SegzFetchError> {
        Ok(Some(DiscoveredSegzPeer { addr: at(last), mask, active_transfers: 0 }))
    }

    #[test]
    fn the_lan_peer_is_decided_once_and_turned_off_once() {
        // No answer at the first wave: off for the run, never asked again.
        let mut peer = PeerUse::Unasked;
        assert_eq!(peer.after_probe(Ok(None), WAIT), None);
        assert_eq!(peer, PeerUse::NoneAnswered { wait: WAIT });
        assert!(!peer.asks(), "a peer that did not answer the first probe is asked again");
        assert_eq!(peer.after_probe(found(2, 1), WAIT), None, "an off peer takes a later answer");

        // A failed first probe: off, with its reason.
        let mut peer = PeerUse::Unasked;
        assert_eq!(peer.after_probe(Err(SegzFetchError::HttpStatus(503)), WAIT), None);
        assert_eq!(peer, PeerUse::ProbeFailed(PeerWhy::Http(503)));
        assert!(!peer.asks());
        assert!(peer.to_string().starts_with("peer: off (the first probe failed: "), "{peer}");

        // An answer pins that peer; another peer answering best later takes nothing.
        let mut peer = PeerUse::Unasked;
        assert_eq!(peer.after_probe(found(2, 0b11), WAIT), Some((at(2), 0b11)));
        peer.served(LanWave { hits: 2, reopened: 1, failed: None });
        assert_eq!(peer.after_probe(found(3, 0b1), WAIT), None, "a second peer was taken mid-run");
        assert_eq!(peer.after_probe(Ok(None), WAIT), None);
        assert!(peer.asks(), "a wave the pinned peer holds nothing of turned it off");
        assert_eq!(peer.after_probe(found(2, 0b1), WAIT), Some((at(2), 0b1)));

        // Its first failure turns it off once; the count of that wave is kept; nothing after.
        let segment = ContentId([7; 32]);
        let mut failed = LanWave { hits: 1, reopened: 0, failed: None };
        failed.add(LanWave::failed(PeerStep::Fetch, Some(segment), PeerWhy::Net));
        failed.add(LanWave::failed(PeerStep::Connect, None, PeerWhy::Net));
        peer.served(failed);
        let off = PeerOff { step: PeerStep::Fetch, segment: Some(segment), why: PeerWhy::Net, failures: 2 };
        assert_eq!(peer, PeerUse::On { addr: at(2), segments: 3, reopened: 1, off: Some(off) });
        assert!(!peer.asks(), "a failed peer is asked again");
        peer.served(LanWave::failed(PeerStep::Row, Some(segment), PeerWhy::NotItsRow));
        assert_eq!(peer, PeerUse::On { addr: at(2), segments: 3, reopened: 1, off: Some(off) }, "a second failure replaced the first");
        let line = peer.to_string();
        assert!(line.contains("served 3 segments") && line.contains("off at its first failure, Fetch") && line.contains("(2 failed in that wave)"), "{line}");

        // A probe failure of the pinned peer turns it off too.
        let mut peer = PeerUse::On { addr: at(2), segments: 0, reopened: 0, off: None };
        assert_eq!(peer.after_probe(Err(SegzFetchError::InvalidHost), WAIT), None);
        assert!(matches!(peer, PeerUse::On { off: Some(PeerOff { step: PeerStep::Probe, why: PeerWhy::InvalidHost, failures: 1, .. }), .. }), "{peer:?}");
    }
}
