//! The fetch machine (sans-IO, rule 14): a plan's units in, effects out, completions in, one
//! [`Outcome`] a unit. It owns no socket, file or clock: the time comes with each call and each
//! request carries its deadline.
//!
//! A unit goes:
//!
//! 1. [`Effect::Lookup`]: does the store hold its key? Held, it is [`Outcome::Present`] and
//!    nothing is asked (a second run fetches nothing).
//!
//!    A crate not held: [`Effect::Local`], the machine's own local step (fetch.md, "End state:
//!    dependencies on the command path", place 2, piece 7): does another tool on this machine
//!    hold its `.crate` (cargo's `registry/cache`)? The bytes found are adopted only through
//!    [`local::adopt_in`] (their SHA-256 against the lock's before one is inflated), into the
//!    record and key the network makes ([`Outcome::Fetched`] with `down` 0,
//!    [`Machine::adopted`]); absent, unreadable or refused, the try is kept
//!    ([`Machine::tried`]) and the unit goes on to the next place in the order, HTTPS. That is
//!    the order's next place, not a retry: the place that refused is never asked again.
//! 2. [`Effect::Http`]: a crate's `.crate` from crates.io's static host; for a git commit, the
//!    advertisement (`info/refs`, protocol v2), then a `fetch` of the commit at depth 1. At most
//!    [`Limits::in_flight_most`] at once, each with a byte limit and a deadline. A request
//!    past its deadline is failed by the machine itself and its late answer ignored.
//! 3. One try (D172, rule 3): any failure (no connection, a reset, a timeout, a 429, a 5xx, a
//!    wrong digest) fails the unit at once with a typed [`Why`], which the caller names with
//!    the unit's source. Nothing is tried again in the command: a failure of the network is
//!    owed, so the NEXT command asks again (blaze-cli engine_check.rs, the Units phase's owed
//!    list), and one that succeeds stands by its key. (Until 2026-11-20 a transient failure
//!    was tried again after a backoff, four tries in all: a command offline waited out every
//!    backoff of every unit to say "no connection (4 tries)".) An answer past a first
//!    request's `most` is asked again sized to its length: a bigger buffer, not a second try.
//! 4. A `.crate`'s SHA-256 is compared with the lock's before a byte is inflated; a git
//!    answer's objects are read by their ids from the pinned commit down. Only then is it
//!    unpacked ([`crate::unpack`]) into a record.
//! 5. The record at its key, whole or not at all, then [`Outcome::Fetched`]. A small record
//!    (stated below [`Limits::reserve_from`]) is made in the heap and kept by [`Effect::Put`];
//!    a large one, and every git commit's, is made in place: [`Effect::Reserve`] asks the store
//!    for a file of the record's largest length, mapped (`blaze_core::reserve` in the
//!    driver), [`Machine::reserved`] writes the record into it, and the driver finishes it at
//!    the length made. Never the whole record in memory.

#![blaze::sans_io]

use core::net::{IpAddr, SocketAddr};

use blaze_git_fetch::PktWhy;
use blaze_ids::ContentId;
use blaze_own::{Alloc, Box, FixedString, FixedVec, Inline, Int as _, String, Vec};
use blaze_own::cap::{Vec as CapVec, VecDeque};
use blaze_text::{Put, Show, Writes as _};

use crate::auth::{AuthToken, ResolveOutcome, ResolvedCredential, UnauthorizedInfo, fixed_truncate};
use crate::index::request;
use crate::local::{self, AdoptRefused, Miss, Try};
use crate::pack::{Fixed, Sink};
use crate::peer::{self, HAVE_MAX_HASHES, HasPacket};
use crate::plan::Unit;
use crate::unpack::{self, Made, UnpackError};
use crate::{Plant, planted};

/// crates.io's static host for `.crate` files (its index's `dl`).
pub const CRATES: &str = "https://static.crates.io/crates/";

const ADVERTISE: [(&str, &str); 1] = [("Git-Protocol", "version=2")];
const UPLOAD: [(&str, &str); 3] = [
    ("Content-Type", "application/x-git-upload-pack-request"),
    ("Accept", "application/x-git-upload-pack-result"),
    ("Git-Protocol", "version=2"),
];

/// Every bound of a fetch (rule 18).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Limits {
    /// Combined WAN and LAN HTTP requests in flight. Zero refuses network work after local misses.
    pub in_flight_most: u32,
    /// Each request's deadline, from when it is asked.
    pub ask_ns: u64,
    /// Bytes of one `.crate`.
    pub crate_most: u64,
    /// Bytes of a git advertisement.
    pub advert_most: u64,
    /// Bytes of one git `fetch` answer.
    pub git_most: u64,
    /// Bytes in flight at once: the sum of every request's `most` (the most its driver may
    /// hold of it) and of every record made but not yet stored. A request waits until its
    /// `most` fits; one alone in flight always goes, so a unit past the budget still ends.
    pub bytes_most: u64,
    /// A first request's `most`, below its step's limit: an answer past it that states its
    /// length is asked again once with that length as its `most` (not counted as a try); one
    /// that does not is asked again with the step's limit held to the budget, past which it
    /// fails.
    pub first_most: u64,
    /// The same for a git `fetch` answer, which is sent in chunks and states no length.
    pub git_first_most: u64,
    /// A `.crate` whose gzip trailer states this many bytes or more is made in place
    /// ([`Effect::Reserve`]); below it, in the heap and put. Every git commit is made in
    /// place: its size is known only once its pack is indexed.
    pub reserve_from: u64,
    /// Whether to emit LAN UDP `PeerProbe`s in parallel with `static.crates.io` at `t = 0`.
    pub peer_race: bool,
    /// Per-request deadline for a LAN peer HTTP fetch, in nanoseconds.
    pub peer_ask_ns: u64,
    pub unpack: unpack::Limits,
}

impl Limits {
    /// 48 requests of at most 1 MiB first for a `.crate`, 32 MiB for a git pack (reth's at
    /// depth 1 is 22 MB), and 512 MiB in flight in all, so a typical fetch never waits on the
    /// budget (48 × 1 MiB and a few packs' 32 MiB), and a git pack past 512 MiB fails, by name.
    pub const REAL: Limits = Limits {
        bytes_most: 512 << 20,
        first_most: 1 << 20,
        git_first_most: 32 << 20,
        in_flight_most: 48,
        ask_ns: 120_000_000_000,
        crate_most: 256 << 20,
        advert_most: 1 << 20,
        git_most: 1 << 30,
        // From blaze-core's `examples/reserve_cost.rs` on an M-series Mac (2026-11-16): a
        // reservation costs a `Put` of the same bytes, 0.88 to 1.01 of it, from 16 KiB to 16 MiB
        // (the two syncs dominate both), so from 16 KiB a record is never whole in the heap.
        reserve_from: 16 << 10,
        peer_race: true,
        peer_ask_ns: 15_000_000_000,
        unpack: unpack::Limits::REAL,
    };
}

/// Which request of a unit an answer is to: a later request of the same unit has another
/// `seq`, so an answer that comes after its deadline is told apart and ignored.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Ask {
    pub unit: u32,
    pub seq: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Method {
    Get,
    Post,
}

/// Download origin and optional credentials for registry `.crate` downloads (issue #315).
///
/// [`blaze_text::DebugForm`] is guaranteed secret-free because [`AuthToken`] redacts itself.
pub struct CrateOrigin {
    /// Human-readable registry name (e.g. `"my-private"`, `"crates-io"`), used in 401 errors.
    pub registry: FixedString<128>,
    /// Sparse index URL (e.g. `"sparse+https://registry.example.com/index/"`).
    pub index_url: FixedString<512>,
    /// `dl` template from the registry's `config.json` (expanded via [`request::crate_url_in`]).
    pub dl: FixedString<512>,
    /// Whether `config.json` declared `"auth-required": true`.
    pub auth_required: bool,
    /// Resolved credential, sent when [`request::should_authenticate`] holds.
    pub credential: Option<ResolvedCredential>,
    /// Description of credential sources checked when `credential` is `None`.
    pub checked_sources: FixedString<256>,
}

impl CrateOrigin {
    /// Builds a [`CrateOrigin`] from a registry's `config.json` `dl` template, `auth_required`,
    /// and credential resolution [`ResolveOutcome`].
    pub fn from_outcome(
        index_url: &str,
        dl: &str,
        auth_required: bool,
        outcome: ResolveOutcome,
        _alloc: Alloc<'_>,
    ) -> CrateOrigin {
        match outcome {
            ResolveOutcome::Found(cred) => CrateOrigin {
                registry: cred.registry,
                index_url: fixed_truncate(index_url),
                dl: fixed_truncate(dl),
                auth_required,
                credential: Some(cred),
                checked_sources: FixedString::new(),
            },
            ResolveOutcome::Missing { registry, checked_sources } => CrateOrigin {
                registry,
                index_url: fixed_truncate(index_url),
                dl: fixed_truncate(dl),
                auth_required,
                credential: None,
                checked_sources,
            },
        }
    }
}

/// What the machine asks its driver to do.
pub enum Effect<'a> {
    /// Whether the store holds `key`: answer with [`Machine::looked`].
    Lookup { unit: u32, key: ContentId },
    /// An HTTP/HTTPS request: answer with [`Machine::answered`]. A body past `most` bytes is not
    /// read ([`NetFailure::TooBig`]); `deadline_ns` is on the clock the machine is given.
    /// `https_only` is `true` for WAN origins and `false` for plain-HTTP LAN peers; `redirects`
    /// is `0` for LAN peers so a rogue peer cannot redirect to SSRF targets.
    /// `authorization` carries a redacted [`AuthToken`] for authenticated WAN registry requests
    /// and is ALWAYS `None` for LAN peers.
    Http {
        ask: Ask,
        method: Method,
        url: String<Alloc<'a>>,
        headers: &'static [(&'static str, &'static str)],
        authorization: Option<Box<AuthToken, Alloc<'a>>>,
        body: FixedVec<u8, 256>,
        most: u64,
        deadline_ns: u64,
        https_only: bool,
        redirects: u8,
    },
    /// Broadcast/multicast a `BLZP` `HAVE` datagram asking LAN peers which of `hashes`
    /// (at most 32 SHA-256 digests) they hold, tagged with `nonce`. Fire-and-forget at `t = 0`:
    /// never delays `static.crates.io`, and a driver without UDP simply ignores it.
    PeerProbe { nonce: u64, hashes: FixedVec<[u8; 32], HAVE_MAX_HASHES> },
    /// Cancel an in-flight HTTP request (`ask`) after a race loss, a ban or a deadline.
    Cancel { ask: Ask },
    /// Keep `record` at `key`, whole or not at all: answer with [`Machine::stored`].
    Put { unit: u32, key: ContentId, record: Vec<u8, Alloc<'a>> },
    /// Reserve `room` bytes in place for `unit`'s record at `key` (a writable mapping of a
    /// scratch file, `blaze_core::reserve::Reserve`), keeping the body of the answer last
    /// given for `unit`: answer with [`Machine::reserved`], then finish the reservation at the
    /// length it gives (or abandon it at `None`), then [`Machine::stored`].
    Reserve { unit: u32, key: ContentId, room: u64 },
    /// Whether this machine holds crate `unit`'s `.crate` in another tool's cache
    /// ([`crate::FetchIo::local_archive`]): answer with [`Machine::local_found`], and when it
    /// gives [`Adopt::Reserve`], reserve as for [`Effect::Reserve`], writing with
    /// [`Machine::adopt_into`]. Asked only for a [`Unit::Crate`] the store does not hold, once,
    /// before any HTTP for it.
    Local { unit: u32 },
}

/// The answer to [`Effect::Local`]: what the driver's IO found of a crate's archive on this
/// machine. The bytes of [`LocalArchive::Found`] are given beside it, and are believed of
/// nothing: the lock's SHA-256 decides.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LocalArchive {
    /// No place on the machine holds a file of that name.
    Absent,
    /// A file was read whole into the buffer the IO was given.
    Found,
    /// A file is there and could not be read (`why`: permissions, an IO error, past the IO's
    /// own bound): the try is named, and the unit goes on to HTTPS.
    Unreadable { why: &'static str },
}

/// What the driver does after [`Machine::local_found`].
#[must_use]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Adopt {
    /// Nothing more for this answer: the record is queued ([`Effect::Put`]) or the unit is on its
    /// way to HTTPS (the next [`Machine::poll`] says).
    Done,
    /// Reserve `room` bytes in place at `key` for the unit, now, while the archive's bytes are
    /// still the driver's, and write them with [`Machine::adopt_into`]; then finish, abandon or
    /// answer [`Machine::stored`] as for [`Effect::Reserve`].
    Reserve { key: ContentId, room: u64 },
}

/// A bug planted in the local step by a test, to show its oracle catches it: only ever in this
/// crate's tests.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LocalPlant {
    None,
    /// A found archive is made into a record without its SHA-256 compared to the lock's.
    AdoptBeforeChecksum,
}

#[cfg(test)]
thread_local! {
    pub(crate) static LOCAL_PLANT: core::cell::Cell<LocalPlant> = const { core::cell::Cell::new(LocalPlant::None) };
}

/// Whether `plant` is planted: only ever in this crate's tests.
#[cfg(test)]
pub(crate) fn local_planted(plant: LocalPlant) -> bool {
    LOCAL_PLANT.get() == plant
}

/// Whether `plant` is planted: never, outside tests.
#[cfg(not(test))]
#[inline(always)]
pub(crate) fn local_planted(_plant: LocalPlant) -> bool {
    false
}

/// One local try of a unit: what the place gave, and an unreadable file's reason.
#[derive(Clone, PartialEq, Eq, Debug)]
struct LocalTry {
    miss: Miss,
    why: Option<&'static str>,
}

/// An answer to [`Effect::Http`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Reply<'b> {
    /// The final answer after redirects, its whole body.
    Body { status: u16, bytes: &'b [u8] },
    Failed(NetFailure),
}

/// Why a request had no answer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NetFailure {
    /// No connection was made (name lookup, connect).
    Connect,
    /// The connection broke, or the body ended short of its length.
    Reset,
    /// The driver's own deadline passed.
    Timeout,
    /// The body was longer than the request's `most`; `said` is its length as the answer
    /// stated it (`Content-Length`), when it did, read before any of the body.
    TooBig { said: Option<u64> },
    /// Refused for good: TLS, a redirect off HTTPS, a malformed answer.
    Refused,
}

impl NetFailure {
    pub fn name(self) -> &'static str {
        match self {
            NetFailure::Connect => "no connection",
            NetFailure::Reset => "the connection broke",
            NetFailure::Timeout => "no answer by its deadline",
            NetFailure::TooBig { .. } => "an answer past its byte limit",
            NetFailure::Refused => "refused (TLS, a redirect off https, or a malformed answer)",
        }
    }
}

/// Why the store did not keep a record.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StoreFailure {
    Io,
    Full,
}

/// Why a unit failed.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Why {
    /// The server answered `status` to the one try (D172).
    Status { status: u16 },
    /// The one try had no answer (D172).
    Net { failure: NetFailure },
    /// A body longer than its limit came anyway.
    TooBig { most: u64, got: u64 },
    /// The `.crate`'s SHA-256 is not the lock's.
    Mismatch { want: [u8; 32], got: [u8; 32] },
    Unpack(UnpackError),
    /// git's advertisement is not protocol v2's.
    Git(PktWhy),
    Store(StoreFailure),
}

// Why has no request-detail payload. These all reject the same unit before
// sending an HTTP request. Keep that permanent refusal distinct from IO errors.
fn request_refused(reason: request::NameRefused) -> Why {
    use request::NameRefused;
    match reason {
        NameRefused::Empty | NameRefused::Char { .. } | NameRefused::TooLong { .. }
        | NameRefused::UrlTooLong => Why::Net { failure: NetFailure::Refused },
    }
}

impl Show for Why {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Why::Status { status: 401 } => out.str("401 Unauthorized: the registry requires valid credentials"),
            Why::Status { status } => out.str("the server answered ").int(*status),
            Why::Net { failure } => out.str(failure.name()),
            Why::TooBig { most, got } => out.str("an answer of ").byte_count(*got).str(", past its limit of ").byte_count(*most),
            Why::Mismatch { want, got } => {
                out.str("its sha256 is ").hex_bytes(got).str(", not the lock's ").hex_bytes(want)
            }
            Why::Unpack(why) => out.show(why),
            Why::Git(why) => out.str("git's advertisement is not protocol v2's: ").str(unpack::pkt_why(why)),
            Why::Store(StoreFailure::Io) => out.str("the store did not keep it: a write failed"),
            Why::Store(StoreFailure::Full) => out.str("the store did not keep it: the disk is full"),
        };
    }
}

/// A unit's end, or that it has none yet.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Outcome {
    Pending,
    /// The store held its record: nothing was asked.
    Present,
    /// Fetched, checked and kept: `down` bytes downloaded, `files` and `bytes` in the record;
    /// for a git commit, how its pack's base cache did.
    Fetched { down: u64, files: u32, bytes: u64, cache: Option<blaze_git_fetch::CacheStats> },
    Failed(Why),
}

/// A unit's failure and the unit, for printing.
pub struct Failed<'u, 'l, 'a> {
    pub unit: &'u Unit<'l, 'a>,
    pub why: &'u Why,
}

impl Show for Failed<'_, '_, '_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.show(self.unit).str(": ").show(self.why);
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Step {
    Crate,
    Advert,
    GitFetch,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Phase {
    /// Not wanted.
    Idle,
    /// Wanted, its lookup not yet asked.
    Wanted,
    Looking,
    LocalQueued,
    /// Not held: the driver is asked for a local archive ([`Effect::Local`]).
    Local,
    /// A local archive found and a reservation asked for its record ([`Adopt::Reserve`]): the
    /// driver keeps the archive's bytes until [`Machine::adopt_into`].
    Adopting,
    Ready(Step),
    Asked { step: Step, seq: u32, deadline: u64 },
    /// WAN request failed (deferred in `wan_deferred`), waiting on a queued or active LAN request.
    WaitingPeer,
    ReserveQueued,
    /// A reservation asked: the driver keeps the answer's body until [`Machine::reserved`].
    Reserving,
    PutQueued,
    Storing(Made),
    Done,
}

impl Phase {
    fn wan_deadline(self) -> Option<u64> {
        match self {
            Self::Asked { deadline, .. } => Some(deadline),
            Self::Idle | Self::Wanted | Self::Looking | Self::LocalQueued | Self::Local
            | Self::Adopting | Self::Ready(_) | Self::WaitingPeer | Self::ReserveQueued
            | Self::Reserving | Self::PutQueued | Self::Storing(_) | Self::Done => None,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct PeerFlight {
    seq: u32,
    peer: SocketAddr,
    most: u64,
    deadline: u64,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct PendingPeer {
    peer: SocketAddr,
    most: u64,
    active_transfers: u32,
}

#[derive(Clone, Copy)]
struct State {
    phase: Phase,
    seq: u32,
    down: u64,
    /// The next or current request's `most`: 0 for the step's first.
    most: u64,
    /// Bytes of the record made and not yet stored.
    held: u64,
    /// The record was made from an archive found on the machine, not downloaded.
    adopted: bool,
    /// One candidate per unit. The FIFO holds only its unit index.
    pending_peer: Option<PendingPeer>,
    /// Whether the active WAN request carried an `Authorization` header.
    token_sent: bool,
    /// Active LAN peer HTTP request racing WAN for this unit.
    peer: Option<PeerFlight>,
}

/// The machine: see the module.
pub struct Machine<'p, 'l, 'a> {
    units: &'p [Unit<'l, 'a>],
    buffers: Buffers<'a>,
    limits: Limits,
    peer_wins: u64,
    rejected_peers: u64,
    left: usize,
    settled: u64,
    stale: u64,
    /// Bytes in flight: requests' `most`s and records not yet stored ([`Limits::bytes_most`]).
    in_flight: u64,
    /// The most `in_flight` reached.
    in_flight_peak: u64,
}

// Keep teardown independent of the machine's borrowed plan.
struct Buffers<'a> {
    states: CapVec<State>,
    outcomes: CapVec<Outcome>,
    /// Optional per-unit registry download origin and credentials (for private/auth-required
    /// sparse registries).
    crate_origins: CapVec<Option<Box<CrateOrigin, Alloc<'a>>>>,
    /// Optional default registry download origin and credentials applied to any crate unit
    /// without a per-unit entry in `crate_origins`.
    default_crate_origin: Option<Box<CrateOrigin, Alloc<'a>>>,
    /// Structured secret-free 401 diagnostic for units that received HTTP 401.
    unauthorized: CapVec<Option<UnauthorizedInfo>>,
    /// Units wanted and not yet looked up, in the order wanted.
    lookups: VecDeque<u32>,
    /// Crates not held, their local archive not yet asked for, in order.
    locals: VecDeque<u32>,
    /// A unit's local try, once its local step gave nothing adopted.
    tried: CapVec<Option<LocalTry>>,
    /// Deferred WAN failure while a LAN peer request is still in flight for the unit.
    wan_deferred: CapVec<Option<Why>>,
    ready: VecDeque<u32>,
    asked: CapVec<u32>,
    /// Units with an active LAN peer HTTP request in flight.
    peer_asked: CapVec<u32>,
    /// Queued LAN peer HTTP requests waiting for an in-flight slot / budget.
    peer_ready: VecDeque<u32>,
    /// Each local miss contributes at most one probe, independent of WAN retries.
    unprobed: VecDeque<u32>,
    /// In-flight cancellation effects waiting to be emitted.
    cancels: VecDeque<Ask>,
    /// Sent UDP `HAVE` probe batches, mapping `nonce` -> probed unit indices.
    probes: CapVec<core::ops::Range<usize>>,
    probe_units: CapVec<u32>,
    /// Peer IPs permanently banned for this command (SHA-256 mismatch, redirect, or refusal).
    banned_peers: CapVec<IpAddr>,
    puts: VecDeque<(u32, Made, Vec<u8, Alloc<'a>>)>,
    reserves: VecDeque<(u32, ContentId, u64)>,
    alloc: Alloc<'a>,
}

// All internal buffers grow under this one grant. Queued records keep their
// own allocator because ownership passes directly to Effect::Put.
impl Drop for Buffers<'_> {
    fn drop(&mut self) {
        with alloc = self.alloc {
            self.states.clear_and_free();
            self.outcomes.clear_and_free();
            self.crate_origins.clear_and_free();
            self.unauthorized.clear_and_free();
            self.tried.clear_and_free();
            self.wan_deferred.clear_and_free();
            self.asked.clear_and_free();
            self.peer_asked.clear_and_free();
            self.probes.clear_and_free();
            self.banned_peers.clear_and_free();
            self.probe_units.clear_and_free();
            blaze_own::replace_linear(&mut self.lookups, VecDeque::new()).free();
            blaze_own::replace_linear(&mut self.locals, VecDeque::new()).free();
            blaze_own::replace_linear(&mut self.ready, VecDeque::new()).free();
            blaze_own::replace_linear(&mut self.peer_ready, VecDeque::new()).free();
            blaze_own::replace_linear(&mut self.unprobed, VecDeque::new()).free();
            blaze_own::replace_linear(&mut self.cancels, VecDeque::new()).free();
            blaze_own::replace_linear(&mut self.puts, VecDeque::new()).free();
            blaze_own::replace_linear(&mut self.reserves, VecDeque::new()).free();
        }
    }
}

impl<'p, 'l, 'a> Machine<'p, 'l, 'a> {
    /// A machine wanting every unit of `units`, in order: a whole lock's fetch.
    pub fn new(units: &'p [Unit<'l, 'a>], limits: Limits, alloc: Alloc<'a>) -> Machine<'p, 'l, 'a> {
        let mut machine = Machine::wanting(units, limits, alloc);
        for idx in 0..units.len() {
            if let Ok(unit) = u32::try_from(idx) {
                machine.want(unit);
            } else {
                // No effect can address this unit. Keep its failure visible in outcomes().
                let Some(state) = machine.buffers.states.get_mut(idx) else { break };
                let Some(outcome) = machine.buffers.outcomes.get_mut(idx) else { break };
                state.phase = Phase::Done;
                *outcome = Outcome::Failed(Why::Net { failure: NetFailure::Refused });
                machine.settled += 1;
            }
        }
        machine
    }

    /// A machine over `units` wanting none yet: each is fetched once [`Machine::want`] names
    /// it, so a command whose `Fetch` tasks stand on their records asks for nothing, and one
    /// that runs a few shares one budget and one set of in-flight limits among them.
    pub fn wanting(units: &'p [Unit<'l, 'a>], limits: Limits, alloc: Alloc<'a>) -> Machine<'p, 'l, 'a> {
        let mut limits = limits;
        limits.crate_most = limits.crate_most.min(Limits::REAL.crate_most);
        limits.advert_most = limits.advert_most.min(Limits::REAL.advert_most);
        limits.git_most = limits.git_most.min(Limits::REAL.git_most);
        // One slot per materialized unit, never preallocate from a wire count.
        let initial = units.len().min(65_536);
        let mut machine = Machine {
            units,
            limits,
            peer_wins: 0,
            rejected_peers: 0,
            buffers: Buffers {
                states: CapVec::new(),
                outcomes: CapVec::new(),
                crate_origins: CapVec::new(),
                default_crate_origin: None,
                unauthorized: CapVec::new(),
                lookups: VecDeque::new(),
                locals: VecDeque::new(),
                tried: CapVec::new(),
                wan_deferred: CapVec::new(),
                ready: VecDeque::new(),
                asked: CapVec::new(),
                peer_asked: CapVec::new(),
                peer_ready: VecDeque::new(),
                unprobed: VecDeque::new(),
                cancels: VecDeque::new(),
                probe_units: CapVec::new(),
                probes: CapVec::new(),
                banned_peers: CapVec::new(),
                puts: VecDeque::new(),
                reserves: VecDeque::new(),
                alloc,
            },
            left: 0,
            settled: 0,
            stale: 0,
            in_flight: 0,
            in_flight_peak: 0,
        };
        with alloc = alloc {
            machine.buffers.states.reserve(initial);
            machine.buffers.outcomes.reserve(initial);
            machine.buffers.crate_origins.reserve(initial);
            machine.buffers.unauthorized.reserve(initial);
            machine.buffers.tried.reserve(initial);
            machine.buffers.wan_deferred.reserve(initial);
            for _ in units {
                machine.buffers.states.push(State {
                    phase: Phase::Idle,
                    seq: 0,
                    down: 0,
                    most: 0,
                    held: 0,
                    adopted: false,
                    pending_peer: None,
                    token_sent: false,
                    peer: None,
                });
                machine.buffers.outcomes.push(Outcome::Pending);
                machine.buffers.crate_origins.push(None);
                machine.buffers.unauthorized.push(None);
                machine.buffers.tried.push(None);
                machine.buffers.wan_deferred.push(None);
            }
        }
        machine
    }

    /// Configures a per-unit registry download origin and optional credentials for `unit`.
    pub fn set_crate_origin(&mut self, unit: u32, origin: CrateOrigin) {
        let idx = unit.widen_to::<usize>();
        if let Some(slot) = self.buffers.crate_origins.get_mut(idx) {
            *slot = Some(Box::new_in(origin, self.buffers.alloc));
        }
    }

    /// Configures a default registry download origin and optional credentials used for any crate
    /// unit without a per-unit override in [`Machine::set_crate_origin`].
    pub fn set_default_crate_origin(&mut self, origin: CrateOrigin) {
        self.buffers.default_crate_origin = Some(Box::new_in(origin, self.buffers.alloc));
    }

    /// Structured, secret-free 401 diagnostic for `unit` when its request received HTTP 401.
    pub fn unauthorized(&self, unit: u32) -> Option<&UnauthorizedInfo> {
        let idx = unit.widen_to::<usize>();
        self.buffers.unauthorized.get(idx)?.as_ref()
    }

    fn origin_for(&self, idx: usize) -> Option<&CrateOrigin> {
        self.buffers.crate_origins
            .get(idx)
            .and_then(|o| o.as_deref())
            .or(self.buffers.default_crate_origin.as_deref())
    }

    fn is_private_or_authenticated(&self, idx: usize) -> bool {
        let Some(origin) = self.origin_for(idx) else {
            return false;
        };
        origin.auth_required
            || request::should_authenticate(
                origin.index_url.as_str(),
                origin.auth_required,
                origin.credential.is_some(),
            )
    }

    fn make_unauthorized_info(&self, idx: usize, token_sent: bool) -> UnauthorizedInfo {
        if let Some(origin) = self.origin_for(idx) {
            let registry = if origin.registry.is_empty() {
                origin.index_url.as_str()
            } else {
                origin.registry.as_str()
            };
            let mut source = String::new_in(self.buffers.alloc);
            if token_sent {
                if let Some(cred) = origin.credential.as_ref() {
                    cred.source.show(&mut source);
                } else {
                    source.str("configured credentials");
                }
            } else if !origin.checked_sources.is_empty() {
                source.str(origin.checked_sources.as_str());
            } else {
                source.str("none configured");
            }
            UnauthorizedInfo::new(registry, source.as_str(), token_sent)
        } else {
            UnauthorizedInfo::new(crate::auth::DEFAULT_REGISTRY_NAME, "none configured", token_sent)
        }
    }

    /// The next effect to do at `now`, or `None` until a completion comes or
    /// [`Machine::next_deadline`] passes.
    pub fn poll(&mut self, now: u64) -> Option<Effect<'a>> {
        self.expire(now);
        if let Some(ask) = self.buffers.cancels.pop_front() {
            return Some(Effect::Cancel { ask });
        }
        if let Some(unit) = self.buffers.lookups.pop_front() {
            let idx = unit.widen_to::<usize>();
            let key = self.units.get(idx)?.key();
            self.buffers.states.get_mut(idx)?.phase = Phase::Looking;
            return Some(Effect::Lookup { unit, key });
        }
        if let Some(unit) = self.buffers.locals.pop_front() {
            self.buffers.states.get_mut(unit.widen_to::<usize>())?.phase = Phase::Local;
            return Some(Effect::Local { unit });
        }
        if let Some((unit, made, record)) = self.buffers.puts.pop_front() {
            let idx = unit.widen_to::<usize>();
            self.buffers.states.get_mut(idx)?.phase = Phase::Storing(made);
            let key = self.units.get(idx)?.key();
            return Some(Effect::Put { unit, key, record });
        }
        if let Some((unit, key, room)) = self.buffers.reserves.pop_front() {
            self.buffers.states.get_mut(unit.widen_to::<usize>())?.phase = Phase::Reserving;
            return Some(Effect::Reserve { unit, key, room });
        }
        // Emit a fire-and-forget LAN UDP `HAVE` probe batch (at most 32 hashes) at `t = 0`
        // before draining `ready`, so LAN discovery runs strictly in parallel with WAN and
        // never delays `static.crates.io`.
        if self.limits.peer_race {
            if let Some(probe) = self.next_peer_probe() {
                return Some(probe);
            }
        }
        // Both dispatch paths return on the first launch, so one slot check covers both.
        let cap = usize::try_from(self.limits.in_flight_most).unwrap_or(usize::MAX);
        if self.buffers.asked.len().saturating_add(self.buffers.peer_asked.len()) >= cap {
            return None;
        }
        if let Some(effect) = self.next_peer_http(now) {
            return Some(effect);
        }
        // In order: the first ready unit waits for its bytes to fit, and none passes it.
        while let Some(&unit) = self.buffers.ready.front() {
            // A peer can finish before this WAN request gets a slot. Discard that
            // entry once here instead of scanning the entire queue on each win.
            let state = self.buffers.states.get(unit.widen_to::<usize>())?;
            let Phase::Ready(step) = state.phase else {
                self.buffers.ready.pop_front();
                continue;
            };
            let most = if state.most != 0 { state.most } else { self.first_most(step) };
            let alone = self.in_flight == 0;
            if alone || self.in_flight.checked_add(most).is_some_and(|n| n <= self.limits.bytes_most) {
                self.buffers.ready.pop_front();
                match self.ask(unit, step, most, now) {
                    Ok(effect) => return Some(effect),
                    Err(why) => {
                        self.wan_fail_or_wait(unit, why);
                        continue;
                    }
                }
            }
            break;
        }
        None
    }

    /// Batches up to [`HAVE_MAX_HASHES`] unprobed `Unit::Crate` units currently in `ready`
    /// into one [`Effect::PeerProbe`].
    fn next_peer_probe(&mut self) -> Option<Effect<'a>> {
        let first = self.buffers.probe_units.len();
        let mut hashes = FixedVec::<[u8; 32], HAVE_MAX_HASHES>::new();
        while !hashes.is_full() {
            let Some(unit) = self.buffers.unprobed.pop_front() else { break };
            let idx = unit.widen_to::<usize>();
            // Never broadcast private / authenticated registry crate checksums over LAN UDP.
            if self.is_private_or_authenticated(idx) {
                continue;
            }
            if let Some(&Unit::Crate { sha256, .. }) = self.units.get(idx) {
                if hashes.try_push(sha256).is_err() { break; }
                with alloc = self.buffers.alloc { self.buffers.probe_units.push(unit); }
            }
        }
        if hashes.is_empty() {
            return None;
        }
        // Batches are append-only and each consumes at least one distinct u32 unit.
        with alloc = self.buffers.alloc { self.buffers.probes.push(first..self.buffers.probe_units.len()); }
        let nonce = self.buffers.probes.len().widen_to::<u64>();
        Some(Effect::PeerProbe { nonce, hashes })
    }

    /// With a shared slot available, launch the next eligible peer request if its bytes fit.
    fn next_peer_http(&mut self, now: u64) -> Option<Effect<'a>> {
        while let Some(&unit) = self.buffers.peer_ready.front() {
            let idx = unit.widen_to::<usize>();
            let state = *self.buffers.states.get(idx)?;
            let Some(pending) = state.pending_peer else {
                // The WAN request won before this candidate got a slot.
                self.buffers.peer_ready.pop_front();
                continue;
            };
            let eligible = matches!(
                state.phase,
                Phase::Ready(Step::Crate) | Phase::Asked { step: Step::Crate, .. } | Phase::WaitingPeer
            ) && state.peer.is_none()
                && !self.is_peer_banned(pending.peer.ip());
            // Repeated peer resizes must leave sequence numbers for all three WAN attempts.
            if !eligible || state.seq >= u32::MAX - 3 {
                self.buffers.peer_ready.pop_front();
                self.buffers.states.get_mut(idx)?.pending_peer = None;
                self.finish_peer_failure(unit);
                continue;
            }
            let most = if pending.most != 0 { pending.most } else { self.first_most(Step::Crate) };
            let alone = self.in_flight == 0;
            if !alone && !self.in_flight.checked_add(most).is_some_and(|n| n <= self.limits.bytes_most) {
                // Byte budget tight right now; wait without blocking WAN.
                break;
            }
            self.buffers.peer_ready.pop_front();
            self.buffers.states.get_mut(idx)?.pending_peer = None;
            let Unit::Crate { sha256, .. } = self.units.get(idx)? else {
                self.finish_peer_failure(unit);
                continue;
            };
            let mut url = String::new_in(self.buffers.alloc);
            peer::format_crate_url(pending.peer, sha256, &mut url);
            let deadline = now.saturating_add(self.limits.peer_ask_ns.min(self.limits.ask_ns));
            let st = self.buffers.states.get_mut(idx)?;
            st.seq = st.seq.saturating_add(1);
            let seq = st.seq;
            st.peer = Some(PeerFlight { seq, peer: pending.peer, most, deadline });
            self.hold(most);
            with alloc = self.buffers.alloc { self.buffers.peer_asked.push(unit); }
            return Some(Effect::Http {
                ask: Ask { unit, seq },
                method: Method::Get,
                url,
                headers: &[],
                authorization: None,
                body: FixedVec::new(),
                most,
                deadline_ns: deadline,
                https_only: false,
                redirects: 0,
            });
        }
        None
    }

    /// Processes a unicast `HAS` reply from `peer_addr`: validates LAN-only SSRF filter,
    /// ban list, and probe `nonce`, then queues plain-HTTP `GET /v1/crate/<sha256>` races
    /// against `SocketAddr::new(peer_addr.ip(), has.tcp_port)` for matching still-in-flight
    /// crate units.
    pub fn peer_replied(&mut self, peer_addr: SocketAddr, has: HasPacket, _now: u64) {
        if !self.limits.peer_race {
            return;
        }
        let ip = peer_addr.ip();
        if !peer::is_lan_ip(ip) {
            self.rejected_peers = self.rejected_peers.saturating_add(1);
            return;
        }
        if has.tcp_port == 0 || has.mask == 0 || self.is_peer_banned(ip) {
            return;
        }
        let probe = match usize::try_from(has.nonce) {
            Ok(n) if n > 0 => self.buffers.probes.get(n - 1).and_then(|range| self.buffers.probe_units.get(range.clone())),
            Ok(_) | Err(_) => None,
        };
        let Some(probe) = probe else {
            self.stale = self.stale.saturating_add(1);
            return;
        };
        let peer_http = SocketAddr::new(ip, has.tcp_port);
        for (bit, &unit) in probe.iter().enumerate() {
            let Ok(shift) = u32::try_from(bit) else { break };
            if shift >= 32 || (has.mask & (1u32 << shift)) == 0 {
                continue;
            }
            let Ok(idx) = usize::try_from(unit) else { continue };
            let Some(state) = self.buffers.states.get_mut(idx) else { continue };
            let eligible = matches!(
                state.phase,
                Phase::Ready(Step::Crate) | Phase::Asked { step: Step::Crate, .. } | Phase::WaitingPeer
            ) && state.peer.is_none();
            if !eligible {
                continue;
            }
            if let Some(existing) = state.pending_peer.as_mut() {
                if has.active_transfers < existing.active_transfers {
                    existing.peer = peer_http;
                    existing.active_transfers = has.active_transfers;
                }
            } else {
                state.pending_peer = Some(PendingPeer {
                    peer: peer_http,
                    most: 0,
                    active_transfers: has.active_transfers,
                });
                with alloc = self.buffers.alloc { self.buffers.peer_ready.push_back(unit); }
            }
        }
    }

    /// Number of units won by a SHA-256-verified LAN peer.
    pub fn peer_wins(&self) -> u64 {
        self.peer_wins
    }

    /// Number of peer replies rejected by the LAN/SSRF IP filter.
    pub fn rejected_peers(&self) -> u64 {
        self.rejected_peers
    }

    /// Whether `ip` has been permanently banned for this command (mismatch, redirect, or refusal).
    pub fn is_peer_banned(&self, ip: IpAddr) -> bool {
        self.buffers.banned_peers.iter().any(|&banned| banned == ip)
    }

    fn ban_peer(&mut self, ip: IpAddr) {
        if !self.is_peer_banned(ip) {
            with alloc = self.buffers.alloc { self.buffers.banned_peers.push(ip); }
        }
        // A resized peer request can be the only remaining work for a unit.
        // Settle its deferred failure even if no further HTTP slot opens.
        for _ in 0..self.buffers.peer_ready.len() {
            let Some(unit) = self.buffers.peer_ready.pop_front() else { break };
            let idx = unit.widen_to::<usize>();
            let Some(state) = self.buffers.states.get_mut(idx) else { return };
            if let Some(pending) = state.pending_peer {
                if pending.peer.ip() == ip {
                    state.pending_peer = None;
                    self.finish_peer_failure(unit);
                } else {
                    with alloc = self.buffers.alloc { self.buffers.peer_ready.push_back(unit); }
                }
            }
        }
        let mut at = 0;
        while let Some(&unit) = self.buffers.peer_asked.get(at) {
            let Ok(idx) = usize::try_from(unit) else {
                at += 1;
                continue;
            };
            let flight = self.buffers.states.get_mut(idx).and_then(|st| st.peer.take_if(|pf| pf.peer.ip() == ip));
            if let Some(pf) = flight {
                self.buffers.peer_asked.remove_swap(at);
                self.in_flight -= pf.most;
                with alloc = self.buffers.alloc { self.buffers.cancels.push_back(Ask { unit, seq: pf.seq }); }
                self.finish_peer_failure(unit);
            } else {
                at += 1;
            }
        }
    }

    fn cancel_peer_flight(&mut self, unit: u32) {
        let Ok(idx) = usize::try_from(unit) else { return };
        let Some(state) = self.buffers.states.get_mut(idx) else { return };
        state.pending_peer = None;
        if let Some(pf) = state.peer.take() {
            self.buffers.peer_asked.retain_mut(|u| *u != unit);
            self.in_flight -= pf.most;
            with alloc = self.buffers.alloc { self.buffers.cancels.push_back(Ask { unit, seq: pf.seq }); }
        }
    }

    fn finish_peer_failure(&mut self, unit: u32) {
        let Ok(idx) = usize::try_from(unit) else { return };
        let Some(&st) = self.buffers.states.get(idx) else { return };
        if st.phase == Phase::WaitingPeer
            && st.peer.is_none()
            && st.pending_peer.is_none()
        {
            let why = self.buffers
                .wan_deferred
                .get_mut(idx)
                .and_then(Option::take)
                .unwrap_or(Why::Net { failure: NetFailure::Refused });
            self.fail(unit, why);
        }
    }

    fn wan_fail_or_wait(&mut self, unit: u32, why: Why) {
        let Ok(idx) = usize::try_from(unit) else { return };
        let Some(st) = self.buffers.states.get_mut(idx) else { return };
        if st.peer.is_some() || st.pending_peer.is_some() {
            let Some(deferred) = self.buffers.wan_deferred.get_mut(idx) else { return };
            *deferred = Some(why);
            st.phase = Phase::WaitingPeer;
        } else {
            self.fail(unit, why);
        }
    }

    fn first_most(&self, step: Step) -> u64 {
        let first = if step == Step::GitFetch { self.limits.git_first_most } else { self.limits.first_most };
        self.most(step).min(first)
    }

    /// The most bytes in flight at once so far ([`Limits::bytes_most`]).
    pub fn in_flight_peak(&self) -> u64 {
        self.in_flight_peak
    }

    fn hold(&mut self, bytes: u64) {
        self.in_flight += bytes;
        self.in_flight_peak = self.in_flight_peak.max(self.in_flight);
    }

    fn hold_for(&mut self, unit: u32, bytes: u64, phase: Phase) -> Option<()> {
        // Unlike a request, a local archive or expanded record can grow past the budget.
        if bytes > u64::MAX - self.in_flight {
            self.fail(unit, Why::TooBig { most: u64::MAX - self.in_flight, got: bytes });
            return None;
        }
        let state = self.buffers.states.get_mut(unit.widen_to::<usize>())?;
        state.held = bytes;
        state.phase = phase;
        self.hold(bytes);
        Some(())
    }

    fn queue_record(&mut self, unit: u32, record: Vec<u8, Alloc<'a>>, made: Made) {
        if self.hold_for(unit, record.len().widen_to::<u64>(), Phase::PutQueued).is_some() {
            with alloc = self.buffers.alloc { self.buffers.puts.push_back((unit, made, record)); }
        }
    }

    fn take_room<'m>(&mut self, unit: u32, held: u64, room: Result<&'m mut [u8], StoreFailure>) -> Option<&'m mut [u8]> {
        self.buffers.states.get_mut(unit.widen_to::<usize>())?.held = 0;
        self.in_flight -= held;
        match room {
            Ok(room) => Some(room),
            Err(failure) => {
                self.fail(unit, Why::Store(failure));
                None
            }
        }
    }

    /// Wants `unit`: its record is looked up, then fetched if the store lacks it, and it has an
    /// outcome before [`Machine::is_done`] is true again. False, and nothing done, for a unit
    /// that is not one of the machine's or is wanted already.
    pub fn want(&mut self, unit: u32) -> bool {
        match self.buffers.states.get_mut(unit.widen_to::<usize>()) {
            Some(state) if state.phase == Phase::Idle => {
                state.phase = Phase::Wanted;
                with alloc = self.buffers.alloc { self.buffers.lookups.push_back(unit); }
                self.left += 1;
                true
            }
            Some(_) | None => false,
        }
    }

    /// The store holds `unit`'s record, or not.
    pub fn looked(&mut self, unit: u32, held: bool) {
        let Some(state) = self.buffers.states.get_mut(unit.widen_to::<usize>()) else { return };
        if state.phase != Phase::Looking {
            self.stale = self.stale.saturating_add(1);
            return;
        }
        if held {
            self.finish(unit, Outcome::Present);
            return;
        }
        let Some(source) = self.units.get(unit.widen_to::<usize>()) else { return };
        match source {
            // The order's second place before the network: this machine's archives.
            Unit::Crate { .. } => {
                state.phase = Phase::LocalQueued;
                with alloc = self.buffers.alloc { self.buffers.locals.push_back(unit); }
            }
            Unit::Git { .. } => {
                if self.limits.in_flight_most == 0 {
                    self.fail(unit, Why::Net { failure: NetFailure::Refused });
                    return;
                }
                state.phase = Phase::Ready(Step::Advert);
                with alloc = self.buffers.alloc { self.buffers.ready.push_back(unit); }
            }
        }
    }

    /// The unit `unit` names: what [`Effect::Local`]'s driver looks for.
    /// An out-of-range id returns a Git unit with an empty repository, zero OID and no packages.
    pub fn unit(&self, unit: u32) -> &'p Unit<'l, 'a> {
        // An invalid id must never alias a real dependency, even for an empty plan.
        const INVALID: &Unit<'static, 'static> = &Unit::Git {
            repo: "",
            commit: blaze_git_fetch::Oid([0; 20]),
            packages: 0,
        };
        self.units.get(unit.widen_to::<usize>()).unwrap_or(INVALID)
    }

    /// The allocator the machine's buffers come from: a driver's buffer for a local archive is
    /// made in it.
    pub fn alloc(&self) -> Alloc<'a> {
        self.buffers.alloc
    }

    /// The answer to [`Effect::Local`] for `unit`: `found`, and with [`LocalArchive::Found`]
    /// the archive's whole bytes. Found bytes are adopted only through [`local::adopt_in`] (the
    /// lock's SHA-256 first); a small record is queued as [`Effect::Put`], a large one asks the
    /// driver to reserve it now ([`Adopt::Reserve`]). Absent, unreadable or refused, the try is
    /// kept ([`Machine::tried`]) and the unit goes on to HTTPS.
    pub fn local_found(&mut self, unit: u32, found: LocalArchive, archive: &[u8]) -> Adopt {
        let Some(state) = self.buffers.states.get(unit.widen_to::<usize>()).copied() else { return Adopt::Done };
        if state.phase != Phase::Local {
            self.stale = self.stale.saturating_add(1);
            return Adopt::Done;
        }
        match found {
            LocalArchive::Absent => self.to_network(unit, Miss::Absent, None),
            LocalArchive::Unreadable { why } => self.to_network(unit, Miss::Unreadable, Some(why)),
            LocalArchive::Found if archive.len().widen_to::<u64>() > self.limits.crate_most => {
                self.to_network(unit, Miss::Unreadable, Some("local archive exceeds download limit"));
            }
            LocalArchive::Found => {
                let room = unpack::crate_room(archive, &self.limits.unpack);
                if room.stated >= self.limits.reserve_from {
                    // Made in place: the archive's bytes, still the driver's, are held against
                    // the budget until `adopt_into`.
                    let Some(source) = self.units.get(unit.widen_to::<usize>()) else { return Adopt::Done };
                    let key = source.key();
                    if self.hold_for(unit, archive.len().widen_to::<u64>(), Phase::Adopting).is_none() {
                        return Adopt::Done;
                    }
                    return Adopt::Reserve { key, room: room.most };
                }
                match self.adopt(unit, archive, Vec::new_in(self.buffers.alloc)) {
                    Ok((record, made)) => {
                        let Some(state) = self.buffers.states.get_mut(unit.widen_to::<usize>()) else { return Adopt::Done };
                        state.adopted = true;
                        self.queue_record(unit, record, made);
                    }
                    Err(refused) => self.to_network(unit, Miss::Refused(refused), None),
                }
            }
        }
        Adopt::Done
    }

    /// The reservation [`Adopt::Reserve`] asked for `unit`, or why the store made none, with
    /// `archive`, the bytes the driver kept from [`Effect::Local`]. They are adopted into the
    /// reservation's bytes only through [`local::adopt_in`]: `Some(len)` is the length to
    /// finish it at, then answer [`Machine::stored`]; `None`, the reservation is abandoned and
    /// the unit failed (the store's [`Why`]), went on to HTTPS (the archive refused, the try
    /// kept), or the call was stale.
    pub fn adopt_into(&mut self, unit: u32, archive: &[u8], room: Result<&mut [u8], StoreFailure>) -> Option<u64> {
        let state = self.buffers.states.get(unit.widen_to::<usize>()).copied()?;
        if state.phase != Phase::Adopting {
            self.stale = self.stale.saturating_add(1);
            return None;
        }
        let room = self.take_room(unit, state.held, room)?;
        if archive.len().widen_to::<u64>() > state.held {
            self.to_network(unit, Miss::Unreadable, Some("local archive grew after reservation"));
            return None;
        }
        match self.adopt(unit, archive, Fixed::new(room)) {
            Ok((out, made)) => {
                let len = out.written();
                self.buffers.states.get_mut(unit.widen_to::<usize>())?.adopted = true;
                self.hold_for(unit, len, Phase::Storing(made))?;
                Some(len)
            }
            Err(refused) => {
                self.to_network(unit, Miss::Refused(refused), None);
                None
            }
        }
    }

    /// `unit`'s record made from `archive`, found on this machine, into `out`: by
    /// [`local::adopt_in`] alone, which compares its SHA-256 with the lock's before a byte is
    /// inflated.
    fn adopt<S: Sink>(&self, unit: u32, archive: &[u8], out: S) -> Result<(S, Made), AdoptRefused> {
        let unit = self.units.get(unit.widen_to::<usize>()).ok_or(AdoptRefused::NotACrate)?;
        local::adopt_in(unit, archive, &self.limits.unpack, out, self.buffers.alloc)
    }

    /// The local step gave nothing adopted: the try is kept and `unit` goes on to the order's
    /// next place, the registry over HTTPS (never this place again).
    fn to_network(&mut self, unit: u32, miss: Miss, why: Option<&'static str>) {
        let Some(tried) = self.buffers.tried.get_mut(unit.widen_to::<usize>()) else { return };
        *tried = Some(LocalTry { miss, why });
        if self.limits.in_flight_most == 0 {
            self.fail(unit, Why::Net { failure: NetFailure::Refused });
            return;
        }
        if self.limits.peer_race {
            with alloc = self.buffers.alloc { self.buffers.unprobed.push_back(unit); }
        }
        let Some(state) = self.buffers.states.get_mut(unit.widen_to::<usize>()) else { return };
        state.phase = Phase::Ready(Step::Crate);
        with alloc = self.buffers.alloc { self.buffers.ready.push_back(unit); }
    }

    /// What the local step gave `unit` when it adopted nothing, as one try of the finding that
    /// names every place ([`local::Tried`]); `None` when it was not asked or adopted.
    pub fn tried(&self, unit: u32) -> Option<Try<'static>> {
        let tried = self.buffers.tried.get(unit.widen_to::<usize>())?.as_ref()?;
        Some(Try { place: local::CARGO_CACHE, miss: tried.miss.clone() })
    }

    /// Why `unit`'s local archive could not be read ([`LocalArchive::Unreadable`]), as the IO
    /// said.
    pub fn unreadable(&self, unit: u32) -> Option<&'static str> {
        self.buffers.tried.get(unit.widen_to::<usize>())?.as_ref()?.why
    }

    /// Whether `unit`'s record was made from an archive found on this machine (its outcome is
    /// [`Outcome::Fetched`] with `down` 0) rather than downloaded.
    pub fn adopted(&self, unit: u32) -> bool {
        self.buffers.states.get(unit.widen_to::<usize>()).is_some_and(|state| state.adopted)
    }

    /// The answer to `ask`. No time is taken: nothing waits on an answer (no backoff, D172), and
    /// a deadline is checked at the next [`Machine::poll`].
    pub fn answered(&mut self, ask: Ask, reply: Reply<'_>) {
        let Ok(idx) = usize::try_from(ask.unit) else { return };
        let Some(state) = self.buffers.states.get(idx).copied() else { return };
        if let Some(pf) = state.peer.filter(|pf| pf.seq == ask.seq) {
            self.peer_answered(ask.unit, pf, reply);
            return;
        }
        let Phase::Asked { step, seq, .. } = state.phase else {
            self.stale = self.stale.saturating_add(1);
            return;
        };
        if seq != ask.seq {
            self.stale = self.stale.saturating_add(1);
            return;
        }
        self.buffers.asked.retain_mut(|it| *it != ask.unit);
        self.in_flight -= state.most;
        let unit = ask.unit;
        match reply {
            // Past a first request's `most`: asked again once, sized to the answer.
            Reply::Failed(NetFailure::TooBig { said }) if state.most < self.most(step) => {
                // At most three requests: the first, then the stated length (once, from the
                // first; past the budget it waits to go alone), then, for an answer that states
                // none, the step's limit held to the budget. Each `most` is above the last.
                let limit = self.most(step);
                let first = state.most == self.first_most(step);
                let most = match said {
                    Some(said) if said > limit => {
                        self.wan_fail_or_wait(unit, Why::TooBig { most: limit, got: said });
                        return;
                    }
                    Some(said) if first && said > state.most => said,
                    Some(_) | None if limit.min(self.limits.bytes_most) > state.most => limit.min(self.limits.bytes_most),
                    Some(_) | None => {
                        self.wan_fail_or_wait(unit, Why::Net { failure: NetFailure::TooBig { said } });
                        return;
                    }
                };
                let Some(state) = self.buffers.states.get_mut(idx) else { return };
                state.most = most;
                state.phase = Phase::Ready(step);
                with alloc = self.buffers.alloc { self.buffers.ready.push_back(unit); }
            }
            // One try (D172): every other failure, the network's or the server's, is the unit's
            // outcome now, never a backoff and a second ask.
            Reply::Failed(failure) => self.wan_fail_or_wait(unit, Why::Net { failure }),
            Reply::Body { status: 401, .. } => {
                let info = self.make_unauthorized_info(idx, state.token_sent);
                if let Some(slot) = self.buffers.unauthorized.get_mut(idx) {
                    *slot = Some(info);
                }
                self.wan_fail_or_wait(unit, Why::Status { status: 401 });
            }
            Reply::Body { status, .. } if status != 200 => self.wan_fail_or_wait(unit, Why::Status { status }),
            Reply::Body { bytes, .. } => {
                let most = state.most;
                let got_len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
                if got_len > most {
                    self.wan_fail_or_wait(unit, Why::TooBig { most, got: got_len });
                    return;
                }
                let Some(state) = self.buffers.states.get_mut(idx) else { return };
                state.down += got_len;
                self.take(unit, step, bytes);
            }
        }
    }

    /// Handles a reply to a LAN peer HTTP request. Never fails the unit on peer errors,
    /// timeouts, redirects, or SHA-256 mismatches; bans malicious/corrupted peers permanently
    /// for the command and lets `static.crates.io` win.
    fn peer_answered(&mut self, unit: u32, pf: PeerFlight, reply: Reply<'_>) {
        let Ok(idx) = usize::try_from(unit) else { return };
        self.buffers.peer_asked.retain_mut(|u| *u != unit);
        self.in_flight -= pf.most;
        if let Some(st) = self.buffers.states.get_mut(idx) {
            st.peer = None;
        }
        match reply {
            Reply::Body { status: 200, bytes } => {
                let got_len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
                if got_len > pf.most {
                    self.ban_peer(pf.peer.ip());
                    self.finish_peer_failure(unit);
                    return;
                }
                let Some(&Unit::Crate { sha256, .. }) = self.units.get(idx) else {
                    self.finish_peer_failure(unit);
                    return;
                };
                let Ok(verified) = unpack::VerifiedCrate::verify(bytes, sha256) else {
                    self.ban_peer(pf.peer.ip());
                    self.finish_peer_failure(unit);
                    return;
                };
                // SHA-256 verified! Cancel the racing WAN request and unpack this `.crate`.
                let Some(st) = self.buffers.states.get_mut(idx) else { return };
                match st.phase {
                    Phase::Asked { seq: wan_seq, .. } => {
                        let wan_most = st.most;
                        self.buffers.asked.retain_mut(|u| *u != unit);
                        self.in_flight -= wan_most;
                        with alloc = self.buffers.alloc { self.buffers.cancels.push_back(Ask { unit, seq: wan_seq }); }
                    }
                    Phase::Ready(Step::Crate) | Phase::WaitingPeer => {}
                    Phase::Idle | Phase::Wanted | Phase::Looking | Phase::LocalQueued | Phase::Local
                    | Phase::Adopting | Phase::Ready(Step::Advert | Step::GitFetch)
                    | Phase::ReserveQueued | Phase::Reserving | Phase::PutQueued
                    | Phase::Storing(_) | Phase::Done => {
                        self.stale = self.stale.saturating_add(1);
                        return;
                    }
                }
                if let Some(slot) = self.buffers.wan_deferred.get_mut(idx) {
                    *slot = None;
                }
                self.peer_wins = self.peer_wins.saturating_add(1);
                if let Some(st) = self.buffers.states.get_mut(idx) {
                    st.down += got_len;
                }
                self.unpack_verified_crate(unit, verified);
            }
            Reply::Body { status, .. } if (300..400).contains(&status) => {
                // Redirects from a LAN peer are forbidden (SSRF vector) -> permanent ban.
                self.ban_peer(pf.peer.ip());
                self.finish_peer_failure(unit);
            }
            Reply::Failed(NetFailure::Refused) => {
                // Redirect refused (`redirects: 0`) or malformed peer HTTP -> permanent ban.
                self.ban_peer(pf.peer.ip());
                self.finish_peer_failure(unit);
            }
            Reply::Failed(NetFailure::TooBig { said: Some(said) })
                if pf.most == self.first_most(Step::Crate) && said > pf.most && said <= self.limits.crate_most =>
            {
                if !self.is_peer_banned(pf.peer.ip()) {
                    let Some(state) = self.buffers.states.get_mut(idx) else { return };
                    state.pending_peer = Some(PendingPeer {
                        peer: pf.peer,
                        most: said,
                        active_transfers: 0,
                    });
                    with alloc = self.buffers.alloc { self.buffers.peer_ready.push_back(unit); }
                }
                self.finish_peer_failure(unit);
            }
            Reply::Body { .. } | Reply::Failed(_) => {
                self.finish_peer_failure(unit);
            }
        }
    }

    /// Unpacks a `.crate` whose SHA-256 has ALREADY been verified against the lock.
    fn unpack_verified_crate(&mut self, unit: u32, verified: unpack::VerifiedCrate<'_>) {
        let bytes = verified.bytes();
        let Ok(idx) = usize::try_from(unit) else { return };
        let limits = self.limits.unpack;
        let Some(Unit::Crate { name, version, .. }) = self.units.get(idx) else { return };
        let room = unpack::crate_room(bytes, &limits);
        if room.stated >= self.limits.reserve_from {
            let body_len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
            self.reserve(unit, body_len, room.most);
            return;
        }
        match unpack::verified_record_in(name, version, verified, &limits, Vec::new_in(self.buffers.alloc), self.buffers.alloc) {
            Ok((record, made)) => self.queue_record(unit, record, made),
            Err(why) => self.fail(unit, Why::Unpack(why)),
        }
    }

    /// The store kept `unit`'s record, or did not.
    pub fn stored(&mut self, unit: u32, kept: Result<(), StoreFailure>) {
        let Some(state) = self.buffers.states.get(unit.widen_to::<usize>()).copied() else { return };
        let Phase::Storing(made) = state.phase else {
            self.stale = self.stale.saturating_add(1);
            return;
        };
        self.in_flight -= state.held;
        let Some(slot) = self.buffers.states.get_mut(unit.widen_to::<usize>()) else { return };
        slot.held = 0;
        match kept {
            Ok(()) => {
                self.finish(unit, Outcome::Fetched { down: state.down, files: made.files, bytes: made.bytes, cache: made.cache })
            }
            Err(failure) => self.fail(unit, Why::Store(failure)),
        }
    }

    /// The earliest time something is due without a completion: a request's deadline (there is
    /// no backoff: one try, D172).
    pub fn next_deadline(&self) -> Option<u64> {
        let wan = self.buffers.asked.iter().filter_map(|unit| self.buffers.states.get((*unit).widen_to::<usize>())?.phase.wan_deadline());
        let peer = self.buffers.peer_asked.iter().filter_map(|unit| {
            let idx = (*unit).widen_to::<usize>();
            self.buffers.states.get(idx)?.peer.map(|pf| pf.deadline)
        });
        wan.chain(peer).min()
    }

    /// Every unit wanted has its outcome and the driver has received every cancellation.
    pub fn is_done(&self) -> bool {
        self.left == 0 && self.buffers.cancels.is_empty()
    }

    /// Number of units that have transitioned to a terminal [`Outcome`] so far (strictly
    /// monotonic: used by drivers to verify per-unit forward progress under rule 18).
    pub fn settled(&self) -> u64 {
        self.settled
    }

    /// An out-of-range id reports the same refusal as an unaddressable plan entry.
    pub fn outcome(&self, unit: u32) -> &Outcome {
        self.buffers.outcomes.get(unit.widen_to::<usize>()).unwrap_or(&Outcome::Failed(Why::Net { failure: NetFailure::Refused }))
    }

    pub fn outcomes(&self) -> &[Outcome] {
        &self.buffers.outcomes
    }

    /// Answers that came for no request in flight (after their deadline, or twice).
    pub fn stale(&self) -> u64 {
        self.stale
    }

    fn most(&self, step: Step) -> u64 {
        match step {
            Step::Crate => self.limits.crate_most,
            Step::Advert => self.limits.advert_most,
            Step::GitFetch => self.limits.git_most,
        }
    }

    /// Requests past their deadline failed as timeouts, at once (one try, D172).
    fn expire(&mut self, now: u64) {
        let mut at = 0;
        while let Some(&unit) = self.buffers.asked.get(at) {
            let Some(&state) = self.buffers.states.get(unit.widen_to::<usize>()) else { return };
            if let Phase::Asked { seq, deadline, .. } = state.phase {
                if deadline > now {
                    at += 1;
                    continue;
                }
                self.buffers.asked.remove_swap(at);
                self.in_flight -= state.most;
                with alloc = self.buffers.alloc { self.buffers.cancels.push_back(Ask { unit, seq }); }
                self.wan_fail_or_wait(unit, Why::Net { failure: NetFailure::Timeout });
            } else {
                at += 1;
            }
        }
        let mut pat = 0;
        while let Some(&unit) = self.buffers.peer_asked.get(pat) {
            let Ok(idx) = usize::try_from(unit) else {
                pat += 1;
                continue;
            };
            let expired = self.buffers.states.get_mut(idx).and_then(|st| st.peer.take_if(|pf| pf.deadline <= now));
            if let Some(pf) = expired {
                self.buffers.peer_asked.remove_swap(pat);
                self.in_flight -= pf.most;
                with alloc = self.buffers.alloc { self.buffers.cancels.push_back(Ask { unit, seq: pf.seq }); }
                self.finish_peer_failure(unit);
            } else {
                pat += 1;
            }
        }
    }

    fn ask(&mut self, unit: u32, step: Step, most: u64, now: u64) -> Result<Effect<'a>, Why> {
        let alloc = self.buffers.alloc;
        let idx = unit.widen_to::<usize>();
        let mut url = String::new_in(alloc);
        let mut body = FixedVec::new();
        let mut authorization: Option<Box<AuthToken, Alloc<'a>>> = None;
        let (method, headers): (Method, &'static [(&'static str, &'static str)]) = match (self.units.get(idx), step) {
            (Some(Unit::Crate { name, version, sha256, .. }), Step::Crate | Step::Advert | Step::GitFetch) => {
                if let Some(origin) = self.origin_for(idx) {
                    request::crate_url_in(origin.dl.as_str(), name, version.as_str(), sha256, &mut url)
                        .map_err(request_refused)?;
                    if !planted(Plant::DropAuth)
                        && request::should_authenticate(
                            origin.index_url.as_str(),
                            origin.auth_required,
                            origin.credential.is_some(),
                        )
                    {
                        authorization = origin.credential.as_ref().map(|cred| Box::new_in(cred.token.clone_in(alloc), alloc));
                    }
                } else {
                    request::check_name(name).map_err(request_refused)?;
                    let fixed = CRATES.len() + 2 * name.len() + "/-.crate".len();
                    if version.len() > request::MAX_URL_BYTES.saturating_sub(fixed) {
                        return Err(Why::Net { failure: NetFailure::Refused });
                    }
                    url.str(CRATES).str(name).str("/").str(name).str("-").str(version).str(".crate");
                }
                (Method::Get, &[])
            }
            (Some(Unit::Git { repo, commit, .. }), step) => {
                let base = repo.trim_end_matches('/');
                let suffix = match step {
                    Step::Advert => "/info/refs?service=git-upload-pack",
                    Step::Crate | Step::GitFetch => "/git-upload-pack",
                };
                if base.len() > request::MAX_URL_BYTES - suffix.len() {
                    return Err(Why::Net { failure: NetFailure::Refused });
                }
                url.str(base).str(suffix);
                match step {
                    Step::Advert => (Method::Get, ADVERTISE.as_slice()),
                    Step::Crate | Step::GitFetch => {
                        // Protocol v2 sends ten packet lines including one SHA-1 want and depth 1.
                        // The external encoder requires a legacy Vec. Keep that adapter on the stack.
                        let scratch = Inline::<256>::new();
                        let mut encoded = Vec::try_with_capacity_in(body.capacity(), &scratch)
                            .map_err(|why| Why::Git(PktWhy::Alloc(why)))?;
                        blaze_git_fetch::fetch_request(*commit, 1, &mut encoded).map_err(Why::Git)?;
                        if body.try_extend(encoded.as_slice().iter().copied()).is_err() {
                            return Err(Why::Git(PktWhy::Length));
                        }
                        (Method::Post, UPLOAD.as_slice())
                    }
                }
            }
            (None, Step::Crate | Step::Advert | Step::GitFetch) => (Method::Get, &[]),
        };
        let token_sent = authorization.is_some();
        let deadline = now.saturating_add(self.limits.ask_ns);
        self.hold(most);
        let mut ask = Ask { unit, seq: 0 };
        if let Some(state) = self.buffers.states.get_mut(idx) {
            state.most = most;
            state.seq += 1;
            state.token_sent = token_sent;
            state.phase = Phase::Asked { step, seq: state.seq, deadline };
            ask = Ask { unit, seq: state.seq };
        }
        with alloc = self.buffers.alloc { self.buffers.asked.push(unit); }
        Ok(Effect::Http {
            ask,
            method,
            url,
            headers,
            authorization,
            body,
            most,
            deadline_ns: deadline,
            https_only: true,
            redirects: 10,
        })
    }

    /// A whole answer of `step`, its length checked: verified, then unpacked or followed.
    fn take(&mut self, unit: u32, step: Step, bytes: &[u8]) {
        let Some(source) = self.units.get(unit.widen_to::<usize>()) else { return };
        match (source, step) {
            (Unit::Crate { sha256, .. }, Step::Crate | Step::Advert | Step::GitFetch) => {
                let verified = match unpack::VerifiedCrate::verify(bytes, *sha256) {
                    Ok(verified) => verified,
                    Err(got) => {
                        self.wan_fail_or_wait(unit, Why::Mismatch { want: *sha256, got });
                        return;
                    }
                };
                self.cancel_peer_flight(unit);
                self.unpack_verified_crate(unit, verified);
            }
            (Unit::Git { .. }, Step::Advert) => match blaze_git_fetch::check_advertisement(bytes) {
                Ok(()) => {
                    let Some(state) = self.buffers.states.get_mut(unit.widen_to::<usize>()) else { return };
                    state.most = 0;
                    state.phase = Phase::Ready(Step::GitFetch);
                    with alloc = self.buffers.alloc { self.buffers.ready.push_back(unit); }
                }
                Err(why) => self.fail(unit, Why::Git(why)),
            },
            (Unit::Git { .. }, Step::Crate | Step::GitFetch) => {
                self.reserve(unit, bytes.len().widen_to::<u64>(), unpack::git_room(&self.limits.unpack))
            }
        }
    }

    /// Whether `unit` waits for a reservation ([`Effect::Reserve`], asked or about to be): the
    /// answer last given for it is to be kept until [`Machine::reserved`], and no other is.
    pub fn reserving(&self, unit: u32) -> bool {
        self.buffers.states.get(unit.widen_to::<usize>()).is_some_and(|state| {
            matches!(state.phase, Phase::ReserveQueued | Phase::Reserving)
        })
    }

    /// Asks for `unit`'s record to be made in place, in `room` bytes; the answer's `body`
    /// bytes, which the driver keeps until [`Machine::reserved`], are held against the budget.
    fn reserve(&mut self, unit: u32, body: u64, room: u64) {
        let Some(source) = self.units.get(unit.widen_to::<usize>()) else { return };
        let key = source.key();
        if self.hold_for(unit, body, Phase::ReserveQueued).is_some() {
            with alloc = self.buffers.alloc { self.buffers.reserves.push_back((unit, key, room)); }
        }
    }

    /// The reservation [`Effect::Reserve`] asked for `unit`, or why the store made none, with
    /// `body`, the answer the driver kept. The record is written into the reservation's bytes:
    /// `Some(len)` is the length to finish it at, then answer [`Machine::stored`]; `None`, the
    /// unit failed (a typed [`Why`]) or the call was stale, and the reservation is abandoned.
    pub fn reserved(&mut self, unit: u32, body: &[u8], room: Result<&mut [u8], StoreFailure>) -> Option<u64> {
        let state = self.buffers.states.get(unit.widen_to::<usize>()).copied()?;
        let Phase::Reserving = state.phase else {
            self.stale = self.stale.saturating_add(1);
            return None;
        };
        let room = self.take_room(unit, state.held, room)?;
        if body.len().widen_to::<u64>() > state.held {
            self.fail(unit, Why::TooBig { most: state.held, got: body.len().widen_to::<u64>() });
            return None;
        }
        let limits = self.limits.unpack;
        let out = Fixed::new(room);
        let made = match self.units.get(unit.widen_to::<usize>())? {
            Unit::Crate { name, version, sha256, .. } => {
                unpack::crate_record_in(name, version, *sha256, body, &limits, out, self.buffers.alloc)
            }
            Unit::Git { commit, .. } => {
                unpack::git_record_in(*commit, body, self.limits.git_most, &limits, out, self.buffers.alloc)
            }
        };
        match made {
            Ok((out, made)) => {
                let len = out.written();
                self.hold_for(unit, len, Phase::Storing(made))?;
                Some(len)
            }
            Err(why) => {
                self.fail(unit, Why::Unpack(why));
                None
            }
        }
    }

    fn fail(&mut self, unit: u32, why: Why) {
        self.finish(unit, Outcome::Failed(why));
    }

    fn finish(&mut self, unit: u32, outcome: Outcome) {
        let Some(state) = self.buffers.states.get_mut(unit.widen_to::<usize>()) else { return };
        let Some(slot) = self.buffers.outcomes.get_mut(unit.widen_to::<usize>()) else { return };
        state.phase = Phase::Done;
        *slot = outcome;
        self.left -= 1;
        self.settled += 1;
    }
}

#[cfg(test)]
mod test_debug {
    use core::fmt;
    use blaze_manifest::lock::LockId;

    use super::*;

    fn sample_unit(sha256: [u8; 32]) -> Unit<'static, 'static> {
        let version = blaze_own::String::from_str_in("1.0.0", blaze_own::testing::heap().alloc());
        Unit::Crate { package: LockId(0), name: "demo", version, sha256 }
    }

    #[test]
    fn local_and_put_completions_require_dispatch() {
        let archive = crate::tests::make_crate("demo", "1.0.0", b"pub fn demo() {}");
        let units = [sample_unit(blaze_sha256::digest(archive.as_slice()))];
        let limits = Limits { reserve_from: u64::MAX, ..Limits::REAL };
        let mut m = Machine::new(&units, limits, blaze_own::testing::heap().alloc());
        assert!(matches!(m.poll(0), Some(Effect::Lookup { .. })));
        m.looked(0, false);
        assert_eq!(m.local_found(0, LocalArchive::Absent, &[]), Adopt::Done);
        assert_eq!(m.stale(), 1);
        assert!(matches!(m.poll(0), Some(Effect::Local { .. })));
        assert_eq!(m.local_found(0, LocalArchive::Found, archive.as_slice()), Adopt::Done);
        let held = m.in_flight;
        assert!(held > 0);
        m.stored(0, Ok(()));
        assert_eq!(m.stale(), 2);
        assert_eq!(m.in_flight, held);
        assert_eq!(m.outcome(0), &Outcome::Pending);
        assert!(matches!(m.poll(0), Some(Effect::Put { unit: 0, .. })));
        m.stored(0, Err(StoreFailure::Full));
        assert_eq!(m.outcome(0), &Outcome::Failed(Why::Store(StoreFailure::Full)));
        assert_eq!(m.in_flight, 0);
        assert!(m.is_done());
    }

    #[test]
    fn reservation_keeps_body_but_rejects_completion_until_dispatch() {
        let archive = crate::tests::make_crate("demo", "1.0.0", b"pub fn demo() {}");
        let body = archive.as_slice();
        let units = [sample_unit(blaze_sha256::digest(body))];
        let limits = Limits { reserve_from: 0, peer_race: false, ..Limits::REAL };
        let mut m = Machine::new(&units, limits, blaze_own::testing::heap().alloc());
        assert!(matches!(m.poll(0), Some(Effect::Lookup { .. })));
        m.looked(0, false);
        assert!(matches!(m.poll(0), Some(Effect::Local { .. })));
        assert_eq!(m.local_found(0, LocalArchive::Absent, &[]), Adopt::Done);
        let Some(Effect::Http { ask, .. }) = m.poll(0) else { panic!("missing WAN") };
        m.answered(ask, Reply::Body { status: 200, bytes: body });
        assert!(m.reserving(0));
        assert_eq!(m.reserved(0, body, Err(StoreFailure::Io)), None);
        assert_eq!(m.stale(), 1);
        assert_eq!(m.in_flight, u64::try_from(body.len()).expect("fixture size"));
        assert!(matches!(m.poll(0), Some(Effect::Reserve { unit: 0, .. })));
        assert!(m.reserving(0));
        assert_eq!(m.reserved(0, body, Err(StoreFailure::Full)), None);
        assert_eq!(m.outcome(0), &Outcome::Failed(Why::Store(StoreFailure::Full)));
        assert_eq!(m.in_flight, 0);
        assert!(!m.reserving(0));
        assert!(m.is_done());
    }

    #[test]
    fn wan_and_peer_share_one_slot_in_either_order() {
        let units = [sample_unit([1; 32])];
        let limits = Limits { in_flight_most: 1, ..Limits::REAL };
        let addr = SocketAddr::from(([192, 168, 1, 5], 5000));
        for peer_first in [false, true] {
            let mut m = Machine::new(&units, limits, blaze_own::testing::heap().alloc());
            assert!(matches!(m.poll(0), Some(Effect::Lookup { unit: 0, .. })));
            m.looked(0, false);
            assert!(matches!(m.poll(0), Some(Effect::Local { unit: 0 })));
            assert_eq!(m.local_found(0, LocalArchive::Absent, &[]), Adopt::Done);
            let Some(Effect::PeerProbe { nonce, .. }) = m.poll(0) else { panic!("missing probe") };
            let has = HasPacket { nonce, mask: 1, tcp_port: 5000, active_transfers: 0 };
            if peer_first {
                m.peer_replied(addr, has, 0);
            }
            let Some(Effect::Http { ask, https_only, .. }) = m.poll(0) else { panic!("missing first request") };
            assert_eq!(https_only, !peer_first);
            if !peer_first {
                m.peer_replied(addr, has, 0);
            }
            assert!(m.poll(0).is_none());
            m.answered(ask, Reply::Failed(NetFailure::Connect));
            let Some(Effect::Http { https_only, .. }) = m.poll(0) else { panic!("slot was not reused") };
            assert_eq!(https_only, peer_first);
        }
    }

    #[test]
    fn queued_resize_losing_its_peer_preserves_wan_failure() {
        let units = [sample_unit([1; 32])];
        let mut m = Machine::new(&units, Limits::REAL, blaze_own::testing::heap().alloc());
        assert!(matches!(m.poll(0), Some(Effect::Lookup { unit: 0, .. })));
        m.looked(0, false);
        assert!(matches!(m.poll(0), Some(Effect::Local { unit: 0 })));
        assert!(matches!(m.local_found(0, LocalArchive::Absent, &[]), Adopt::Done));
        let Some(Effect::PeerProbe { nonce, .. }) = m.poll(0) else { panic!("missing probe") };
        let Some(Effect::Http { ask: wan, https_only: true, .. }) = m.poll(0) else { panic!("missing WAN") };
        let addr = SocketAddr::from(([192, 168, 1, 5], 5000));
        m.peer_replied(addr, HasPacket { nonce, mask: 1, tcp_port: 5000, active_transfers: 0 }, 0);
        let Some(Effect::Http { ask: lan, https_only: false, most, .. }) = m.poll(0) else { panic!("missing LAN") };
        m.answered(wan, Reply::Failed(NetFailure::Connect));
        m.answered(lan, Reply::Failed(NetFailure::TooBig { said: Some(most + 1) }));
        assert!(!m.is_done());
        m.ban_peer(addr.ip());
        assert!(m.is_done());
        assert_eq!(m.settled(), 1);
        assert_eq!(m.outcome(0), &Outcome::Failed(Why::Net { failure: NetFailure::Connect }));
        assert_eq!(m.in_flight, 0);
        assert!(m.poll(0).is_none());
    }

    #[test]
    fn no_network_slots_settles_local_miss() {
        let units = [sample_unit([1; 32])];
        let limits = Limits { in_flight_most: 0, ..Limits::REAL };
        let mut m = Machine::new(&units, limits, blaze_own::testing::heap().alloc());
        assert!(matches!(m.poll(0), Some(Effect::Lookup { .. })));
        m.looked(0, false);
        assert!(matches!(m.poll(0), Some(Effect::Local { .. })));
        assert!(matches!(m.local_found(0, LocalArchive::Absent, &[]), Adopt::Done));
        assert!(m.poll(0).is_none());
        assert!(m.is_done());
        assert_eq!(m.outcome(0), &Outcome::Failed(Why::Net { failure: NetFailure::Refused }));
    }

    #[test]
    fn timeout_cancels_wan_once_before_completion() {
        let units = [sample_unit([1; 32])];
        let limits = Limits { peer_race: false, ..Limits::REAL };
        let mut m = Machine::new(&units, limits, blaze_own::testing::heap().alloc());
        assert!(matches!(m.poll(0), Some(Effect::Lookup { .. })));
        m.looked(0, false);
        assert!(matches!(m.poll(0), Some(Effect::Local { .. })));
        assert!(matches!(m.local_found(0, LocalArchive::Absent, &[]), Adopt::Done));
        let Some(Effect::Http { ask, deadline_ns, .. }) = m.poll(0) else { panic!("missing WAN") };
        m.expire(deadline_ns);
        assert!(!m.is_done());
        assert!(matches!(m.poll(deadline_ns), Some(Effect::Cancel { ask: cancelled }) if cancelled == ask));
        assert!(m.is_done());
        m.answered(ask, Reply::Failed(NetFailure::Reset));
        assert_eq!(m.outcome(0), &Outcome::Failed(Why::Net { failure: NetFailure::Timeout }));
        assert_eq!(m.stale(), 1);
        assert!(m.poll(deadline_ns).is_none());
    }

    #[test]
    fn wan_deadline_only_while_asked() {
        let asked = Phase::Asked { step: Step::Crate, seq: 1, deadline: 0 };
        assert_eq!(asked.wan_deadline(), Some(0));
        assert_eq!(Phase::Ready(Step::Crate).wan_deadline(), None);
        assert_eq!(Phase::WaitingPeer.wan_deadline(), None);
        assert_eq!(Phase::Reserving.wan_deadline(), None);
    }

    impl fmt::Debug for Effect<'_> {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match self {
                Effect::Lookup { unit, key } => f.debug_struct("Lookup").field("unit", unit).field("key", key).finish(),
                Effect::Http {
                    ask,
                    method,
                    url,
                    headers,
                    authorization,
                    body,
                    most,
                    deadline_ns,
                    https_only,
                    redirects,
                } => f
                    .debug_struct("Http")
                    .field("ask", ask)
                    .field("method", method)
                    .field("url", &url.as_str())
                    .field("headers", headers)
                    .field("authorization", &authorization.as_deref())
                    .field("body_len", &body.len())
                    .field("most", most)
                    .field("deadline_ns", deadline_ns)
                    .field("https_only", https_only)
                    .field("redirects", redirects)
                    .finish(),
                Effect::PeerProbe { nonce, hashes } => {
                    f.debug_struct("PeerProbe").field("nonce", nonce).field("hashes_len", &hashes.len()).finish()
                }
                Effect::Cancel { ask } => f.debug_struct("Cancel").field("ask", ask).finish(),
                Effect::Put { unit, key, record } => {
                    f.debug_struct("Put").field("unit", unit).field("key", key).field("record_len", &record.len()).finish()
                }
                Effect::Reserve { unit, key, room } => {
                    f.debug_struct("Reserve").field("unit", unit).field("key", key).field("room", room).finish()
                }
                Effect::Local { unit } => f.debug_struct("Local").field("unit", unit).finish(),
            }
        }
    }
}
