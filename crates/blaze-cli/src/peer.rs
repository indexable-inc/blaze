//! `blaze peer [--bind <ip>:0] [--udp-port 41729] [--idle-secs 1800] [--segments <dir>]`:
//! zero-trust LAN `.crate` and `BZS1` (`segz-`) compressed segment cache peer server.
//!
//! On startup, scans `<CARGO_HOME>/registry/cache/<crates.io-folder>/*.crate` once (indexing by
//! exact 32-byte SHA-256) and optionally `--segments <dir>` for `Namespace::PUBLIC` `BZS1`
//! (`segz-<blake3>`) or canonical `BLPS` (`seg-<blake3>`) segments (always served compressed as
//! `BZS1` over the wire — zero uncompressed segment transfer bloat, zero path traversal).
//! Listens on UDP for `BLZP` `HAVE` (`.crate`) and `HAVE_SEGZ` (`BZS1` segment) probes, replies
//! unicast `HAS` / `HAS_SEGZ`, and serves verified content at `GET /v1/crate/<sha256>` and
//! `GET /v1/segz/<blake3>` over `bstd::net::Listener`.
//!
//! Holds no state between restarts and exits cleanly after its idle expiry (rule 70).

use core::alloc::Allocator;
use core::fmt;
use core::net::{IpAddr, Ipv4Addr, SocketAddr};
use core::sync::atomic::{AtomicBool, AtomicU8, AtomicU32, AtomicU64, AtomicUsize, Ordering};
use core::time::Duration;

use blaze_cas::plain::{Namespace, check_segment};
use blaze_core::SharedByHash;
use blaze_core::lock::Lock;
use blaze_fetch::local::{CARGO_CACHE, crates_io_folder};
use blaze_fetch::peer::{
    DEFAULT_UDP_PORT, HAS_BYTES, HAVE_HEADER_BYTES, HAVE_MAX_BYTES, HAVE_MAX_HASHES, HasPacket, MAGIC,
    MAX_REQUEST_HEAD, MULTICAST_GROUP, PeerRequest, VERSION, decode_have, encode_has, error_response,
    is_lan_ip, parse_http_request, parse_lower_hex_32, sha256, write_ok_head,
};
use blaze_ids::ContentId;
use blaze_own::{Arc, Share, Vec as OwnVec};
use blaze_remote::wire_segment::{
    MAGIC as BZS1_MAGIC, VERSION as BZS1_VERSION, VerifiedWireSegment, WIRE_HEADER, WIRE_MIN_LEN,
    WireSegmentError, decode_wire_segment_verified, encode_wire_segment,
};
use bstd::Stopped;
use bstd::args::Args;
use bstd::clock::Clock;
use bstd::cx::Cx;
use bstd::entry::Status;
use bstd::env::Env;
use bstd::fs::{Dir, Fs, FsError, HomeError, ReadOnly};
use bstd::mem::{Bytes, Frame, MemError, TASK_FRAME, Tag};
use bstd::net::{
    Addr, Ask, Batch, Conn, Datagrams, DatagramsOrAccept, DgramOptions, Ecn, HostPort, Listener, MulticastV4, Net,
    NetKind, RecvArm, Slots, UdpOptions,
};
use bstd::out::Out;
use bstd::path::{Path, PathError};
use bstd::rng::Rng;
use bstd::sync::CachePadded;

use crate::CliError;
use crate::guarded::Scratch;

/// Maximum `.crate` archive size indexed/served (matches `blaze_fetch::Limits::REAL.crate_most`).
const MAX_CRATE_BYTES: u64 = 256 << 20;
/// Maximum `BZS1` wire segment size indexed/served (matches `store/take.rs::SEGMENT_TAKEN_MOST`).
const MAX_SEGZ_BYTES: u64 = 64 << 20;
/// `BLZP` v1 datagram kind: client -> LAN probe for up to 32 `BZS1` segment BLAKE3 digests.
pub(crate) const KIND_HAVE_SEGZ: u8 = 3;
/// `BLZP` v1 datagram kind: peer -> client unicast reply announcing matching `BZS1` segments.
pub(crate) const KIND_HAS_SEGZ: u8 = 4;
/// HTTP route prefix serving `BZS1` compressed segments by 64-char lowercase hex BLAKE3 digest.
pub(crate) const SEGZ_ROUTE_PREFIX: &str = "/v1/segz/";
/// Maximum directory depth walked by `scan_segz_dir` (covers `<origin>/public/<tc>/<target>`).
const SEGZ_SCAN_DEPTH_MOST: u8 = 3;
/// Maximum HTTP body read iterations when fetching a `BZS1` segment from a LAN peer (rule 18).
const SEGZ_FETCH_READS_MOST: usize = (64 << 20) / (16 << 10) + 64;
/// Default idle expiry before `blaze peer` exits cleanly (rule 70: 30 minutes).
const DEFAULT_IDLE_SECS: u64 = 1800;
/// Watchdog poll interval for production idle-expiry checks.
const WATCHDOG_IDLE_TICK: Duration = Duration::from_secs(1);
/// Watchdog poll interval when an explicit stop flag is attached (tests).
const WATCHDOG_STOP_TICK: Duration = Duration::from_millis(20);
/// Per-connection HTTP request/response deadline (rule 18).
const CONN_WAIT: Duration = Duration::from_secs(5);
/// Shutdown close timeout for sockets.
const CLOSE_WAIT: Duration = Duration::from_secs(2);

/// Why peer.rs drops an error on purpose ([`bstd::error::ignored`]): one variant per reason.
#[derive(Clone, Copy)]
enum Ignore {
    /// A server socket closed as the server ends, whether it served or failed before.
    SocketAtEnd,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::SocketAtEnd => "socket-at-end: the peer server is ending; a failed close of its socket leaves nothing a later run reads",
        }
    }
}

/// The server's sockets closed at its end, each linear socket taken: the one place they end,
/// after a serve or on a failure before one.
fn close_server(cx: &Cx, clock: &Clock, listener: Listener, udp: Option<Datagrams>, first_conn: Option<Conn>) {
    let close_cx = cx.until(clock.after(CLOSE_WAIT));
    if let Some(conn) = first_conn {
        if let Err(why) = conn.finish(&close_cx) {
            bstd::error::ignored(why, Ignore::SocketAtEnd);
        }
    }
    if let Some(udp) = udp {
        if let Err(why) = udp.close(&close_cx) {
            bstd::error::ignored(why, Ignore::SocketAtEnd);
        }
    }
    if let Err(why) = listener.close(&close_cx) {
        bstd::error::ignored(why, Ignore::SocketAtEnd);
    }
}
/// Maximum concurrent HTTP worker tasks serving accepted TCP clients (rule 18: bounded pool).
const PEER_WORKERS_MOST: usize = 16;
/// Maximum queued accepted TCP connections awaiting a peer HTTP worker (rule 18).
const PEER_QUEUE_CAP: usize = 64;
/// Bounded worker poll interval waiting on the accept queue so shutdown never stalls (rule 18).
const WORKER_RECV_WAIT: Duration = Duration::from_millis(100);
/// Maximum sequential HTTP/1.1 keep-alive requests served on one TCP connection (rule 18).
const KEEP_ALIVE_REQUESTS_MOST: usize = 64;
/// Idle deadline waiting for the next HTTP/1.1 keep-alive request on an open TCP connection.
const KEEP_ALIVE_IDLE_WAIT: Duration = Duration::from_secs(5);
/// Bounded in-memory cache of `BZS1`-compressed payloads for `SegzKind::RawBlps` entries (rule 18).
const BZS1_CACHE_ALLOC: blaze_mem::Kept = blaze_mem::Kept(blaze_mem::Tag::Other);
const BZS1_CACHE_MAX_BYTES: usize = 128 << 20;
const BZS1_CACHE_MAX_ENTRIES: usize = 64;
/// Ephemeral port range probed when `--bind <ip>:0` is requested (`HostPort` requires port >= 1).
const EPHEMERAL_START: u16 = 41730;
const EPHEMERAL_SPAN: u16 = 18000;
const PORT_TRIES: u16 = 32;

const CARGO_REGISTRY: &str = "registry";
const CARGO_CACHE_IN_REGISTRY: &str = "cache";

/// Typed error for `blaze peer` (rule 19).
#[derive(Debug)]
pub(crate) enum PeerError {
    Usage(&'static str),
    Address { expected: &'static str, why: core::net::AddrParseError },
    Number { expected: &'static str, why: core::num::ParseIntError },
    Bind { option: &'static str, why: bstd::net::HostPortWhy },
    NoNet,
    NoCargoHome,
    CacheOpen(HomeError),
    Fs(FsError),
    Path(PathError),
    Mem(MemError),
    Listen(NetKind),
    UdpBind(NetKind),
    PortExhausted(IpAddr),
    /// The serve loop's wait for a datagram or a connection failed (not its deadline): what it
    /// had counted up to then.
    Serve { kind: NetKind, served: Served },
}

impl fmt::Display for PeerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PeerError::Usage(msg) => write!(f, "usage: blaze peer [--bind <ip>:0] [--udp-port 41729] [--idle-secs 1800] [--segments <dir>]: {msg}"),
            PeerError::Address { expected, why } => write!(f, "blaze peer: {expected}: {why}"),
            PeerError::Number { expected, why } => write!(f, "blaze peer: {expected}: {why}"),
            PeerError::Bind { option, why } => write!(f, "blaze peer: {option} {}", why.says()),
            PeerError::NoNet => f.write_str("blaze peer: network capability is unavailable"),
            PeerError::NoCargoHome => f.write_str("blaze peer: neither CARGO_HOME nor HOME is set"),
            PeerError::CacheOpen(err) => write!(f, "blaze peer: could not open cargo registry cache: {err}"),
            PeerError::Fs(err) => write!(f, "blaze peer: filesystem error: {err}"),
            PeerError::Path(err) => write!(f, "blaze peer: invalid path: {err}"),
            PeerError::Mem(err) => write!(f, "blaze peer: frame allocation failed: {err}"),
            PeerError::Listen(kind) => write!(f, "blaze peer: TCP listen failed: {kind:?}"),
            PeerError::UdpBind(kind) => write!(f, "blaze peer: UDP bind failed: {kind:?}"),
            PeerError::PortExhausted(ip) => write!(f, "blaze peer: no free ephemeral TCP port found on {ip} after {PORT_TRIES} tries"),
            PeerError::Serve { kind, served } => write!(f, "blaze peer: waiting for a datagram or a connection failed: {kind:?}; until then: {served}"),
        }
    }
}

impl From<FsError> for PeerError {
    fn from(err: FsError) -> PeerError {
        PeerError::Fs(err)
    }
}

impl From<PathError> for PeerError {
    fn from(err: PathError) -> PeerError {
        PeerError::Path(err)
    }
}

impl From<MemError> for PeerError {
    fn from(err: MemError) -> PeerError {
        PeerError::Mem(err)
    }
}

struct PeerConfig {
    bind_ip: IpAddr,
    bind_port: u16,
    udp_ip: IpAddr,
    udp_port: u16,
    idle_expiry: Duration,
    /// Optional index into `args` of the `--segments` directory value (avoids heap copy).
    segments_arg: Option<usize>,
    /// Inline `--segments=<dir>` prefix slice offset if passed with `=`.
    segments_eq: bool,
}

fn parse_args(args: &Args) -> Result<PeerConfig, PeerError> {
    let mut bind_ip = IpAddr::V4(Ipv4Addr::UNSPECIFIED);
    let mut bind_port: u16 = 0;
    let mut udp_ip: Option<IpAddr> = None;
    let mut udp_port: u16 = DEFAULT_UDP_PORT;
    let mut idle_secs: u64 = DEFAULT_IDLE_SECS;
    let mut segments_arg: Option<usize> = None;
    let mut segments_eq = false;

    let mut at = 2;
    while let Some(arg) = args.get(at) {
        let cur = at;
        at += 1;
        let mut next_val = || -> Result<&str, PeerError> {
            let val = args.get(at).ok_or(PeerError::Usage("flag requires a value"))?;
            at += 1;
            Ok(val)
        };
        if arg == "--bind" || arg.starts_with("--bind=") {
            let raw = match arg.strip_prefix("--bind=") {
                Some(v) => v,
                None => next_val()?,
            };
            let parsed: SocketAddr = raw.parse().map_err(|why| PeerError::Address {
                expected: "--bind expects <ip>:<port> (e.g. 0.0.0.0:0 or 127.0.0.1:0)", why,
            })?;
            bind_ip = parsed.ip();
            bind_port = parsed.port();
        } else if arg == "--udp-port" || arg.starts_with("--udp-port=") {
            let raw = match arg.strip_prefix("--udp-port=") {
                Some(v) => v,
                None => next_val()?,
            };
            let port = raw.parse::<u16>().map_err(|why| PeerError::Number {
                expected: "--udp-port expects a port 1..=65535", why,
            })?;
            if port == 0 {
                return Err(PeerError::Usage("--udp-port must be 1..=65535"));
            }
            udp_port = port;
        } else if arg == "--udp-bind" || arg.starts_with("--udp-bind=") {
            let raw = match arg.strip_prefix("--udp-bind=") {
                Some(v) => v,
                None => next_val()?,
            };
            let ip: IpAddr = raw.parse().map_err(|why| PeerError::Address {
                expected: "--udp-bind expects an IP address", why,
            })?;
            udp_ip = Some(ip);
        } else if arg == "--idle-secs" || arg.starts_with("--idle-secs=") {
            let raw = match arg.strip_prefix("--idle-secs=") {
                Some(v) => v,
                None => next_val()?,
            };
            let secs = raw.parse::<u64>().map_err(|why| PeerError::Number {
                expected: "--idle-secs expects a positive integer", why,
            })?;
            if secs == 0 {
                return Err(PeerError::Usage("--idle-secs must be at least 1"));
            }
            idle_secs = secs;
        } else if arg == "--segments" {
            let val = next_val()?;
            if val.is_empty() {
                return Err(PeerError::Usage("--segments expects a non-empty directory path"));
            }
            segments_arg = Some(cur + 1);
            segments_eq = false;
        } else if let Some(val) = arg.strip_prefix("--segments=") {
            if val.is_empty() {
                return Err(PeerError::Usage("--segments expects a non-empty directory path"));
            }
            segments_arg = Some(cur);
            segments_eq = true;
        } else {
            return Err(PeerError::Usage("unknown argument"));
        }
    }

    let udp_ip = udp_ip.unwrap_or(bind_ip);
    Ok(PeerConfig {
        bind_ip,
        bind_port,
        udp_ip,
        udp_port,
        idle_expiry: Duration::from_secs(idle_secs),
        segments_arg,
        segments_eq,
    })
}

fn segments_dir_arg<'a>(args: &'a Args, cfg: &PeerConfig) -> Option<&'a str> {
    let idx = cfg.segments_arg?;
    let raw = args.get(idx)?;
    if cfg.segments_eq { raw.strip_prefix("--segments=") } else { Some(raw) }
}

struct CrateEntry {
    path: Path,
    len: u64,
}

type CrateIndex<'a> = Scratch<'a, ([u8; 32], CrateEntry)>;
type CrateTable<'a> = &'a [([u8; 32], CrateEntry)];

fn lookup_crate<'a>(table: CrateTable<'a>, digest: &[u8; 32]) -> Option<&'a CrateEntry> {
    let pos = table.binary_search_by_key(digest, |(k, _)| *k).ok()?;
    table.get(pos).map(|(_, entry)| entry)
}

/// How a LAN-advertised public segment is stored on disk.
#[derive(Clone, Copy, PartialEq, Eq)]
enum SegzKind {
    /// Already `BZS1`-encoded (`segz-<64-lower-hex>`): served directly off disk.
    PreEncoded,
    /// Canonical `BLPS` (`seg-<64-lower-hex>`): encoded to `BZS1` before sending on the wire so
    /// uncompressed segment bloat never traverses the LAN.
    RawBlps,
}

struct SegzEntry {
    path: Path,
    len: u64,
    kind: SegzKind,
}

type SegzIndex<'a> = Scratch<'a, (ContentId, SegzEntry)>;
type SegzTable<'a> = &'a [(ContentId, SegzEntry)];

fn lookup_segz<'a>(table: SegzTable<'a>, digest: &ContentId) -> Option<&'a SegzEntry> {
    let pos = table.binary_search_by_key(digest, |(k, _)| *k).ok()?;
    table.get(pos).map(|(_, entry)| entry)
}

/// Zero-copy view of a `BLZP` v1 `HAVE_SEGZ` probe carrying up to 32 segment BLAKE3 digests.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct HaveSegzRef<'a> {
    pub nonce: u64,
    count: usize,
    payload: &'a [u8],
}

impl<'a> HaveSegzRef<'a> {
    pub fn len(&self) -> usize {
        self.count
    }

    pub fn is_empty(&self) -> bool {
        self.count == 0
    }

    pub fn hash(&self, index: usize) -> Option<ContentId> {
        if index >= self.count {
            return None;
        }
        let start = index.checked_mul(32)?;
        let end = start.checked_add(32)?;
        let slice = self.payload.get(start..end)?;
        let mut out = [0u8; 32];
        out.copy_from_slice(slice);
        Some(ContentId(out))
    }

    pub fn iter(&self) -> impl Iterator<Item = (usize, ContentId)> + '_ {
        (0..self.count).filter_map(|i| self.hash(i).map(|h| (i, h)))
    }
}

/// Encodes a `BLZP` v1 `HAVE_SEGZ` datagram for `digests` (`1..=HAVE_MAX_HASHES`).
pub(crate) fn encode_have_segz(nonce: u64, digests: &[ContentId], out: &mut [u8; HAVE_MAX_BYTES]) -> Option<usize> {
    if digests.is_empty() || digests.len() > HAVE_MAX_HASHES {
        return None;
    }
    let [c0, c1] = u16::try_from(digests.len()).ok()?.to_le_bytes();
    let [n0, n1, n2, n3, n4, n5, n6, n7] = nonce.to_le_bytes();
    let [m0, m1, m2, m3] = MAGIC;
    let header = [m0, m1, m2, m3, VERSION, KIND_HAVE_SEGZ, c0, c1, n0, n1, n2, n3, n4, n5, n6, n7];
    out.get_mut(..HAVE_HEADER_BYTES)?.copy_from_slice(&header);
    let mut at = HAVE_HEADER_BYTES;
    for id in digests {
        let next = at.checked_add(32)?;
        out.get_mut(at..next)?.copy_from_slice(&id.0);
        at = next;
    }
    Some(at)
}

/// Decodes a `BLZP` v1 `HAVE_SEGZ` datagram, validating magic, version, kind, and exact length.
pub(crate) fn decode_have_segz(bytes: &[u8]) -> Option<HaveSegzRef<'_>> {
    let &[m0, m1, m2, m3, ver, kind, c0, c1, n0, n1, n2, n3, n4, n5, n6, n7, ref payload @ ..] = bytes else {
        return None;
    };
    if [m0, m1, m2, m3] != MAGIC || ver != VERSION || kind != KIND_HAVE_SEGZ {
        return None;
    }
    let count = usize::from(u16::from_le_bytes([c0, c1]));
    if count == 0 || count > HAVE_MAX_HASHES {
        return None;
    }
    let expected = count.checked_mul(32)?;
    if payload.len() != expected {
        return None;
    }
    let nonce = u64::from_le_bytes([n0, n1, n2, n3, n4, n5, n6, n7]);
    Some(HaveSegzRef { nonce, count, payload })
}

/// Encodes a 24-byte `BLZP` v1 `HAS_SEGZ` reply announcing matching `BZS1` segments.
pub(crate) fn encode_has_segz(has: HasPacket) -> [u8; HAS_BYTES] {
    let [m0, m1, m2, m3] = MAGIC;
    let [p0, p1] = has.tcp_port.to_le_bytes();
    let [n0, n1, n2, n3, n4, n5, n6, n7] = has.nonce.to_le_bytes();
    let [k0, k1, k2, k3] = has.mask.to_le_bytes();
    let [a0, a1, a2, a3] = has.active_transfers.to_le_bytes();
    [m0, m1, m2, m3, VERSION, KIND_HAS_SEGZ, p0, p1, n0, n1, n2, n3, n4, n5, n6, n7, k0, k1, k2, k3, a0, a1, a2, a3]
}

/// Decodes a 24-byte `BLZP` v1 `HAS_SEGZ` reply, rejecting port 0 and empty masks.
pub(crate) fn decode_has_segz(bytes: &[u8]) -> Option<HasPacket> {
    let arr: &[u8; HAS_BYTES] = bytes.try_into().ok()?;
    let [m0, m1, m2, m3, ver, kind, p0, p1, n0, n1, n2, n3, n4, n5, n6, n7, k0, k1, k2, k3, a0, a1, a2, a3] = *arr;
    if [m0, m1, m2, m3] != MAGIC || ver != VERSION || kind != KIND_HAS_SEGZ {
        return None;
    }
    let tcp_port = u16::from_le_bytes([p0, p1]);
    let mask = u32::from_le_bytes([k0, k1, k2, k3]);
    if tcp_port == 0 || mask == 0 {
        return None;
    }
    let nonce = u64::from_le_bytes([n0, n1, n2, n3, n4, n5, n6, n7]);
    let active_transfers = u32::from_le_bytes([a0, a1, a2, a3]);
    Some(HasPacket { tcp_port, nonce, mask, active_transfers })
}

/// Parsed HTTP/1.x request accepted by `blaze peer` (either `.crate` or `BZS1` `segz-` segment).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum PeerHttpRequest {
    GetCrate([u8; 32]),
    GetSegz(ContentId),
    NotFound,
    MethodNotAllowed,
    BadRequest,
    NeedMore,
}

/// Parses an HTTP/1.x request head for `GET /v1/crate/<sha256>` or `GET /v1/segz/<blake3>`.
pub(crate) fn parse_peer_http_request(buf: &[u8]) -> PeerHttpRequest {
    match parse_http_request(buf) {
        PeerRequest::GetCrate(digest) => return PeerHttpRequest::GetCrate(digest),
        PeerRequest::MethodNotAllowed => return PeerHttpRequest::MethodNotAllowed,
        PeerRequest::BadRequest => return PeerHttpRequest::BadRequest,
        PeerRequest::NeedMore => return PeerHttpRequest::NeedMore,
        PeerRequest::NotFound => {}
    }
    // `parse_http_request` already validated framing, `MAX_REQUEST_HEAD`, `HTTP/1.x`, and `GET`.
    let Some(end) = buf.windows(4).position(|w| w == b"\r\n\r\n") else {
        return PeerHttpRequest::BadRequest;
    };
    let Some(head) = buf.get(..end) else {
        return PeerHttpRequest::BadRequest;
    };
    let line_end = head.windows(2).position(|w| w == b"\r\n").unwrap_or(head.len());
    let Some(line) = head.get(..line_end) else {
        return PeerHttpRequest::BadRequest;
    };
    let Some(rest) = line.strip_prefix(b"GET ") else {
        return PeerHttpRequest::NotFound;
    };
    let Some(sp) = rest.iter().position(|&b| b == b' ') else {
        return PeerHttpRequest::NotFound;
    };
    let Some(target) = rest.get(..sp) else {
        return PeerHttpRequest::NotFound;
    };
    let Some(hex) = target.strip_prefix(SEGZ_ROUTE_PREFIX.as_bytes()) else {
        return PeerHttpRequest::NotFound;
    };
    match parse_lower_hex_32(hex) {
        Some(bytes) => PeerHttpRequest::GetSegz(ContentId(bytes)),
        None => PeerHttpRequest::NotFound,
    }
}

/// Validates a `segz-<64-lower-hex>` file's 64-byte `BZS1` header: must have magic `BZS1`,
/// version 1, `Namespace::PUBLIC` (private/LOCAL segments NEVER leave the machine), and header
/// digest matching `expected`.
fn check_bzs1_public_header(hdr: &[u8; WIRE_HEADER], expected: ContentId) -> bool {
    let Some(magic) = hdr.get(0..4) else { return false };
    if magic != BZS1_MAGIC {
        return false;
    }
    let Some(ver_bytes) = hdr.get(4..8).and_then(|s| <[u8; 4]>::try_from(s).ok()) else { return false };
    if u32::from_le_bytes(ver_bytes) != BZS1_VERSION {
        return false;
    }
    let Some(ns_bytes) = hdr.get(8..16).and_then(|s| <[u8; 8]>::try_from(s).ok()) else { return false };
    if Namespace(u64::from_le_bytes(ns_bytes)) != Namespace::PUBLIC {
        return false;
    }
    let Some(dig_bytes) = hdr.get(32..64) else { return false };
    dig_bytes == expected.0.as_slice()
}

/// Walks `dir` (up to [`SEGZ_SCAN_DEPTH_MOST`] levels) indexing `Namespace::PUBLIC` `segz-<hex>`
/// (and canonical `seg-<hex>` fallback compressed to `BZS1` on serve) files into a sorted table.
/// Private (`Namespace::LOCAL` or non-PUBLIC) segments are strictly skipped.
fn scan_segz_dir<'a>(
    cx: &Cx,
    dir: &Dir<ReadOnly>,
    frame: &'a Frame,
) -> Result<SegzIndex<'a>, PeerError> {
    let mut index = with alloc = frame.arena().alloc() { SegzIndex::new() };
    let mut worklist: Scratch<'a, (Option<Path>, u8)> = with alloc = frame.arena().alloc() {
        let mut worklist = Scratch::new();
        worklist.push((None, 0));
        worklist
    };
    while let Some((prefix, depth)) = worklist.pop() {
        let entries = match prefix.as_ref() {
            None => match dir.own_entries(cx) {
                Ok(e) => e,
                Err(_) => continue,
            },
            Some(path) => match dir.entries(cx, path) {
                Ok(Some(e)) => e,
                Ok(None) | Err(_) => continue,
            },
        };
        for (name, _) in entries.iter() {
            let Ok(part) = Path::new(name) else { continue };
            let rel = match prefix.as_ref() {
                None => part,
                Some(base) => base.join(&part),
            };
            let Ok(Some(meta)) = dir.stat(cx, &rel) else { continue };
            if meta.dir {
                if depth < SEGZ_SCAN_DEPTH_MOST {
                    with alloc = frame.arena().alloc() { worklist.push((Some(rel), depth + 1)); }
                }
                continue;
            }
            if let Some(bytes) = name.strip_prefix("segz-").and_then(|hex| parse_lower_hex_32(hex.as_bytes())) {
                if meta.len < WIRE_MIN_LEN || meta.len > MAX_SEGZ_BYTES {
                    continue;
                }
                let Ok(file) = dir.open_read(cx, &rel) else { continue };
                let mut hdr = [0u8; WIRE_HEADER];
                let Ok(got) = file.read_into(&mut hdr, 0).wait(cx) else { continue };
                let digest = ContentId(bytes);
                if got == WIRE_HEADER && check_bzs1_public_header(&hdr, digest) {
                    with alloc = frame.arena().alloc() {
                        index.push((digest, SegzEntry { path: rel, len: meta.len, kind: SegzKind::PreEncoded }));
                    }
                }
                continue;
            }
            if let Some(bytes) = name.strip_prefix("seg-").and_then(|hex| parse_lower_hex_32(hex.as_bytes())) {
                if meta.len == 0 || meta.len > MAX_SEGZ_BYTES {
                    continue;
                }
                let Ok(reserve) = usize::try_from(meta.len) else { continue };
                let Ok(scratch) = Frame::with_reserve(reserve.max(1 << 16).saturating_add(1 << 16), Tag::Other) else {
                    continue;
                };
                let mut buf = Bytes::new_in(&scratch, "blaze peer: verify raw BLPS segment");
                if dir.read_all(cx, &rel, &mut buf).is_err() {
                    continue;
                }
                let digest = ContentId(bytes);
                if let Ok(desc) = check_segment(buf.as_slice()) {
                    if desc.namespace == Namespace::PUBLIC && desc.digest == digest {
                        with alloc = frame.arena().alloc() {
                            index.push((digest, SegzEntry { path: rel, len: meta.len, kind: SegzKind::RawBlps }));
                        }
                    }
                }
            }
        }
    }
    // Deterministic sort; prefer `PreEncoded` (`segz-`) over `RawBlps` (`seg-`) for the same digest.
    index.as_mut_slice().sort_by(|(ka, ea), (kb, eb)| {
        ka.cmp(kb).then_with(|| match (ea.kind, eb.kind) {
            (SegzKind::PreEncoded, SegzKind::RawBlps) => core::cmp::Ordering::Less,
            (SegzKind::RawBlps, SegzKind::PreEncoded) => core::cmp::Ordering::Greater,
            (SegzKind::PreEncoded, SegzKind::PreEncoded) | (SegzKind::RawBlps, SegzKind::RawBlps) => core::cmp::Ordering::Equal,
        })
    });
    let mut previous = None;
    index.retain_mut(|(digest, _)| previous.replace(*digest) != Some(*digest));
    Ok(index)
}

/// Scans `<cargo_home>/registry/cache/<crates.io-folder>/*.crate` once on startup and hashes
/// every archive by SHA-256 into a sorted in-memory table (Send + Sync as a slice).
fn scan_cargo_cache<'a>(
    cx: &Cx,
    fs: &Fs,
    cargo_home: &str,
    frame: &'a Frame,
) -> Result<(Dir<ReadOnly>, CrateIndex<'a>), PeerError> {
    let registry = fs
        .home(cx, cargo_home, &Path::new(CARGO_REGISTRY)?)
        .map_err(PeerError::CacheOpen)?
        .read_only();
    let cache_path = Path::new(CARGO_CACHE_IN_REGISTRY)?;
    let mut index = with alloc = frame.arena().alloc() { CrateIndex::new() };
    let Some(folders) = registry.entries(cx, &cache_path)? else {
        return Ok((registry, index));
    };
    for (folder_name, _) in folders.iter() {
        if !crates_io_folder(folder_name) {
            continue;
        }
        let Ok(folder_rel) = Path::new(folder_name) else { continue };
        let folder_path = cache_path.join(&folder_rel);
        let Ok(Some(files)) = registry.entries(cx, &folder_path) else { continue };
        for (file_name, _) in files.iter() {
            if !file_name.ends_with(".crate") {
                continue;
            }
            let Ok(file_rel) = Path::new(file_name) else { continue };
            let rel_path = folder_path.join(&file_rel);
            let Ok(Some(meta)) = registry.stat(cx, &rel_path) else { continue };
            if meta.dir || meta.len == 0 || meta.len > MAX_CRATE_BYTES {
                continue;
            }
            let Ok(reserve) = usize::try_from(meta.len) else { continue };
            let Ok(scratch) = Frame::with_reserve(reserve.max(1 << 16).saturating_add(1 << 16), Tag::Other) else {
                continue;
            };
            let mut buf = Bytes::new_in(&scratch, "blaze peer: hash cached .crate");
            if registry.read_all(cx, &rel_path, &mut buf).is_err() {
                continue;
            }
            let digest = sha256(buf.as_slice());
            let len = u64::try_from(buf.as_slice().len()).unwrap_or(meta.len);
            with alloc = frame.arena().alloc() { index.push((digest, CrateEntry { path: rel_path, len })); }
        }
    }
    index.as_mut_slice().sort_by_key(|(k, _)| *k);
    let mut previous = None;
    index.retain_mut(|(digest, _)| previous.replace(*digest) != Some(*digest));
    Ok((registry, index))
}

fn ip_to_host_str(ip: IpAddr, frame: &Frame) -> bstd::mem::String<&Frame> {
    blaze_own::text::format(frame, core::format_args!("{ip}"))
}

/// Opens a `bstd::net::Listener` on `(ip, port)`. When `port == 0`, probes candidate ports in
/// `EPHEMERAL_START..EPHEMERAL_START + EPHEMERAL_SPAN` seeded by `rng` (verifying bind via a
/// 1 ms non-blocking accept probe).
fn open_listener(
    cx: &Cx,
    net: &Net,
    clock: &Clock,
    rng: &mut Rng,
    ip: IpAddr,
    port: u16,
    frame: &Frame,
) -> Result<(Listener, u16, Option<Conn>), PeerError> {
    let host = ip_to_host_str(ip, frame);
    if port != 0 {
        let hp = HostPort::new(host.as_str(), port).map_err(|error| PeerError::Bind { option: "--bind", why: error.why })?;
        let mut listener = net.listen(cx, &Addr::Tcp(hp)).map_err(|e| PeerError::Listen(e.kind))?;
        let probe_cx = cx.until(clock.after(Duration::from_millis(1)));
        match listener.accept(&probe_cx) {
            Ok(conn) => return Ok((listener, port, Some(conn))),
            Err(err) if matches!(err.kind, NetKind::Stopped(Stopped::Deadline { .. })) => {
                return Ok((listener, port, None));
            }
            Err(err) => {
                close_server(cx, clock, listener, None, None);
                return Err(PeerError::Listen(err.kind));
            }
        }
    }
    let start_offset = u16::try_from(rng.next_u64() % u64::from(EPHEMERAL_SPAN)).unwrap_or(0);
    for attempt in 0..PORT_TRIES {
        let candidate = EPHEMERAL_START.wrapping_add((start_offset.wrapping_add(attempt)) % EPHEMERAL_SPAN);
        let Ok(hp) = HostPort::new(host.as_str(), candidate) else { continue };
        let Ok(mut listener) = net.listen(cx, &Addr::Tcp(hp)) else { continue };
        let probe_cx = cx.until(clock.after(Duration::from_millis(1)));
        match listener.accept(&probe_cx) {
            Ok(conn) => return Ok((listener, candidate, Some(conn))),
            Err(err) if matches!(err.kind, NetKind::Stopped(Stopped::Deadline { .. })) => {
                return Ok((listener, candidate, None));
            }
            Err(_) => {
                close_server(cx, clock, listener, None, None);
            }
        }
    }
    Err(PeerError::PortExhausted(ip))
}

fn open_udp(
    cx: &Cx,
    net: &Net,
    ip: IpAddr,
    port: u16,
    frame: &Frame,
) -> Result<(Datagrams, bool), PeerError> {
    let host = ip_to_host_str(ip, frame);
    let hp = HostPort::new(host.as_str(), port).map_err(|error| PeerError::Bind { option: "--udp-bind / --udp-port", why: error.why })?;
    let join_mcast = matches!(ip, IpAddr::V4(v4) if !v4.is_loopback());
    if join_mcast {
        let opts = DgramOptions {
            tuning: UdpOptions {
                reuse_address: Ask::WhereAvailable(true),
                reuse_port: Ask::WhereAvailable(true),
                multicast_join: Ask::Must(MulticastV4 { group: MULTICAST_GROUP, interface: Ipv4Addr::UNSPECIFIED }),
                ..UdpOptions::DEFAULT
            },
            ..DgramOptions::default()
        };
        if let Ok(sock) = net.bind_datagrams(cx, &hp, &opts) {
            return Ok((sock, true));
        }
    }
    let opts = DgramOptions {
        tuning: UdpOptions {
            reuse_address: Ask::WhereAvailable(true),
            reuse_port: Ask::WhereAvailable(true),
            ..UdpOptions::DEFAULT
        },
        ..DgramOptions::default()
    };
    let sock = net.bind_datagrams(cx, &hp, &opts).map_err(|e| PeerError::UdpBind(e.kind))?;
    Ok((sock, false))
}

/// Sharded S3-FIFO (SOSP '23) cache parameters for `Bzs1Cache`:
/// 4 cache-line-padded shards × 16 entries/shard = 64 total entries (`BZS1_CACHE_MAX_ENTRIES`),
/// with a ~12.5% small FIFO (2 slots) filtering one-hit wonders into a 16-entry ghost ring while
/// promoting re-accessed segments into the 14-slot main FIFO. Lookups are 100% lock-free via
/// [`SharedByHash`] + 2-bit saturating [`AtomicU8`] frequency counters (0 locks, 0 RMWs once hot).
const BZS1_CACHE_SHARDS: usize = 4;
const BZS1_SHARD_RING_CAP: usize = 16;
const BZS1_SHARD_MAX_ENTRIES: usize = BZS1_CACHE_MAX_ENTRIES / BZS1_CACHE_SHARDS;
const BZS1_SHARD_SMALL_TARGET: usize = 2;
const BZS1_SHARD_MAIN_TARGET: usize = BZS1_SHARD_MAX_ENTRIES - BZS1_SHARD_SMALL_TARGET;

/// Fixed-capacity O(1) circular ring buffer (zero heap allocations, zero O(N) `remove_shift(0)`).
struct FixedRing<T: Copy, const N: usize> {
    buf: [Option<T>; N],
    head: usize,
    len: usize,
}

impl<T: Copy, const N: usize> FixedRing<T, N> {
    const fn new() -> Self {
        Self { buf: [None; N], head: 0, len: 0 }
    }

    #[inline]
    fn len(&self) -> usize {
        self.len
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    fn push_back(&mut self, item: T) -> Option<T> {
        if self.len == N {
            let evicted = self.buf[self.head].replace(item);
            self.head = (self.head + 1) & (N - 1);
            evicted
        } else {
            let tail = (self.head + self.len) & (N - 1);
            self.buf[tail] = Some(item);
            self.len += 1;
            None
        }
    }

    #[inline]
    fn pop_front(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        let item = self.buf[self.head].take();
        self.head = (self.head + 1) & (N - 1);
        self.len -= 1;
        item
    }
}

/// Fixed-capacity O(1) S3-FIFO ghost ring holding recently evicted `small`-queue digests.
struct GhostRing<const N: usize> {
    buf: [Option<ContentId>; N],
    cursor: usize,
}

impl<const N: usize> GhostRing<N> {
    const fn new() -> Self {
        Self { buf: [None; N], cursor: 0 }
    }

    #[inline]
    fn push(&mut self, id: ContentId) {
        self.buf[self.cursor] = Some(id);
        self.cursor = (self.cursor + 1) & (N - 1);
    }

    #[inline]
    fn take(&mut self, id: &ContentId) -> bool {
        for slot in &mut self.buf {
            if slot.as_ref() == Some(id) {
                *slot = None;
                return true;
            }
        }
        false
    }
}

struct Bzs1Entry {
    payload: Arc<OwnVec<u8, blaze_mem::Kept>, blaze_mem::Kept>,
    /// 2-bit saturating S3-FIFO access frequency (`0..=3`), updated lock-free on cache hit.
    freq: AtomicU8,
}

struct S3FifoShard {
    small: FixedRing<(ContentId, usize), BZS1_SHARD_RING_CAP>,
    main: FixedRing<(ContentId, usize), BZS1_SHARD_RING_CAP>,
    ghost: GhostRing<BZS1_SHARD_RING_CAP>,
}

impl S3FifoShard {
    const fn new() -> Self {
        Self {
            small: FixedRing::new(),
            main: FixedRing::new(),
            ghost: GhostRing::new(),
        }
    }

    #[inline]
    fn live_count(&self) -> usize {
        self.small.len() + self.main.len()
    }
}

/// Bounded in-memory cache of `BZS1`-encoded payloads for `SegzKind::RawBlps` segments backed by
/// lock-free [`SharedByHash`] reads and sharded O(1) S3-FIFO ring eviction (zero locks and zero
/// RMWs on hot cache hits, zero O(N) shifts; rule 18, rule 70).
struct Bzs1Cache {
    entries: SharedByHash<ContentId, Bzs1Entry, blaze_mem::Kept>,
    shards: [CachePadded<Lock<S3FifoShard>>; BZS1_CACHE_SHARDS],
    total_bytes: CachePadded<AtomicUsize>,
    max_bytes: usize,
    shard_max_entries: usize,
    shard_small_target: usize,
    shard_main_target: usize,
    #[cfg(test)]
    encodes: AtomicU32,
}

impl Bzs1Cache {
    fn new() -> Bzs1Cache {
        Self::with_limits(
            BZS1_CACHE_MAX_BYTES,
            BZS1_SHARD_MAX_ENTRIES,
            BZS1_SHARD_SMALL_TARGET,
            BZS1_SHARD_MAIN_TARGET,
        )
    }

    fn with_limits(
        max_bytes: usize,
        shard_max_entries: usize,
        shard_small_target: usize,
        shard_main_target: usize,
    ) -> Bzs1Cache {
        Bzs1Cache {
            entries: SharedByHash::new_in("peer.bzs1_cache.entries", BZS1_CACHE_ALLOC),
            shards: core::array::from_fn(|_| {
                CachePadded::new(Lock::new("peer.bzs1_cache.shard", S3FifoShard::new()))
            }),
            total_bytes: CachePadded::new(AtomicUsize::new(0)),
            max_bytes,
            shard_max_entries: shard_max_entries.min(BZS1_SHARD_RING_CAP),
            shard_small_target,
            shard_main_target,
            #[cfg(test)]
            encodes: AtomicU32::new(0),
        }
    }

    #[inline]
    fn shard_of(digest: &ContentId) -> usize {
        usize::from(digest.0[0]) & (BZS1_CACHE_SHARDS - 1)
    }

    /// Lock-free lookup updating the 2-bit saturating S3-FIFO frequency counter (0 locks; 0 RMWs
    /// once `freq == 3`).
    fn get(&self, digest: &ContentId) -> Option<Arc<OwnVec<u8, blaze_mem::Kept>, blaze_mem::Kept>> {
        let pinned = self.entries.pin();
        let entry = pinned.get(digest)?;
        let freq = entry.freq.load(Ordering::Relaxed);
        if freq < 3 {
            let _ = entry.freq.compare_exchange(freq, freq + 1, Ordering::Relaxed, Ordering::Relaxed);
        }
        Some(Share::share(&entry.payload))
    }

    fn evict_main_in_shard(
        &self,
        shard: &mut S3FifoShard,
        pinned: &blaze_hash::shared::Pinned<'_, ContentId, Bzs1Entry, blaze_hash::BuildKeyHasher, blaze_mem::Kept, blaze_core::lock::MapLock>,
    ) -> bool {
        let max_steps = shard.main.len().saturating_mul(4).saturating_add(4);
        for _ in 0..max_steps {
            let Some((cand_id, cand_len)) = shard.main.pop_front() else {
                return false;
            };
            let Some(entry) = pinned.get(&cand_id) else {
                continue;
            };
            let freq = entry.freq.load(Ordering::Relaxed);
            if freq > 0 {
                entry.freq.store(freq.saturating_sub(1), Ordering::Relaxed);
                let _ = shard.main.push_back((cand_id, cand_len));
            } else {
                if pinned.remove(&cand_id).is_some() {
                    self.total_bytes.fetch_sub(cand_len, Ordering::AcqRel);
                }
                return true;
            }
        }
        false
    }

    fn evict_one_in_shard(
        &self,
        shard: &mut S3FifoShard,
        pinned: &blaze_hash::shared::Pinned<'_, ContentId, Bzs1Entry, blaze_hash::BuildKeyHasher, blaze_mem::Kept, blaze_core::lock::MapLock>,
    ) -> bool {
        let max_steps = shard.live_count().saturating_mul(4).saturating_add(8);
        for _ in 0..max_steps {
            if shard.live_count() == 0 {
                return false;
            }
            if shard.small.len() >= self.shard_small_target || shard.main.is_empty() {
                let Some((cand_id, cand_len)) = shard.small.pop_front() else {
                    continue;
                };
                let Some(entry) = pinned.get(&cand_id) else {
                    continue;
                };
                if entry.freq.load(Ordering::Relaxed) > 0 {
                    // Accessed while in `small`: promote to `main` (S3-FIFO SOSP '23).
                    entry.freq.store(0, Ordering::Relaxed);
                    let evicted = if shard.main.len() >= self.shard_main_target {
                        self.evict_main_in_shard(shard, pinned)
                    } else {
                        false
                    };
                    let _ = shard.main.push_back((cand_id, cand_len));
                    if evicted {
                        return true;
                    }
                } else {
                    // One-hit wonder: evict from `entries` and remember digest in `ghost`.
                    if pinned.remove(&cand_id).is_some() {
                        self.total_bytes.fetch_sub(cand_len, Ordering::AcqRel);
                    }
                    shard.ghost.push(cand_id);
                    return true;
                }
            } else if self.evict_main_in_shard(shard, pinned) {
                return true;
            }
        }
        false
    }

    fn insert(&self, digest: ContentId, payload: Arc<OwnVec<u8, blaze_mem::Kept>, blaze_mem::Kept>) {
        let len = payload.len();
        #[cfg(test)]
        {
            self.encodes.fetch_add(1, Ordering::Relaxed);
        }
        if len > self.max_bytes {
            return;
        }
        let pinned = self.entries.pin();
        if pinned.contains_key(&digest) {
            return;
        }
        let shard_idx = Self::shard_of(&digest);

        // First evict locally in our own shard; only touch sibling shards (one lock at a time,
        // never nested -> deadlock-free) if global bytes still exceed `max_bytes`.
        let mut need_cross_shard = false;
        {
            let mut shard = self.shards[shard_idx].lock();
            if pinned.contains_key(&digest) {
                return;
            }
            while shard.live_count() >= self.shard_max_entries
                || (shard.live_count() > 0
                    && self.total_bytes.load(Ordering::Relaxed).saturating_add(len) > self.max_bytes)
            {
                if !self.evict_one_in_shard(&mut shard, &pinned) {
                    break;
                }
            }
            if self.total_bytes.load(Ordering::Relaxed).saturating_add(len) > self.max_bytes {
                need_cross_shard = true;
            } else {
                self.finish_insert_locked(&mut shard, &pinned, digest, payload, len);
                return;
            }
        }

        if need_cross_shard {
            for step in 1..BZS1_CACHE_SHARDS {
                let other = (shard_idx + step) & (BZS1_CACHE_SHARDS - 1);
                let mut other_shard = self.shards[other].lock();
                while other_shard.live_count() > 0
                    && self.total_bytes.load(Ordering::Relaxed).saturating_add(len) > self.max_bytes
                {
                    if !self.evict_one_in_shard(&mut other_shard, &pinned) {
                        break;
                    }
                }
                if self.total_bytes.load(Ordering::Relaxed).saturating_add(len) <= self.max_bytes {
                    break;
                }
            }
        }

        let mut shard = self.shards[shard_idx].lock();
        if pinned.contains_key(&digest) {
            return;
        }
        while shard.live_count() >= self.shard_max_entries {
            if !self.evict_one_in_shard(&mut shard, &pinned) {
                break;
            }
        }
        if self.total_bytes.load(Ordering::Relaxed).saturating_add(len) > self.max_bytes {
            return;
        }
        self.finish_insert_locked(&mut shard, &pinned, digest, payload, len);
    }

    fn finish_insert_locked(
        &self,
        shard: &mut S3FifoShard,
        pinned: &blaze_hash::shared::Pinned<'_, ContentId, Bzs1Entry, blaze_hash::BuildKeyHasher, blaze_mem::Kept, blaze_core::lock::MapLock>,
        digest: ContentId,
        payload: Arc<OwnVec<u8, blaze_mem::Kept>, blaze_mem::Kept>,
        len: usize,
    ) {
        let in_ghost = shard.ghost.take(&digest);
        if in_ghost && shard.main.len() >= self.shard_main_target {
            let _ = self.evict_main_in_shard(shard, pinned);
        }
        let entry = Bzs1Entry { payload, freq: AtomicU8::new(0) };
        if pinned.try_insert(digest, entry).is_ok() {
            self.total_bytes.fetch_add(len, Ordering::AcqRel);
            if in_ghost {
                let _ = shard.main.push_back((digest, len));
            } else {
                let _ = shard.small.push_back((digest, len));
            }
        }
    }

    #[cfg(test)]
    fn encodes(&self) -> u32 {
        self.encodes.load(Ordering::Acquire)
    }
}

/// Writes an HTTP/1.1 `200 OK` response head with exact `Content-Length` and explicit
/// `Connection: keep-alive` or `Connection: close`.
fn write_ok_head_conn(content_len: u64, keep_alive: bool, out: &mut [u8; 160]) -> usize {
    if !keep_alive {
        return write_ok_head(content_len, out);
    }
    const PREFIX: &[u8] = b"HTTP/1.1 200 OK\r\nContent-Type: application/octet-stream\r\nContent-Length: ";
    const SUFFIX: &[u8] = b"\r\nConnection: keep-alive\r\n\r\n";

    let mut at = 0usize;
    if let Some(dst) = out.get_mut(at..at + PREFIX.len()) {
        dst.copy_from_slice(PREFIX);
        at += PREFIX.len();
    }
    let mut digits = [0u8; 20];
    let mut n = content_len;
    let mut dlen = 0usize;
    if n == 0 {
        if let Some(slot) = digits.first_mut() {
            *slot = b'0';
            dlen = 1;
        }
    } else {
        while n > 0 {
            let rem = u8::try_from(n % 10).unwrap_or(0);
            if let Some(slot) = digits.get_mut(dlen) {
                *slot = b'0' + rem;
                dlen += 1;
            }
            n /= 10;
        }
        if let Some(slice) = digits.get_mut(..dlen) {
            slice.reverse();
        }
    }
    if let (Some(src), Some(dst)) = (digits.get(..dlen), out.get_mut(at..at + dlen)) {
        dst.copy_from_slice(src);
        at += dlen;
    }
    if let Some(dst) = out.get_mut(at..at + SUFFIX.len()) {
        dst.copy_from_slice(SUFFIX);
        at += SUFFIX.len();
    }
    at
}

/// Static HTTP/1.1 404 response keeping a persistent connection alive.
const NOT_FOUND_KEEP_ALIVE: &[u8] = b"HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\nConnection: keep-alive\r\n\r\n";

/// Determines whether an HTTP/1.x request head (`head_bytes` up to `\r\n\r\n`) requests a
/// persistent connection (HTTP/1.1 defaults to keep-alive unless `Connection: close`; HTTP/1.0
/// defaults to close unless `Connection: keep-alive`).
fn request_wants_keep_alive(head_bytes: &[u8]) -> bool {
    let Ok(head) = core::str::from_utf8(head_bytes) else {
        return false;
    };
    let mut lines = head.split("\r\n");
    let Some(req_line) = lines.next() else {
        return false;
    };
    let is_http_11 = req_line.ends_with(" HTTP/1.1");
    let mut saw_keep_alive = false;
    for line in lines {
        let Some((name, value)) = line.split_once(':') else { continue };
        if !name.trim().eq_ignore_ascii_case("connection") {
            continue;
        }
        for token in value.split(',') {
            let tok = token.trim();
            if tok.eq_ignore_ascii_case("close") {
                return false;
            }
            if tok.eq_ignore_ascii_case("keep-alive") {
                saw_keep_alive = true;
            }
        }
    }
    is_http_11 || saw_keep_alive
}

/// Determines whether an HTTP/1.1 response head allows reusing the TCP connection.
fn response_allows_keep_alive(head_str: &str) -> bool {
    let mut lines = head_str.lines();
    let Some(status_line) = lines.next() else {
        return false;
    };
    let is_http_11 = status_line.starts_with("HTTP/1.1 ");
    let mut saw_keep_alive = false;
    for line in lines {
        let Some((name, value)) = line.split_once(':') else { continue };
        if !name.trim().eq_ignore_ascii_case("connection") {
            continue;
        }
        for token in value.split(',') {
            let tok = token.trim();
            if tok.eq_ignore_ascii_case("close") {
                return false;
            }
            if tok.eq_ignore_ascii_case("keep-alive") {
                saw_keep_alive = true;
            }
        }
    }
    is_http_11 || saw_keep_alive
}

/// Serves one HTTP/1.1 connection (`GET /v1/crate/<sha256>` or `GET /v1/segz/<blake3>`) with
/// What the server could not do for its clients, counted by every worker (relaxed counters, read
/// once the workers are joined) and reported on its summary line: no 503 is answered silently.
#[derive(Default)]
struct ServeCounts {
    /// A held `.crate` or segment answered 503: its frame, its read or its `BZS1` encoding failed.
    unserved: AtomicU64,
    /// A connection answered 503 and closed: the worker queue was full or gone.
    turned_away: AtomicU64,
    /// An HTTP error response or a batch of discovery replies whose send failed.
    replies_unsent: AtomicU64,
    /// A worker task that could not be started or ended in a failure ([`bstd::task::TaskError`]),
    /// or the scope's join.
    workers_failed: AtomicU64,
}

impl ServeCounts {
    fn read(&self) -> Served {
        Served {
            unserved: self.unserved.load(Ordering::Relaxed),
            turned_away: self.turned_away.load(Ordering::Relaxed),
            replies_unsent: self.replies_unsent.load(Ordering::Relaxed),
            workers_failed: self.workers_failed.load(Ordering::Relaxed),
        }
    }
}

/// [`ServeCounts`] at the server's end: its summary line.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Served {
    pub unserved: u64,
    pub turned_away: u64,
    pub replies_unsent: u64,
    pub workers_failed: u64,
}

impl fmt::Display for Served {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} held files answered 503 (their frame, read or BZS1 encoding failed), {} connections turned away with 503 (the worker queue full), {} HTTP error replies or discovery batches not sent, {} workers not started or failed",
            self.unserved, self.turned_away, self.replies_unsent, self.workers_failed
        )
    }
}

/// Answers 503 for a held file the server could not serve, counted. A failed send of the answer
/// is the client's connection gone, which the caller then ends.
fn answer_unserved(conn: &Conn, send_cx: &Cx, counts: &ServeCounts) {
    counts.unserved.fetch_add(1, Ordering::Relaxed);
    if conn.send_all(send_cx, error_response(503)).is_err() {
        counts.replies_unsent.fetch_add(1, Ordering::Relaxed);
    }
}

/// HTTP/1.1 keep-alive support (up to [`KEEP_ALIVE_REQUESTS_MOST`] sequential requests),
/// enforcing bounded header length (`MAX_REQUEST_HEAD`) and bounded per-request deadlines
/// (`CONN_WAIT`). Segment transfers are ALWAYS `BZS1`-compressed on the wire, with
/// `SegzKind::RawBlps` payloads cached in `bzs1_cache`.
#[expect(clippy::too_many_arguments, reason = "connection handler takes explicit directories, tables, and cache")]
fn serve_conn(
    cx: &Cx,
    clock: &Clock,
    conn: Conn,
    registry: &Dir<ReadOnly>,
    index: CrateTable<'_>,
    segments_dir: Option<&Dir<ReadOnly>>,
    segz_index: SegzTable<'_>,
    bzs1_cache: &Bzs1Cache,
    shutdown: &AtomicBool,
    stop: Option<&AtomicBool>,
    allow_keep_alive: bool,
    corrupt_for_test: bool,
    counts: &ServeCounts,
) {
    let mut head_buf = [0u8; MAX_REQUEST_HEAD];
    let mut got = 0usize;
    let is_stopping = || shutdown.load(Ordering::Relaxed) || stop.map_or(false, |flag| flag.load(Ordering::Relaxed));

    for req_idx in 0..KEEP_ALIVE_REQUESTS_MOST {
        if is_stopping() {
            break;
        }
        let wait_limit = if req_idx == 0 { CONN_WAIT } else { KEEP_ALIVE_IDLE_WAIT };
        let req_cx = cx.until(clock.after(wait_limit));
        let mut clean_eof = false;
        let parsed = loop {
            let so_far = head_buf.get(..got).unwrap_or(&[]);
            match parse_peer_http_request(so_far) {
                PeerHttpRequest::NeedMore => {
                    let Some(tail) = head_buf.get_mut(got..) else {
                        break PeerHttpRequest::BadRequest;
                    };
                    if tail.is_empty() {
                        break PeerHttpRequest::BadRequest;
                    }
                    // Issue one bounded `read_into` per request head (never cancel-and-retry
                    // `Effect::Recv`, which could drop bytes that arrive during cancellation).
                    match conn.read_into(tail).wait(&req_cx) {
                        Ok(0) => {
                            if got == 0 && req_idx > 0 {
                                clean_eof = true;
                            }
                            break PeerHttpRequest::BadRequest;
                        }
                        Ok(n) => got += n,
                        Err(_) => {
                            if req_idx > 0 {
                                clean_eof = true;
                                break PeerHttpRequest::BadRequest;
                            }
                            if let Err(why) = conn.finish(&cx.until(clock.after(CLOSE_WAIT))) {
                                bstd::error::ignored(why, Ignore::SocketAtEnd);
                            }
                            return;
                        }
                    }
                }
                req => break req,
            }
        };
        if clean_eof {
            break;
        }

        let head_end = head_buf
            .get(..got)
            .and_then(|s| s.windows(4).position(|w| w == b"\r\n\r\n"));
        let wants_keep_alive = head_end
            .and_then(|end| head_buf.get(..end))
            .map_or(false, request_wants_keep_alive);
        let can_keep_alive = allow_keep_alive && wants_keep_alive && req_idx + 1 < KEEP_ALIVE_REQUESTS_MOST;

        // Preserve any pipelined next-request bytes past `\r\n\r\n` before reusing `head_buf`.
        if let Some(end) = head_end {
            let consumed = end + 4;
            if consumed < got {
                head_buf.copy_within(consumed..got, 0);
                got -= consumed;
            } else {
                got = 0;
            }
        } else {
            got = 0;
        }

        let send_cx = cx.until(clock.after(CONN_WAIT));
        let keep_open = match parsed {
            PeerHttpRequest::GetCrate(digest) => match lookup_crate(index, &digest) {
                None => {
                    let resp = if can_keep_alive { NOT_FOUND_KEEP_ALIVE } else { error_response(404) };
                    conn.send_all(&send_cx, resp).is_ok() && can_keep_alive
                }
                Some(entry) => {
                    let reserve = usize::try_from(entry.len).unwrap_or(1 << 16);
                    if let Ok(scratch) = Frame::with_reserve(reserve.max(1 << 16).saturating_add(1 << 16), Tag::Other) {
                        let mut body = Bytes::new_in(&scratch, "blaze peer: read .crate for client");
                        if registry.read_all(&send_cx, &entry.path, &mut body).is_ok() {
                            let mut head = [0u8; 160];
                            let payload = body.as_slice();
                            let payload_len = u64::try_from(payload.len()).unwrap_or(0);
                            let head_len = write_ok_head_conn(payload_len, can_keep_alive, &mut head);
                            let head_slice = head.get(..head_len).unwrap_or(&[]);
                            let sent = if let Some((&first, rest)) = payload.split_first().filter(|_| corrupt_for_test) {
                                let flipped = [first ^ 0xff];
                                conn.send_vectored(&send_cx, &[head_slice, &flipped, rest])
                            } else {
                                conn.send_vectored(&send_cx, &[head_slice, payload])
                            };
                            sent.is_ok() && can_keep_alive
                        } else {
                            answer_unserved(&conn, &send_cx, counts);
                            false
                        }
                    } else {
                        answer_unserved(&conn, &send_cx, counts);
                        false
                    }
                }
            },
            PeerHttpRequest::GetSegz(digest) => match (segments_dir, lookup_segz(segz_index, &digest)) {
                (Some(seg_dir), Some(entry)) => {
                    let sent_ok = match entry.kind {
                        SegzKind::PreEncoded => {
                            let reserve = usize::try_from(entry.len).unwrap_or(1 << 16);
                            let frame_cap = reserve.max(1 << 16).saturating_add(1 << 16);
                            if let Ok(scratch) = Frame::with_reserve(frame_cap, Tag::Other) {
                                let mut raw_body = Bytes::new_in(&scratch, "blaze peer: read BZS1 segment for client");
                                if seg_dir.read_all(&send_cx, &entry.path, &mut raw_body).is_ok() {
                                    send_segz_payload(&conn, &send_cx, raw_body.as_slice(), can_keep_alive, corrupt_for_test)
                                } else {
                                    answer_unserved(&conn, &send_cx, counts);
                                    false
                                }
                            } else {
                                answer_unserved(&conn, &send_cx, counts);
                                false
                            }
                        }
                        SegzKind::RawBlps => {
                            let cached = bzs1_cache.get(&digest).or_else(|| {
                                let reserve = usize::try_from(entry.len).unwrap_or(1 << 16);
                                let frame_cap = reserve.saturating_mul(2).max(4 << 20).saturating_add(2 << 20);
                                let scratch = Frame::with_reserve(frame_cap, Tag::Other).ok()?;
                                let mut raw_body = Bytes::new_in(&scratch, "blaze peer: read raw BLPS segment for BZS1 cache");
                                seg_dir.read_all(&send_cx, &entry.path, &mut raw_body).ok()?;
                                let mut encoded = OwnVec::new_in(BZS1_CACHE_ALLOC);
                                encode_wire_segment(raw_body.as_slice(), &mut encoded, BZS1_CACHE_ALLOC).ok()?;
                                let arc = Arc::new_in(encoded, BZS1_CACHE_ALLOC);
                                bzs1_cache.insert(digest, arc.share());
                                Some(arc)
                            });
                            if let Some(payload_arc) = cached {
                                send_segz_payload(&conn, &send_cx, payload_arc.as_slice(), can_keep_alive, corrupt_for_test)
                            } else {
                                answer_unserved(&conn, &send_cx, counts);
                                false
                            }
                        }
                    };
                    sent_ok && can_keep_alive
                }
                (None, _) | (Some(_), None) => {
                    let resp = if can_keep_alive { NOT_FOUND_KEEP_ALIVE } else { error_response(404) };
                    conn.send_all(&send_cx, resp).is_ok() && can_keep_alive
                }
            },
            PeerHttpRequest::NotFound => {
                let resp = if can_keep_alive { NOT_FOUND_KEEP_ALIVE } else { error_response(404) };
                conn.send_all(&send_cx, resp).is_ok() && can_keep_alive
            }
            PeerHttpRequest::MethodNotAllowed => {
                if conn.send_all(&send_cx, error_response(405)).is_err() {
                    counts.replies_unsent.fetch_add(1, Ordering::Relaxed);
                }
                false
            }
            PeerHttpRequest::BadRequest | PeerHttpRequest::NeedMore => {
                if conn.send_all(&send_cx, error_response(400)).is_err() {
                    counts.replies_unsent.fetch_add(1, Ordering::Relaxed);
                }
                false
            }
        };

        if !keep_open {
            break;
        }
    }
    if let Err(why) = conn.finish(&cx.until(clock.after(CLOSE_WAIT))) {
        bstd::error::ignored(why, Ignore::SocketAtEnd);
    }
}

fn send_segz_payload(
    conn: &Conn,
    send_cx: &Cx,
    payload: &[u8],
    keep_alive: bool,
    corrupt_for_test: bool,
) -> bool {
    let mut head = [0u8; 160];
    let payload_len = u64::try_from(payload.len()).unwrap_or(0);
    let head_len = write_ok_head_conn(payload_len, keep_alive, &mut head);
    let head_slice = head.get(..head_len).unwrap_or(&[]);
    let sent = if let Some((&last, init)) = payload.split_last().filter(|_| corrupt_for_test) {
        let flipped = [last ^ 0x5a];
        conn.send_vectored(send_cx, &[head_slice, init, &flipped])
    } else {
        conn.send_vectored(send_cx, &[head_slice, payload])
    };
    sent.is_ok()
}

/// Monotonic nanoseconds since clock start for cross-thread idle-activity tracking.
fn peer_now_ns(clock: &Clock) -> u64 {
    u64::try_from(clock.now().since_start().as_nanos()).unwrap_or(u64::MAX)
}

#[expect(clippy::too_many_arguments, reason = "peer server loop takes explicit capabilities (rule 75)")]
fn serve_loop(
    cx: &Cx,
    clock: &Clock,
    mut listener: Listener,
    udp: Datagrams,
    tcp_port: u16,
    first_conn: Option<Conn>,
    registry: &Dir<ReadOnly>,
    index: CrateTable<'_>,
    segments_dir: Option<&Dir<ReadOnly>>,
    segz_index: SegzTable<'_>,
    idle_expiry: Duration,
    stop: Option<&AtomicBool>,
    corrupt_for_test: bool,
) -> Result<Served, PeerError> {
    let bzs1_cache = Bzs1Cache::new();
    let served = serve_loop_with_cache(
        cx,
        clock,
        &mut listener,
        &udp,
        tcp_port,
        first_conn,
        registry,
        index,
        segments_dir,
        segz_index,
        &bzs1_cache,
        idle_expiry,
        stop,
        corrupt_for_test,
    );
    // The server's sockets at its end, served or failed: closed before its error is returned.
    close_server(cx, clock, listener, Some(udp), None);
    served
}

#[expect(clippy::too_many_arguments, reason = "peer server loop takes explicit capabilities and shared cache (rule 75)")]
fn serve_loop_with_cache(
    cx: &Cx,
    clock: &Clock,
    listener: &mut Listener,
    udp: &Datagrams,
    tcp_port: u16,
    first_conn: Option<Conn>,
    registry: &Dir<ReadOnly>,
    index: CrateTable<'_>,
    segments_dir: Option<&Dir<ReadOnly>>,
    segz_index: SegzTable<'_>,
    bzs1_cache: &Bzs1Cache,
    idle_expiry: Duration,
    stop: Option<&AtomicBool>,
    corrupt_for_test: bool,
) -> Result<Served, PeerError> {
    let active_transfers = CachePadded::new(AtomicU32::new(0));
    let last_active_ns = CachePadded::new(AtomicU64::new(peer_now_ns(clock)));
    let shutdown = AtomicBool::new(false);
    let counts = ServeCounts::default();

    // Dispatch accepted TCP connections to a bounded worker pool (up to `PEER_WORKERS_MOST`)
    // when worker threads are available, so one 32 MiB GET never blocks UDP `HAVE`/`HAVE_SEGZ`
    // replies or concurrent clients.
    let mut conn_rx: Option<blaze_core::chan::Receiver<Conn>> = None;
    let scope = cx.scope();
    let max_workers = usize::try_from(scope.workers().saturating_sub(1))
        .unwrap_or(0)
        .min(PEER_WORKERS_MOST);
    let mut conn_tx: Option<blaze_core::chan::Sender<Conn>> = None;
    let mut worker_tasks: Scratch<'_, bstd::task::Task<'_, ()>> = with alloc = cx.frame().arena().alloc() {
        Scratch::with_capacity(PEER_WORKERS_MOST)
    };
    if max_workers > 0 {
        let (tx, rx) = blaze_core::chan::bounded::<Conn>(PEER_QUEUE_CAP);
        let rx_ref: &blaze_core::chan::Receiver<Conn> = &*conn_rx.insert(rx);
        for _ in 0..max_workers {
            let active_ref = &active_transfers;
            let last_ref = &last_active_ns;
            let shutdown_ref = &shutdown;
            let counts_ref = &counts;
            let spawned_res = scope.must_overlap("blaze-peer-http-worker", TASK_FRAME, move |worker_cx| -> Result<(), PeerError> {
                loop {
                    match rx_ref.recv_timeout_named("blaze peer: waiting for TCP client", WORKER_RECV_WAIT) {
                        Ok(conn) => {
                            active_ref.fetch_add(1, Ordering::Relaxed);
                            serve_conn(
                                worker_cx,
                                clock,
                                conn,
                                registry,
                                index,
                                segments_dir,
                                segz_index,
                                bzs1_cache,
                                shutdown_ref,
                                stop,
                                true,
                                corrupt_for_test,
                                counts_ref,
                            );
                            active_ref.fetch_sub(1, Ordering::Relaxed);
                            last_ref.fetch_max(peer_now_ns(clock), Ordering::Relaxed);
                        }
                        Err(blaze_core::chan::RecvTimeoutError::Timeout) => {
                            if shutdown_ref.load(Ordering::Relaxed) {
                                break;
                            }
                        }
                        Err(blaze_core::chan::RecvTimeoutError::Disconnected) => break,
                    }
                }
                Ok(())
            });
            match spawned_res {
                Ok(task) => with alloc = cx.frame().arena().alloc() { worker_tasks.push(task); },
                // Fewer workers serve (none: the accept loop serves inline), counted.
                Err(_) => {
                    counts.workers_failed.fetch_add(1, Ordering::Relaxed);
                    break;
                }
            }
        }
        if !worker_tasks.is_empty() {
            conn_tx = Some(tx);
        }
    }

    let dispatch_conn = |conn: Conn| {
        if let Some(tx) = &conn_tx {
            match tx.try_send(conn) {
                Ok(()) => {}
                Err(blaze_core::chan::TrySendError::Full(conn) | blaze_core::chan::TrySendError::Disconnected(conn)) => {
                    counts.turned_away.fetch_add(1, Ordering::Relaxed);
                    let send_cx = cx.until(clock.after(CLOSE_WAIT));
                    // A failed answer or close is the turned-away client's connection gone.
                    if conn.send_all(&send_cx, error_response(503)).is_err() {
                        counts.replies_unsent.fetch_add(1, Ordering::Relaxed);
                    }
                    if let Err(why) = conn.finish(&send_cx) {
                        bstd::error::ignored(why, Ignore::SocketAtEnd);
                    }
                }
            }
        } else {
            active_transfers.fetch_add(1, Ordering::Relaxed);
            serve_conn(
                cx,
                clock,
                conn,
                registry,
                index,
                segments_dir,
                segz_index,
                bzs1_cache,
                &shutdown,
                stop,
                false,
                corrupt_for_test,
                &counts,
            );
            active_transfers.fetch_sub(1, Ordering::Relaxed);
            last_active_ns.fetch_max(peer_now_ns(clock), Ordering::Relaxed);
        }
    };

    if let Some(conn) = first_conn {
        last_active_ns.fetch_max(peer_now_ns(clock), Ordering::Relaxed);
        dispatch_conn(conn);
    }

    let mut recv_arm = RecvArm::new();
    let mut rx_batch = Some(Batch::new());
    let mut tx_batch = Batch::new();
    let slots = Slots { most: 16, size: 1200 };
    let tick = if stop.is_some() { WATCHDOG_STOP_TICK } else { WATCHDOG_IDLE_TICK };
    // A wait that failed (not its deadline) ends the server with an error, never as an idle end.
    let mut failed: Option<NetKind> = None;

    loop {
        if stop.map_or(false, |flag| flag.load(Ordering::Relaxed)) {
            break;
        }
        let now_ns = peer_now_ns(clock);
        let active = active_transfers.load(Ordering::Relaxed);
        let last_ns = last_active_ns.load(Ordering::Relaxed);
        let idle_for = Duration::from_nanos(now_ns.saturating_sub(last_ns));
        if active == 0 && idle_for >= idle_expiry {
            break;
        }
        let wait_for = if active > 0 {
            tick
        } else {
            tick.min(idle_expiry.saturating_sub(idle_for))
        };
        let wait_cx = cx.until(clock.after(wait_for));
        match recv_arm.wait_or_accept(&wait_cx, udp, listener, &mut rx_batch, slots) {
            Ok(DatagramsOrAccept::Datagrams(batch)) => {
                tx_batch.clear();
                let current_active = active_transfers.load(Ordering::Relaxed);
                for (head, raw) in batch.each() {
                    if let Some(have) = decode_have(raw) {
                        let mut mask = 0u32;
                        for (bit, digest) in have.iter() {
                            if lookup_crate(index, &digest).is_some() {
                                if let Ok(shift) = u32::try_from(bit) {
                                    if shift < 32 {
                                        mask |= 1u32 << shift;
                                    }
                                }
                            }
                        }
                        if mask != 0 {
                            let reply = encode_has(HasPacket {
                                tcp_port,
                                nonce: have.nonce,
                                mask,
                                active_transfers: current_active,
                            });
                            tx_batch.push(head.peer, Ecn::NotEct, &reply);
                        }
                        continue;
                    }
                    if let Some(have) = decode_have_segz(raw) {
                        let mut mask = 0u32;
                        for (bit, digest) in have.iter() {
                            if lookup_segz(segz_index, &digest).is_some() {
                                if let Ok(shift) = u32::try_from(bit) {
                                    if shift < 32 {
                                        mask |= 1u32 << shift;
                                    }
                                }
                            }
                        }
                        if mask != 0 {
                            let reply = encode_has_segz(HasPacket {
                                tcp_port,
                                nonce: have.nonce,
                                mask,
                                active_transfers: current_active,
                            });
                            tx_batch.push(head.peer, Ecn::NotEct, &reply);
                        }
                    }
                }
                rx_batch = Some(batch);
                if !tx_batch.is_empty() {
                    last_active_ns.fetch_max(peer_now_ns(clock), Ordering::Relaxed);
                    let send_cx = cx.until(clock.after(Duration::from_millis(200)));
                    if let Ok(cleared) = udp.send(&send_cx, tx_batch) {
                        tx_batch = cleared;
                    } else {
                        // The batch is gone with the failed send; the asking clients' probes
                        // time out (take.rs `PeerUse`) and the miss is counted here.
                        counts.replies_unsent.fetch_add(1, Ordering::Relaxed);
                        tx_batch = Batch::new();
                    }
                }
            }
            Ok(DatagramsOrAccept::Accepted(conn)) => {
                last_active_ns.fetch_max(peer_now_ns(clock), Ordering::Relaxed);
                dispatch_conn(conn);
            }
            Err(err) if matches!(err.kind, NetKind::Stopped(Stopped::Deadline { .. })) => {}
            Err(err) => {
                failed = Some(err.kind);
                break;
            }
        }
    }

    recv_arm.disarm(udp);
    shutdown.store(true, Ordering::Relaxed);
    drop(conn_tx);
    for task in worker_tasks {
        if task.join(cx).is_err() {
            counts.workers_failed.fetch_add(1, Ordering::Relaxed);
        }
    }
    if scope.join(cx).is_err() {
        counts.workers_failed.fetch_add(1, Ordering::Relaxed);
    }
    match failed {
        Some(kind) => Err(PeerError::Serve { kind, served: counts.read() }),
        None => Ok(counts.read()),
    }
}

/// Typed failure discovering or fetching a verified `BZS1` (`segz-`) segment from a LAN peer.
#[derive(Debug)]
pub(crate) enum SegzFetchError {
    /// Refused non-LAN peer IP (SSRF protection).
    NotLanPeer(IpAddr),
    EmptyQuery,
    TooManyDigests(usize),
    Net(NetKind),
    InvalidHost,
    HttpStatus(u16),
    BadResponse(&'static str),
    TooLarge { len: u64, most: u64 },
    Wire(WireSegmentError),
    DigestMismatch { wanted: ContentId, got: ContentId },
    NotPublic(Namespace),
}

impl fmt::Display for SegzFetchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SegzFetchError::NotLanPeer(ip) => write!(f, "refused non-LAN peer address {ip}"),
            SegzFetchError::EmptyQuery => f.write_str("empty HAVE_SEGZ digest query"),
            SegzFetchError::TooManyDigests(n) => write!(f, "too many HAVE_SEGZ digests ({n} > {HAVE_MAX_HASHES})"),
            SegzFetchError::Net(kind) => write!(f, "LAN peer network error: {kind:?}"),
            SegzFetchError::InvalidHost => f.write_str("invalid LAN peer host/port"),
            SegzFetchError::HttpStatus(code) => write!(f, "LAN peer HTTP status {code}"),
            SegzFetchError::BadResponse(msg) => write!(f, "bad LAN peer HTTP response: {msg}"),
            SegzFetchError::TooLarge { len, most } => write!(f, "LAN peer BZS1 segment too large ({len} > {most})"),
            SegzFetchError::Wire(err) => write!(f, "LAN peer BZS1 wire error: {err}"),
            SegzFetchError::DigestMismatch { wanted, got } => write!(f, "LAN peer BZS1 digest mismatch (wanted {wanted}, got {got})"),
            SegzFetchError::NotPublic(ns) => write!(f, "LAN peer segment namespace {ns:?} is not PUBLIC"),
        }
    }
}

/// Best LAN peer answering a `HAVE_SEGZ` probe.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct DiscoveredSegzPeer {
    pub addr: SocketAddr,
    pub mask: u32,
    pub active_transfers: u32,
}

/// Sends a `BLZP` `HAVE_SEGZ` probe over UDP using caller-provided `nonce` and `port_seed`
/// (rule 75: no ambient randomness) and waits up to `wait` for unicast `HAS_SEGZ` replies from
/// LAN peers (`is_lan_ip` enforced), selecting the best match deterministically.
#[expect(clippy::too_many_arguments, reason = "explicit capability + seed probe entry (rule 75)")]
pub(crate) fn probe_lan_segz(
    cx: &Cx,
    net: &Net,
    clock: &Clock,
    nonce: u64,
    port_seed: u64,
    targets: &[SocketAddr],
    digests: &[ContentId],
    wait: Duration,
) -> Result<Option<DiscoveredSegzPeer>, SegzFetchError> {
    if digests.is_empty() {
        return Err(SegzFetchError::EmptyQuery);
    }
    if digests.len() > HAVE_MAX_HASHES {
        return Err(SegzFetchError::TooManyDigests(digests.len()));
    }
    let mut wire = [0u8; HAVE_MAX_BYTES];
    let len = encode_have_segz(nonce, digests, &mut wire).ok_or(SegzFetchError::EmptyQuery)?;
    let payload = wire.get(..len).ok_or(SegzFetchError::BadResponse("encoded HAVE_SEGZ slice"))?;

    let bind_ip = if targets.iter().all(|t| t.ip().is_loopback()) { "127.0.0.1" } else { "0.0.0.0" };
    let start_offset = u16::try_from(port_seed % u64::from(EPHEMERAL_SPAN)).unwrap_or(0);
    let mut sock = None;
    let mut last_err = NetKind::NotAllowed;
    for attempt in 0..PORT_TRIES {
        let candidate = EPHEMERAL_START.wrapping_add((start_offset.wrapping_add(attempt)) % EPHEMERAL_SPAN);
        let Ok(hp) = HostPort::new(bind_ip, candidate) else { continue };
        let opts = DgramOptions::default();
        match net.bind_datagrams(cx, &hp, &opts) {
            Ok(bound) => {
                sock = Some(bound);
                break;
            }
            Err(err) => last_err = err.kind,
        }
    }
    let Some(udp) = sock else { return Err(SegzFetchError::Net(last_err)) };

    let mut tx = Batch::new();
    for &target in targets {
        tx.push(target, Ecn::NotEct, payload);
    }
    let send_cx = cx.until(clock.after(wait));
    if let Err(err) = udp.send(&send_cx, tx) {
        if let Err(why) = udp.close(&cx.until(clock.after(CLOSE_WAIT))) {
            bstd::error::ignored(why, Ignore::SocketAtEnd);
        }
        return Err(SegzFetchError::Net(err.kind));
    }

    let deadline = clock.after(wait);
    let slots = Slots { most: 16, size: 64 };
    let mut best: Option<DiscoveredSegzPeer> = None;
    let recv_cx = cx.until(deadline);
    if let Ok(batch) = udp.recv(&recv_cx, Batch::new(), slots) {
        for (head, raw) in batch.each() {
            if !is_lan_ip(head.peer.ip()) {
                continue;
            }
            let Some(has) = decode_has_segz(raw) else { continue };
            if has.nonce != nonce {
                continue;
            }
            let valid_mask = if digests.len() >= 32 { u32::MAX } else { (1u32 << digests.len()) - 1 };
            if has.mask == 0 || (has.mask & !valid_mask) != 0 {
                continue;
            }
            let candidate = DiscoveredSegzPeer {
                addr: SocketAddr::new(head.peer.ip(), has.tcp_port),
                mask: has.mask,
                active_transfers: has.active_transfers,
            };
            let better = match best {
                None => true,
                Some(cur) => {
                    (candidate.mask.count_ones(), core::cmp::Reverse(candidate.active_transfers), core::cmp::Reverse(candidate.addr))
                        > (cur.mask.count_ones(), core::cmp::Reverse(cur.active_transfers), core::cmp::Reverse(cur.addr))
                }
            };
            if better {
                best = Some(candidate);
            }
        }
    }
    udp.close(&cx.until(clock.after(CLOSE_WAIT))).map_err(|error| SegzFetchError::Net(error.kind))?;
    Ok(best)
}

/// Persistent HTTP/1.1 keep-alive connection to a LAN `blaze peer` for fetching multiple verified
/// `BZS1` (`segz-`) segments without paying a fresh TCP handshake per segment.
pub(crate) struct SegzPeerConn {
    peer: SocketAddr,
    conn: Option<Conn>,
}

impl SegzPeerConn {
    /// Connects to a LAN `blaze peer` (enforcing `is_lan_ip` SSRF protection).
    pub(crate) fn connect(
        cx: &Cx,
        net: &Net,
        clock: &Clock,
        peer: SocketAddr,
    ) -> Result<SegzPeerConn, SegzFetchError> {
        if !is_lan_ip(peer.ip()) {
            return Err(SegzFetchError::NotLanPeer(peer.ip()));
        }
        let host_str = ip_to_host_str(peer.ip(), cx.frame());
        let hp = HostPort::new(host_str.as_str(), peer.port()).map_err(|_| SegzFetchError::InvalidHost)?;
        let conn_cx = cx.until(clock.after(CONN_WAIT));
        let conn = net.connect(&conn_cx, &Addr::Tcp(hp)).map_err(|e| SegzFetchError::Net(e.kind))?;
        Ok(SegzPeerConn { peer, conn: Some(conn) })
    }

    /// Whether the underlying HTTP/1.1 keep-alive TCP connection is still open for reuse.
    pub(crate) fn is_open(&self) -> bool {
        self.conn.is_some()
    }


    /// Fetches one `BZS1` segment over this connection (sending `Connection: keep-alive` when
    /// `keep_alive == true`, or `Connection: close` otherwise) and cryptographically verifies its
    /// full canonical `BLPS` BLAKE3 digest and `Namespace::PUBLIC` BEFORE returning any bytes.
    ///
    /// Takes `self` by value and returns the updated connection (still open when keep-alive
    /// succeeded, or closed) alongside the fetch result so the linear [`Conn`] moves by value
    /// without `Option::take` or `Option::replace`.
    #[expect(clippy::too_many_arguments, reason = "verified keep-alive segment fetch takes explicit capabilities and buffer")]
    pub(crate) fn fetch_verified<'w, A: Allocator + Copy>(
        self,
        cx: &Cx,
        clock: &Clock,
        expected: ContentId,
        max_raw_len: u64,
        keep_alive: bool,
        wire_out: &'w mut OwnVec<u8, A>,
        alloc: A,
    ) -> (Self, Result<VerifiedWireSegment<'w, A>, SegzFetchError>) {
        let SegzPeerConn { peer, conn } = self;
        let conn_cx = cx.until(clock.after(CONN_WAIT));
        let hex_bytes = blaze_hex::encode_array::<32, 64>(&expected.0);
        let hex_str = match core::str::from_utf8(&hex_bytes) {
            Ok(s) => s,
            Err(_) => return (SegzPeerConn { peer, conn }, Err(SegzFetchError::BadResponse("digest hex"))),
        };
        let conn_hdr = if keep_alive { "keep-alive" } else { "close" };
        let req = blaze_own::text::format(
            cx.frame(),
            core::format_args!(
                "GET {SEGZ_ROUTE_PREFIX}{hex_str} HTTP/1.1\r\nHost: {}\r\nConnection: {conn_hdr}\r\n\r\n",
                peer,
            ),
        );
        let Some(conn) = conn else {
            return (SegzPeerConn { peer, conn: None }, Err(SegzFetchError::BadResponse("peer connection already closed")));
        };
        let finish_conn = |c: Conn| {
            if let Err(why) = c.finish(&cx.until(clock.after(CLOSE_WAIT))) {
                bstd::error::ignored(why, Ignore::SocketAtEnd);
            }
        };
        let closed = || SegzPeerConn { peer, conn: None };
        if let Err(err) = conn.send_all(&conn_cx, req.as_str().as_bytes()) {
            finish_conn(conn);
            return (closed(), Err(SegzFetchError::Net(err.kind)));
        }

        let mut head_buf = [0u8; MAX_REQUEST_HEAD];
        let mut head_got = 0usize;
        let head_end = loop {
            let so_far = head_buf.get(..head_got).unwrap_or(&[]);
            if let Some(pos) = so_far.windows(4).position(|w| w == b"\r\n\r\n") {
                break pos;
            }
            let Some(tail) = head_buf.get_mut(head_got..) else {
                finish_conn(conn);
                return (closed(), Err(SegzFetchError::BadResponse("response head exceeded bound")));
            };
            if tail.is_empty() {
                finish_conn(conn);
                return (closed(), Err(SegzFetchError::BadResponse("response head exceeded bound")));
            }
            match conn.read_into(tail).wait(&conn_cx) {
                Ok(0) => {
                    finish_conn(conn);
                    return (closed(), Err(SegzFetchError::BadResponse("truncated response head")));
                }
                Ok(n) => head_got += n,
                Err(err) => {
                    finish_conn(conn);
                    return (closed(), Err(SegzFetchError::Net(err.kind)));
                }
            }
        };

        let head_str = match head_buf.get(..head_end).and_then(|b| core::str::from_utf8(b).ok()) {
            Some(s) => s,
            None => {
                finish_conn(conn);
                return (closed(), Err(SegzFetchError::BadResponse("non-UTF-8 response head")));
            }
        };
        let status = match head_str
            .lines()
            .next()
            .and_then(|l| l.split_ascii_whitespace().nth(1))
            .and_then(|code| code.parse::<u16>().ok())
        {
            Some(code) => code,
            None => {
                finish_conn(conn);
                return (closed(), Err(SegzFetchError::BadResponse("missing HTTP status")));
            }
        };
        let server_keep_alive = keep_alive && response_allows_keep_alive(head_str);
        if status != 200 {
            let kept = if server_keep_alive {
                Some(conn)
            } else {
                finish_conn(conn);
                None
            };
            return (SegzPeerConn { peer, conn: kept }, Err(SegzFetchError::HttpStatus(status)));
        }
        let content_len = match head_str.lines().skip(1).find_map(|line| {
            let (name, val) = line.split_once(':')?;
            name.trim().eq_ignore_ascii_case("content-length").then(|| val.trim().parse::<u64>().ok())?
        }) {
            Some(len) => len,
            None => {
                finish_conn(conn);
                return (closed(), Err(SegzFetchError::BadResponse("missing Content-Length")));
            }
        };
        if content_len > MAX_SEGZ_BYTES {
            finish_conn(conn);
            return (closed(), Err(SegzFetchError::TooLarge { len: content_len, most: MAX_SEGZ_BYTES }));
        }
        let target_len = match usize::try_from(content_len) {
            Ok(len) => len,
            Err(_) => {
                finish_conn(conn);
                return (closed(), Err(SegzFetchError::TooLarge { len: content_len, most: MAX_SEGZ_BYTES }));
            }
        };

        wire_out.clear();
        wire_out.resize(target_len, 0);
        let body_start = head_end + 4;
        let initial = head_buf.get(body_start..head_got).unwrap_or(&[]);
        if initial.len() > target_len {
            finish_conn(conn);
            return (closed(), Err(SegzFetchError::BadResponse("extra bytes past Content-Length")));
        }
        if let Some(dst) = wire_out.as_mut_slice().get_mut(..initial.len()) {
            dst.copy_from_slice(initial);
        }
        let mut filled = initial.len();
        let mut reads = 0usize;
        while filled < target_len {
            if reads >= SEGZ_FETCH_READS_MOST {
                finish_conn(conn);
                return (closed(), Err(SegzFetchError::BadResponse("exceeded bounded read count")));
            }
            reads += 1;
            let Some(tail) = wire_out.as_mut_slice().get_mut(filled..target_len) else {
                finish_conn(conn);
                return (closed(), Err(SegzFetchError::BadResponse("body slice")));
            };
            match conn.read_into(tail).wait(&conn_cx) {
                Ok(0) => {
                    finish_conn(conn);
                    return (closed(), Err(SegzFetchError::BadResponse("truncated BZS1 body")));
                }
                Ok(n) => filled += n,
                Err(err) => {
                    finish_conn(conn);
                    return (closed(), Err(SegzFetchError::Net(err.kind)));
                }
            }
        }
        let kept = if server_keep_alive {
            Some(conn)
        } else {
            finish_conn(conn);
            None
        };
        let next = SegzPeerConn { peer, conn: kept };

        // Verify full BZS1 structure AND streaming BLPS BLAKE3 digest BEFORE returning any record!
        let verified = match decode_wire_segment_verified(wire_out.as_slice(), max_raw_len, alloc) {
            Ok(v) => v,
            Err(err) => return (next, Err(SegzFetchError::Wire(err))),
        };
        let described = verified.described();
        if described.namespace != Namespace::PUBLIC {
            return (next, Err(SegzFetchError::NotPublic(described.namespace)));
        }
        if described.digest != expected {
            return (next, Err(SegzFetchError::DigestMismatch { wanted: expected, got: described.digest }));
        }
        (next, Ok(verified))
    }

    /// Explicitly finishes the linear TCP connection.
    /// Taken apart, not closed through `&mut self`: the linear connection is moved out of its
    /// field, so no `SegzPeerConn` is left holding it when `self` ends.
    pub(crate) fn finish(self, cx: &Cx, clock: &Clock) {
        let SegzPeerConn { peer: _, conn } = self;
        if let Some(conn) = conn {
            if let Err(why) = conn.finish(&cx.until(clock.after(CLOSE_WAIT))) {
                bstd::error::ignored(why, Ignore::SocketAtEnd);
            }
        }
    }
}

/// Fetches a `BZS1` compressed segment (`GET /v1/segz/<64-lower-hex>`) from a LAN peer and
/// cryptographically verifies its full canonical `BLPS` BLAKE3 digest and `Namespace::PUBLIC`
/// BEFORE returning any bytes (zero-trust P2P, rule Trust).
#[expect(clippy::too_many_arguments, reason = "single-shot verified peer segment fetch takes explicit capabilities")]
pub(crate) fn fetch_verified_segz_from_peer<'w, A: Allocator + Copy>(
    cx: &Cx,
    net: &Net,
    clock: &Clock,
    peer: SocketAddr,
    expected: ContentId,
    max_raw_len: u64,
    wire_out: &'w mut OwnVec<u8, A>,
    alloc: A,
) -> Result<VerifiedWireSegment<'w, A>, SegzFetchError> {
    let client = SegzPeerConn::connect(cx, net, clock, peer)?;
    let (client, result) = client.fetch_verified(cx, clock, expected, max_raw_len, false, wire_out, alloc);
    client.finish(cx, clock);
    result
}

/// Entry point for `blaze peer [--bind <ip>:0] [--udp-port 41729] [--idle-secs 1800] [--segments <dir>]`.
#[expect(clippy::too_many_arguments, reason = "top-level subcommand entry takes explicit capabilities (rule 75)")]
pub(crate) fn run(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&Env>,
    net: Option<&Net>,
    clock: &Clock,
    rng: &mut Rng,
    out: &Out,
) -> Result<Status, CliError> {
    let cfg = parse_args(args).map_err(CliError::Peer)?;
    let net = net.ok_or_else(|| CliError::Peer(PeerError::NoNet))?;
    let frame = cx.frame();

    let cargo_home = match (crate::env_var(env, "CARGO_HOME")?, crate::env_var(env, "HOME")?) {
        (Some(cargo), _) => blaze_own::text::format(frame, core::format_args!("{cargo}")),
        (None, Some(home)) => blaze_own::text::format(frame, core::format_args!("{}/.cargo", home.trim_end_matches('/'))),
        (None, None) => return Err(CliError::Peer(PeerError::NoCargoHome)),
    };

    let (registry, index) = scan_cargo_cache(cx, fs, cargo_home.as_str(), frame).map_err(CliError::Peer)?;
    let (segments_dir, segz_index) = match segments_dir_arg(args, &cfg) {
        Some(dir_arg) => {
            let opened = fs
                .open_dir(cx, &Path::new(dir_arg).map_err(PeerError::Path).map_err(CliError::Peer)?)
                .map_err(PeerError::Fs)
                .map_err(CliError::Peer)?
                .read_only();
            let segs = scan_segz_dir(cx, &opened, frame).map_err(CliError::Peer)?;
            (Some(opened), segs)
        }
        None => (None, with alloc = frame.arena().alloc() { SegzIndex::new() }),
    };
    let (listener, tcp_port, first_conn) =
        open_listener(cx, net, clock, rng, cfg.bind_ip, cfg.bind_port, frame).map_err(CliError::Peer)?;
    // From here the listener (and the first connection) are linear: each failure closes them
    // before its error is returned.
    let (udp, joined_mcast) = match open_udp(cx, net, cfg.udp_ip, cfg.udp_port, frame) {
        Ok(opened) => opened,
        Err(why) => {
            close_server(cx, clock, listener, None, first_conn);
            return Err(CliError::Peer(why));
        }
    };

    let mcast_note = if joined_mcast { "multicast 239.255.77.77 + broadcast" } else { "unicast/broadcast" };
    let said = out.line(
        cx,
        format_args!(
            "blaze peer: serving {} crate(s) and {} BZS1 segment(s) from {}/{CARGO_CACHE} on http://{}:{tcp_port} (udp {}:{}, {mcast_note}, idle expiry {}s)",
            index.len(),
            segz_index.len(),
            cargo_home.as_str(),
            cfg.bind_ip,
            cfg.udp_ip,
            cfg.udp_port,
            cfg.idle_expiry.as_secs(),
        ),
    );
    if let Err(why) = said {
        close_server(cx, clock, listener, Some(udp), first_conn);
        return Err(why.into());
    }

    let served = serve_loop(
        cx,
        clock,
        listener,
        udp,
        tcp_port,
        first_conn,
        &registry,
        index.as_slice(),
        segments_dir.as_ref(),
        segz_index.as_slice(),
        cfg.idle_expiry,
        None,
        false,
    )
    .map_err(CliError::Peer)?;
    out.line(cx, format_args!("blaze peer: idle expiry reached, exiting; {served}"))?;
    Ok(Status::OK)
}

#[cfg(test)]
mod tests {
    use core::net::{IpAddr, Ipv4Addr, SocketAddr};
    use core::num::NonZeroU32;
    use core::sync::atomic::{AtomicBool, Ordering};
    use core::time::Duration;

    use blaze_own::Alloc;
    use bstd::fs::{Content, Durable};
    use bstd::io::Io;
    use bstd::mem::TASK_FRAME;

    use super::{
        Arc, BZS1_CACHE_ALLOC, Bzs1Cache, CLOSE_WAIT, ContentId, HAVE_HEADER_BYTES, HAVE_MAX_BYTES,
        HasPacket, MAX_SEGZ_BYTES, Namespace, OwnVec, Path, PeerError, PeerHttpRequest, SegzFetchError,
        SegzPeerConn, Served, check_segment, close_server, decode_has_segz, decode_have,
        decode_have_segz, encode_has_segz, encode_have_segz, encode_wire_segment,
        fetch_verified_segz_from_peer, open_listener, open_udp, parse_peer_http_request,
        probe_lan_segz, scan_cargo_cache, scan_segz_dir, serve_loop, serve_loop_with_cache,
    };
    use crate::fetch::LanPeerConfig;
    #[cfg(feature = "fetch")]
    use {
        super::{Bytes, sha256},
        blaze_drive::fetch_task,
        blaze_fetch::{pack::PackView, plan::Unit},
        blaze_own::String as OwnString,
        blaze_tar::{Make, Writer},
        blaze_text::Writes as _,
        crate::fetch::{FetchEnv, Lockfile},
        crate::work::Did,
    };

    #[cfg(feature = "fetch")]
    fn make_crate_bytes(name: &str, version: &str, lib_rs: &[u8]) -> OwnVec<u8, Alloc<'static>> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut tar = OwnVec::new_in(alloc);
        let mut w = Writer::new();
        let mut dir = OwnString::new_in(alloc);
        dir.str(name).str("-").str(version);
        w.entry(dir.as_str(), Make::Dir, &[], &mut tar).expect("dir");

        let mut manifest_path = OwnString::new_in(alloc);
        manifest_path.str(dir.as_str()).str("/Cargo.toml");
        let mut manifest = OwnString::new_in(alloc);
        manifest.str("[package]\nname = \"").str(name).str("\"\nversion = \"").str(version).str("\"\n");
        w.entry(manifest_path.as_str(), Make::File { exec: false }, manifest.as_str().as_bytes(), &mut tar)
            .expect("manifest");

        let mut lib_path = OwnString::new_in(alloc);
        lib_path.str(dir.as_str()).str("/src/lib.rs");
        w.entry(lib_path.as_str(), Make::File { exec: false }, lib_rs, &mut tar).expect("lib");
        w.finish(&mut tar).expect("tar");
        let mut gz = OwnVec::new_in(alloc);
        blaze_deflate::gzip(tar.as_slice(), blaze_deflate::Level::Fast, alloc, &mut gz).expect("gzip");
        gz
    }

    #[cfg(feature = "fetch")]
    fn lock_for_crate(name: &str, version: &str, digest: &[u8; 32]) -> OwnString<Alloc<'static>> {
        let mut s = OwnString::new_in(blaze_own::testing::heap().alloc());
        s.str("version = 4\n\n[[package]]\nname = \"app\"\nversion = \"0.1.0\"\ndependencies = [\n \"")
            .str(name)
            .str("\",\n]\n\n[[package]]\nname = \"")
            .str(name)
            .str("\"\nversion = \"")
            .str(version)
            .str("\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"")
            .hex_bytes(digest)
            .str("\"\n");
        s
    }

    /// Outcome of a loopback peer fetch test (flattened so `Did<'f>` doesn't escape the frame).
    #[cfg(feature = "fetch")]
    enum LoopbackDid {
        DoneClean,
        DoneWithFindings,
        NotDone,
    }

    /// Runs a real loopback `blaze peer` server on a bstd worker thread and drives
    /// `crate::fetch::run` from the parent thread against it (zero `std::fs` / `std::thread`).
    #[cfg(feature = "fetch")]
    fn run_loopback_case(
        label: &str,
        crate_name: &str,
        lib_rs: &[u8],
        udp_port: u16,
        corrupt: bool,
    ) -> (LoopbackDid, Option<OwnVec<u8, Alloc<'static>>>, [u8; 32]) {
        let io: Io = bstd::test::native("/tmp".as_ref()).expect("native world over /tmp");
        let workers = NonZeroU32::new(2).expect("two workers");
        let archive = make_crate_bytes(crate_name, "0.1.0", lib_rs);
        let digest = sha256(archive.as_slice());

        io.with_test_workers(workers, |cx| {
            let fs = io.need_fs().expect("fs");
            let clock = io.need_clock().expect("clock");
            let mut rng = io.need_rng().expect("rng");
            let tag = rng.next_u64() ^ u64::from(udp_port);

            let sub = blaze_own::text::format(cx.frame(), core::format_args!("blaze-peer-test-{label}-{tag:x}"));
            let peer_cargo_abs = blaze_own::text::format(cx.frame(), core::format_args!("/tmp/{}/peer-cargo", sub.as_str()));
            let client_home_abs = blaze_own::text::format(cx.frame(), core::format_args!("/tmp/{}/client-home", sub.as_str()));
            let client_cargo_abs = blaze_own::text::format(cx.frame(), core::format_args!("/tmp/{}/client-cargo", sub.as_str()));
            let crate_rel = blaze_own::text::format(
                cx.frame(),
                core::format_args!(
                    "{}/peer-cargo/registry/cache/index.crates.io-1949cf8c6b5b557f/{crate_name}-0.1.0.crate",
                    sub.as_str(),
                ),
            );
            let client_marker_rel = blaze_own::text::format(cx.frame(), core::format_args!("{}/client-home/.keep", sub.as_str()));
            let cargo_marker_rel = blaze_own::text::format(cx.frame(), core::format_args!("{}/client-cargo/.keep", sub.as_str()));
            fs.root()
                .publish(cx, &Path::new(crate_rel.as_str()).expect("crate path"), Content::bytes(archive.as_slice()), Durable::No)
                .expect("write cached crate");
            fs.root()
                .publish(cx, &Path::new(client_marker_rel.as_str()).expect("home marker"), Content::bytes(b""), Durable::No)
                .expect("mkdir client home");
            fs.root()
                .publish(cx, &Path::new(cargo_marker_rel.as_str()).expect("cargo marker"), Content::bytes(b""), Durable::No)
                .expect("mkdir client cargo");

            let short_cx = cx.until(clock.after(Duration::from_secs(15)));
            let cx = &short_cx;
            let stop = AtomicBool::new(false);
            let (ready_tx, ready_rx) = blaze_core::chan::bounded::<SocketAddr>(1);
            let scope = cx.scope();
            let peer_cargo_str = peer_cargo_abs.as_str();
            let stop_ref = &stop;
            let peer_task = scope
                .must_overlap("blaze-peer-loopback", TASK_FRAME, move |_| -> Result<Served, PeerError> {
                    // Own `Io` world for the peer (mirrors a separate `blaze peer` process so the
                    // client's `Io` and the peer's `Io` never share a driver mutex).
                    let peer_io: Io = bstd::test::native("/tmp".as_ref()).expect("peer native world");
                    let peer_cx = peer_io.cx(Duration::from_secs(30), TASK_FRAME).expect("peer cx");
                    let peer_fs = peer_io.need_fs().expect("peer fs");
                    let peer_net = peer_io.need_net().expect("peer net");
                    let peer_clock = peer_io.need_clock().expect("peer clock");
                    let mut peer_rng = peer_io.need_rng().expect("peer rng");
                    let (registry, index) = scan_cargo_cache(&peer_cx, &peer_fs, peer_cargo_str, peer_cx.frame())?;
                    assert_eq!(index.len(), 1, "peer must have indexed the cached .crate");
                    let ip = IpAddr::V4(Ipv4Addr::LOCALHOST);
                    let (listener, tcp_port, first_conn) =
                        open_listener(&peer_cx, &peer_net, &peer_clock, &mut peer_rng, ip, 0, peer_cx.frame())?;
                    // The listener and the first connection are linear: a failed UDP open closes them.
                    let (udp, _) = match open_udp(&peer_cx, &peer_net, ip, udp_port, peer_cx.frame()) {
                        Ok(opened) => opened,
                        Err(why) => {
                            close_server(&peer_cx, &peer_clock, listener, None, first_conn);
                            return Err(why);
                        }
                    };
                    _ = ready_tx.send(SocketAddr::new(ip, udp_port));
                    serve_loop(
                        &peer_cx,
                        &peer_clock,
                        listener,
                        udp,
                        tcp_port,
                        first_conn,
                        &registry,
                        index.as_slice(),
                        None,
                        &[],
                        Duration::from_secs(30),
                        Some(stop_ref),
                        corrupt,
                    )
                })
                .expect("spawn peer task on worker pool");
            let _stop_on_drop = StopOnDrop(&stop);

            let udp_addr = ready_rx.recv_timeout(Duration::from_secs(5)).expect("peer started");

            let lock = lock_for_crate(crate_name, "0.1.0", &digest);
            let mut lockfile = Lockfile::read(lock.as_str().as_bytes(), blaze_own::testing::heap(), cx.frame()).expect("plan");
            let planned_unit = {
                let planned = blaze_fetch::plan::plan(lockfile.lock, blaze_own::testing::heap().alloc()).expect("plan");
                planned.units.into_iter().find(|u| matches!(u, Unit::Crate { .. })).expect("unit")
            };
            let task_name = fetch_task::name(&planned_unit);
            let env = FetchEnv {
                clock: io.need_clock().expect("clock"),
                checkout: "",
                served: crate::engine_script_reads::Served::Simulated,
                cert_file: None,
                cert_dir: None,
                rustflags: blaze_manifest::rustflags::RustflagsEnv::default(),
                home: Some(client_home_abs.as_str()),
                blaze_home: None,
                cargo_home: Some(client_cargo_abs.as_str()),
                start: None,
                toolchain: blaze_toolchain::PINNED,
                fs: io.need_fs().expect("fs"),
                sdk: crate::sdk::NONE_IN_TESTS,
                linux_sysroot: Ok(None),
                linux_sysroot_env: crate::sdk::LinuxSysrootEnv::default(),
                exe_dir: Err(crate::fetch::ExeDirWhy::NotRead),
                lan_peer: LanPeerConfig { enabled: true, udp_port, unicast_target: Some(udp_addr) },
                // This test deliberately uses real UDP discovery and an HTTP peer.
                shelf_mode: blaze_proc_macro::clang_shelf::ShelfMode::Online,
                target: crate::graph::TargetTriple::host().unwrap_or(crate::graph::TargetTriple::Aarch64AppleDarwin),
                target_given: false,
                target_sysroot_env: None,
                heap: blaze_own::testing::heap(),
            };

            let did = crate::fetch::run(cx, &mut lockfile, &env, task_name, cx.frame()).expect("fetch run");
            stop.store(true, Ordering::Relaxed);
            let peer_result = lockfile.peer_result(udp_addr.ip());
            drop(lockfile); // Release the HTTP client before waiting for the peer's keep-alive connection.
            peer_task.join(cx).expect("the peer server ends without a failure");
            scope.join(cx).expect("the test's scope");
            assert_eq!(peer_result, (u64::from(!corrupt), corrupt));
            let outcome = match did {
                Did::Done(record) if record.findings.is_empty() => LoopbackDid::DoneClean,
                Did::Done(_) => LoopbackDid::DoneWithFindings,
                Did::Failed(failure) => {
                    if !corrupt {
                        panic!("loopback honest peer fetch failed: {failure:?}");
                    }
                    LoopbackDid::NotDone
                }
                Did::FailedSaying(failure, words) | Did::Hole(failure, words) => {
                    if !corrupt {
                        panic!("loopback honest peer fetch failed: {failure:?}: {words}");
                    }
                    LoopbackDid::NotDone
                }
                Did::Need(_) => {
                    if !corrupt {
                        panic!("loopback honest peer fetch returned Did::Need");
                    }
                    LoopbackDid::NotDone
                }
            };

            let key_bytes = crate::fetch::key_hex(&planned_unit.key());
            let key_str = core::str::from_utf8(&key_bytes).expect("hex");
            let stored_rel = blaze_own::text::format(cx.frame(), core::format_args!("{}/client-home/{}/{key_str}", sub.as_str(), blaze_paths::home::SOURCES));
            let stored = {
                let mut rec = Bytes::new_in(cx.frame(), "read stored BLZFPK03");
                if fs.root().read_all(cx, &Path::new(stored_rel.as_str()).expect("stored path"), &mut rec).is_ok() {
                    let mut copy = OwnVec::new_in(blaze_own::testing::heap().alloc());
                    copy.extend_from_slice(rec.as_slice());
                    Some(copy)
                } else {
                    None
                }
            };

            // Best-effort cleanup of the temporary files under /tmp.
            let _ = fs.root().remove(cx, &Path::new(crate_rel.as_str()).expect("p"), Durable::No);
            let _ = fs.root().remove(cx, &Path::new(stored_rel.as_str()).expect("p"), Durable::No);
            let _ = fs.root().remove(cx, &Path::new(client_marker_rel.as_str()).expect("p"), Durable::No);
            let _ = fs.root().remove(cx, &Path::new(cargo_marker_rel.as_str()).expect("p"), Durable::No);

            (outcome, stored, digest)
        })
    }

    /// End-to-end loopback test:
    /// - A real `blaze peer` scans a peer `CARGO_HOME` containing `lan_demo-0.1.0.crate`,
    ///   responds to a `BLZP` `HAVE` probe with `HAS`, and serves `GET /v1/crate/<sha256>`.
    /// - A client with an empty sources store and empty local cargo cache fetches `lan_demo`
    ///   through `crate::fetch::run`, receiving the verified `.crate` from the loopback peer,
    ///   verifying SHA-256, and writing a valid `BLZFPK03` record into `<HOME>/.blaze/sources`.
    #[cfg(feature = "fetch")]
    #[test]
    fn loopback_peer_serves_verified_crate_to_client_fetch() {
        let lib = b"pub fn from_lan() -> u32 { 7 }\n";
        let (did, stored, digest) = run_loopback_case("honest", "lan_demo", lib, 43729, false);
        assert!(matches!(did, LoopbackDid::DoneClean), "expected clean Did::Done from loopback peer");
        let rec = stored.expect("valid BLZFPK03 stored by client fetch");
        let mut ver = OwnString::new_in(blaze_own::testing::heap().alloc());
        ver.str("0.1.0");
        let unit = Unit::Crate { package: blaze_manifest::lock::LockId(0), name: "lan_demo", version: ver, sha256: digest };
        let view = PackView::open_source(&unit.source(), rec.as_slice()).expect("valid BLZFPK04");
        let file = view.read("src/lib.rs", blaze_own::testing::heap().alloc()).expect("read").expect("src/lib.rs");
        assert_eq!(file.bytes.as_slice(), &lib[..]);
    }

    /// End-to-end loopback security test:
    /// - A corrupted loopback peer flips a byte of the `.crate` before serving it.
    /// - The client's SHA-256 verification catches the corruption, bans the peer, NEVER writes
    ///   corrupted bytes into `<HOME>/.blaze/sources`, and falls through cleanly.
    #[cfg(feature = "fetch")]
    #[test]
    fn corrupted_loopback_peer_is_rejected_and_never_stored() {
        let name = "blaze_nonexistent_corrupt_peer_test_crate_99999";
        let (did, stored, _digest) = run_loopback_case("corrupt", name, b"pub fn honest() {}\n", 44729, true);
        assert!(
            matches!(did, LoopbackDid::NotDone),
            "corrupted peer bytes MUST NEVER produce Did::Done"
        );
        assert!(
            stored.is_none(),
            "corrupted peer bytes MUST NEVER be written into the sources store"
        );
    }

    #[test]
    fn lan_peer_config_honors_opt_out_env() {
        assert!(LanPeerConfig::from_env(None).enabled);
        assert!(LanPeerConfig::from_env(Some("")).enabled);
        assert!(LanPeerConfig::from_env(Some("0")).enabled);
        assert!(LanPeerConfig::from_env(Some("false")).enabled);
        assert!(!LanPeerConfig::from_env(Some("1")).enabled);
        assert!(!LanPeerConfig::from_env(Some("true")).enabled);
    }

    #[test]
    fn segz_wire_protocol_round_trip_and_http_routing() {
        let d1 = ContentId::of("peer segz test", b"one");
        let d2 = ContentId::of("peer segz test", b"two");
        let mut buf = [0u8; HAVE_MAX_BYTES];
        assert!(encode_have_segz(1, &[], &mut buf).is_none());
        let len = encode_have_segz(0xfeed_face_cafe_babe, &[d1, d2], &mut buf).expect("encode HAVE_SEGZ");
        assert_eq!(len, HAVE_HEADER_BYTES + 64);
        assert!(decode_have(&buf[..len]).is_none(), "HAVE_SEGZ must not decode as crate HAVE");
        let have = decode_have_segz(&buf[..len]).expect("decode HAVE_SEGZ");
        assert_eq!(have.nonce, 0xfeed_face_cafe_babe);
        assert_eq!(have.len(), 2);
        assert_eq!(have.hash(0), Some(d1));
        assert_eq!(have.hash(1), Some(d2));

        let has_wire = encode_has_segz(HasPacket { tcp_port: 41800, nonce: 77, mask: 0b10, active_transfers: 1 });
        let has = decode_has_segz(&has_wire).expect("decode HAS_SEGZ");
        assert_eq!(has.tcp_port, 41800);
        assert_eq!(has.nonce, 77);
        assert_eq!(has.mask, 0b10);
        assert_eq!(has.active_transfers, 1);

        let hex = blaze_hex::encode_array::<32, 64>(&d1.0);
        let hex_str = core::str::from_utf8(&hex).expect("hex");
        let alloc = blaze_own::testing::heap().alloc();
        let req = blaze_own::text::format(alloc, core::format_args!("GET /v1/segz/{hex_str} HTTP/1.1\r\nHost: 127.0.0.1\r\n\r\n"));
        assert_eq!(parse_peer_http_request(req.as_bytes()), PeerHttpRequest::GetSegz(d1));
        assert_eq!(
            parse_peer_http_request(b"GET /v1/segz/../../etc/passwd HTTP/1.1\r\nHost: x\r\n\r\n"),
            PeerHttpRequest::NotFound
        );
        assert_eq!(
            parse_peer_http_request(b"POST /v1/segz/0000000000000000000000000000000000000000000000000000000000000000 HTTP/1.1\r\n\r\n"),
            PeerHttpRequest::MethodNotAllowed
        );
    }

    fn make_test_segment(namespace: Namespace, alloc: Alloc<'static>) -> (OwnVec<u8, Alloc<'static>>, OwnVec<u8, Alloc<'static>>, ContentId, OwnVec<(ContentId, blaze_keyed::kind::Tag, OwnVec<u8, Alloc<'static>>), Alloc<'static>>) {
        let mut records: OwnVec<(ContentId, blaze_keyed::kind::Tag, OwnVec<u8, Alloc<'static>>), Alloc<'static>> = OwnVec::new_in(alloc);
        for i in 0..8u8 {
            let key = ContentId::of("peer bzs1 segment record", &[i]);
            let mut payload = OwnVec::new_in(alloc);
            for _ in 0..32 {
                payload.extend_from_slice(b"repetitive compiler record bytes ");
                payload.push(i);
            }
            records.push((key, blaze_keyed::kind::Tag(3), payload));
        }
        records.sort_by_key(|(k, _, _)| *k);
        let mut refs: OwnVec<(blaze_keyed::exec::RecordRef, &[u8]), Alloc<'static>> = OwnVec::with_capacity_in(records.len(), alloc);
        for (k, t, p) in records.iter() {
            refs.push((blaze_keyed::exec::RecordRef { key: *k, tag: *t }, p.as_slice()));
        }
        let mut raw_buf = Default::default();
        blaze_cas::plain::seal_segment(namespace, &refs, &mut raw_buf).expect("seal segment");
        let desc = check_segment(&raw_buf).expect("check sealed");
        let mut raw = OwnVec::new_in(alloc);
        raw.extend_from_slice(&raw_buf);
        let mut wire = OwnVec::new_in(alloc);
        encode_wire_segment(raw.as_slice(), &mut wire, alloc).expect("encode BZS1");
        (raw, wire, desc.digest, records)
    }

    /// Ensures a loopback peer worker always receives its stop signal on panic unwind BEFORE
    /// `Scope::drop` waits to abandon the task (preventing `bstd::task` hang aborts).
    struct StopOnDrop<'a>(&'a AtomicBool);
    impl Drop for StopOnDrop<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Relaxed);
        }
    }

    /// What the loopback peer does with the one segment it advertises.
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Serving {
        Honest,
        /// It flips a byte of what it sends.
        Corrupt,
        /// Its file is removed after the probe, before the fetch: the server answers 503.
        Vanished,
    }

    fn run_segz_loopback(label: &str, udp_port: u16, serving: Serving) {
        let corrupt = serving == Serving::Corrupt;
        let alloc = blaze_own::testing::heap().alloc();
        let (raw, wire, digest, records) = make_test_segment(Namespace::PUBLIC, alloc);
        assert!(
            wire.len() < raw.len(),
            "BZS1 wire segment ({} B) must eliminate uncompressed BLPS bloat ({} B)",
            wire.len(),
            raw.len()
        );

        let io: Io = bstd::test::native("/tmp".as_ref()).expect("native world over /tmp");
        let workers = NonZeroU32::new(2).expect("two workers");
        io.with_test_workers(workers, |cx| {
            let fs = io.need_fs().expect("fs");
            let net = io.need_net().expect("net");
            let clock = io.need_clock().expect("clock");
            let mut rng = io.need_rng().expect("rng");
            let tag = rng.next_u64() ^ u64::from(udp_port);

            let sub = blaze_own::text::format(cx.frame(), core::format_args!("blaze-peer-segz-{label}-{tag:x}"));
            let peer_cargo_abs = blaze_own::text::format(cx.frame(), core::format_args!("/tmp/{}/peer-cargo", sub.as_str()));
            let cargo_marker_rel = blaze_own::text::format(cx.frame(), core::format_args!("{}/peer-cargo/registry/.keep", sub.as_str()));
            let hex = blaze_hex::encode_array::<32, 64>(&digest.0);
            let hex_str = core::str::from_utf8(&hex).expect("hex");
            let segz_rel = blaze_own::text::format(cx.frame(), core::format_args!("{}/segs/segz-{hex_str}", sub.as_str()));
            let segs_dir_rel = blaze_own::text::format(cx.frame(), core::format_args!("{}/segs", sub.as_str()));

            fs.root()
                .publish(cx, &Path::new(cargo_marker_rel.as_str()).expect("cargo marker"), Content::bytes(b""), Durable::No)
                .expect("mkdir cargo");
            fs.root()
                .publish(cx, &Path::new(segz_rel.as_str()).expect("segz path"), Content::bytes(wire.as_slice()), Durable::No)
                .expect("write segz file");

            let short_cx = cx.until(clock.after(Duration::from_secs(15)));
            let cx = &short_cx;
            let stop = AtomicBool::new(false);
            let (ready_tx, ready_rx) = blaze_core::chan::bounded::<SocketAddr>(1);
            let scope = cx.scope();
            let peer_cargo_str = peer_cargo_abs.as_str();
            let segs_rel_str = segs_dir_rel.as_str();
            let stop_ref = &stop;

            let peer_task = scope
                .must_overlap("blaze-peer-segz-loopback", TASK_FRAME, move |_| -> Result<Served, PeerError> {
                    let peer_io: Io = bstd::test::native("/tmp".as_ref()).expect("peer native world");
                    let peer_cx = peer_io.cx(Duration::from_secs(30), TASK_FRAME).expect("peer cx");
                    let peer_fs = peer_io.need_fs().expect("peer fs");
                    let peer_net = peer_io.need_net().expect("peer net");
                    let peer_clock = peer_io.need_clock().expect("peer clock");
                    let mut peer_rng = peer_io.need_rng().expect("peer rng");
                    let (registry, index) = scan_cargo_cache(&peer_cx, &peer_fs, peer_cargo_str, peer_cx.frame())?;
                    let seg_dir = peer_fs.open_dir(&peer_cx, &Path::new(segs_rel_str)?)?.read_only();
                    let segz_index = scan_segz_dir(&peer_cx, &seg_dir, peer_cx.frame())?;
                    assert_eq!(segz_index.len(), 1, "peer must advertise the BZS1 segment");
                    let ip = IpAddr::V4(Ipv4Addr::LOCALHOST);
                    let (listener, tcp_port, first_conn) =
                        open_listener(&peer_cx, &peer_net, &peer_clock, &mut peer_rng, ip, 0, peer_cx.frame())?;
                    // The listener and the first connection are linear: a failed UDP open closes them.
                    let (udp, _) = match open_udp(&peer_cx, &peer_net, ip, udp_port, peer_cx.frame()) {
                        Ok(opened) => opened,
                        Err(why) => {
                            close_server(&peer_cx, &peer_clock, listener, None, first_conn);
                            return Err(why);
                        }
                    };
                    _ = ready_tx.send(SocketAddr::new(ip, udp_port));
                    serve_loop(
                        &peer_cx,
                        &peer_clock,
                        listener,
                        udp,
                        tcp_port,
                        first_conn,
                        &registry,
                        index.as_slice(),
                        Some(&seg_dir),
                        segz_index.as_slice(),
                        Duration::from_secs(30),
                        Some(stop_ref),
                        corrupt,
                    )
                })
                .expect("spawn peer segz task");
            let _stop_on_drop = StopOnDrop(&stop);

            let udp_addr = ready_rx.recv_timeout(Duration::from_secs(5)).expect("peer started");
            // `bstd::test::native` fixes `Io::rng` seed at 0; mix `udp_port` so parallel loopback
            // tests never reuse an identical probe nonce or ephemeral port start offset.
            let nonce = rng.next_u64() ^ (u64::from(udp_port).wrapping_mul(0x9e37_79b9_7f4a_7c15));
            let port_seed = rng.next_u64() ^ u64::from(udp_port);
            let found = probe_lan_segz(cx, &net, &clock, nonce, port_seed, &[udp_addr], &[digest], Duration::from_secs(2))
                .expect("probe_lan_segz")
                .expect("peer must answer HAS_SEGZ");
            assert_eq!(found.mask, 1);
            if serving == Serving::Vanished {
                fs.root().remove(cx, &Path::new(segz_rel.as_str()).expect("p"), Durable::No).expect("remove the advertised segment");
            }

            let mut wire_buf = OwnVec::new_in(alloc);
            let fetched = fetch_verified_segz_from_peer(
                cx,
                &net,
                &clock,
                found.addr,
                digest,
                u64::try_from(raw.len()).unwrap_or(MAX_SEGZ_BYTES),
                &mut wire_buf,
                alloc,
            );
            stop.store(true, Ordering::Relaxed);
            let served = peer_task.join(cx).expect("the peer server ends without a failure");
            scope.join(cx).expect("the test's scope");

            if serving == Serving::Vanished {
                assert!(matches!(fetched, Err(SegzFetchError::HttpStatus(503))), "a vanished segment is not a 503: {:?}", fetched.as_ref().err());
                assert_eq!(served.unserved, 1, "the 503 is not counted in the server's summary: {served}");
            } else {
                assert_eq!(served.unserved, 0, "{served}");
            }
            if corrupt {
                assert!(fetched.is_err(), "corrupted BZS1 peer response MUST be rejected");
            } else if serving == Serving::Honest {
                let verified = fetched.expect("verified BZS1 segment from loopback peer");
                assert_eq!(verified.described().digest, digest);
                assert_eq!(verified.len(), records.len());
                for ((got_k, got_t, got_p), (want_k, want_t, want_p)) in verified.iter().zip(records.iter()) {
                    assert_eq!((got_k, got_t, got_p), (*want_k, *want_t, want_p.as_slice()));
                }
                drop(verified);
                assert_eq!(wire_buf.len(), wire.len(), "transfer must be compressed BZS1, not raw BLPS");
            }

            let _ = fs.root().remove(cx, &Path::new(segz_rel.as_str()).expect("p"), Durable::No);
            let _ = fs.root().remove(cx, &Path::new(cargo_marker_rel.as_str()).expect("p"), Durable::No);
        });
    }

    #[test]
    fn loopback_peer_advertises_serves_and_fetches_verified_bzs1_segment() {
        run_segz_loopback("honest", 45729, Serving::Honest);
    }

    /// A held segment the server cannot read is answered 503 and counted in its summary (the
    /// cause removed, the file kept, the count is 0: the honest case above).
    #[test]
    fn a_503_the_peer_answers_is_counted_in_its_summary() {
        run_segz_loopback("vanished", 48729, Serving::Vanished);
    }

    #[test]
    fn corrupted_loopback_peer_bzs1_segment_is_rejected() {
        run_segz_loopback("corrupt", 46729, Serving::Corrupt);
    }

    #[test]
    fn scan_segz_dir_refuses_private_local_segments() {
        let alloc = blaze_own::testing::heap().alloc();
        let (raw, wire, digest, _) = make_test_segment(Namespace::LOCAL, alloc);
        let io = Io::simulated(bstd::io::SimWorld::new(91, bstd::io::Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, TASK_FRAME).expect("cx");
        let fs = io.need_fs().expect("fs");
        let hex = blaze_hex::encode_array::<32, 64>(&digest.0);
        let hex_str = core::str::from_utf8(&hex).expect("hex");
        let segz_path = blaze_own::text::format(cx.frame(), core::format_args!("priv/segz-{hex_str}"));
        let raw_path = blaze_own::text::format(cx.frame(), core::format_args!("priv/seg-{hex_str}"));
        fs.root().publish(&cx, &Path::new(segz_path.as_str()).expect("p"), Content::bytes(wire.as_slice()), Durable::No).expect("w");
        fs.root().publish(&cx, &Path::new(raw_path.as_str()).expect("p"), Content::bytes(raw.as_slice()), Durable::No).expect("w");
        let dir = fs.open_dir(&cx, &Path::new("priv").expect("p")).expect("dir").read_only();
        let indexed = scan_segz_dir(&cx, &dir, cx.frame()).expect("scan");
        assert!(indexed.is_empty(), "Namespace::LOCAL segments must NEVER be advertised over LAN P2P");
    }

    #[test]
    fn keep_alive_segz_client_reuses_connection_and_caches_raw_blps_compression() {
        let alloc = blaze_own::testing::heap().alloc();
        let (raw1, wire1, digest1, records1) = make_test_segment(Namespace::PUBLIC, alloc);
        // Build a second distinct public raw BLPS segment.
        let mut recs2: OwnVec<(ContentId, blaze_keyed::kind::Tag, OwnVec<u8, Alloc<'static>>), Alloc<'static>> = OwnVec::new_in(alloc);
        for i in 10..18u8 {
            let key = ContentId::of("peer bzs1 segment record two", &[i]);
            let mut payload = OwnVec::new_in(alloc);
            for _ in 0..32 {
                payload.extend_from_slice(b"second segment repetitive bytes ");
                payload.push(i);
            }
            recs2.push((key, blaze_keyed::kind::Tag(3), payload));
        }
        recs2.sort_by_key(|(k, _, _)| *k);
        let mut refs2: OwnVec<(blaze_keyed::exec::RecordRef, &[u8]), Alloc<'static>> = OwnVec::with_capacity_in(recs2.len(), alloc);
        for (k, t, p) in recs2.iter() {
            refs2.push((blaze_keyed::exec::RecordRef { key: *k, tag: *t }, p.as_slice()));
        }
        let mut raw2_buf = Default::default();
        blaze_cas::plain::seal_segment(Namespace::PUBLIC, &refs2, &mut raw2_buf).expect("seal segment 2");
        let desc2 = check_segment(&raw2_buf).expect("check segment 2");
        let digest2 = desc2.digest;

        let io: Io = bstd::test::native("/tmp".as_ref()).expect("native world over /tmp");
        let workers = NonZeroU32::new(2).expect("two workers");
        io.with_test_workers(workers, |cx| {
            let fs = io.need_fs().expect("fs");
            let net = io.need_net().expect("net");
            let clock = io.need_clock().expect("clock");
            let mut rng = io.need_rng().expect("rng");
            let udp_port = 47729u16;
            let tag = rng.next_u64() ^ u64::from(udp_port);

            let sub = blaze_own::text::format(cx.frame(), core::format_args!("blaze-peer-ka-{tag:x}"));
            let peer_cargo_abs = blaze_own::text::format(cx.frame(), core::format_args!("/tmp/{}/peer-cargo", sub.as_str()));
            let cargo_marker_rel = blaze_own::text::format(cx.frame(), core::format_args!("{}/peer-cargo/registry/.keep", sub.as_str()));
            let hex1 = blaze_hex::encode_array::<32, 64>(&digest1.0);
            let hex1_str = core::str::from_utf8(&hex1).expect("hex1");
            let hex2 = blaze_hex::encode_array::<32, 64>(&digest2.0);
            let hex2_str = core::str::from_utf8(&hex2).expect("hex2");
            // Publish BOTH as raw `seg-` BLPS files to exercise `SegzKind::RawBlps` + `Bzs1Cache`.
            let seg1_rel = blaze_own::text::format(cx.frame(), core::format_args!("{}/segs/seg-{hex1_str}", sub.as_str()));
            let seg2_rel = blaze_own::text::format(cx.frame(), core::format_args!("{}/segs/seg-{hex2_str}", sub.as_str()));
            let segs_dir_rel = blaze_own::text::format(cx.frame(), core::format_args!("{}/segs", sub.as_str()));

            fs.root().publish(cx, &Path::new(cargo_marker_rel.as_str()).expect("p"), Content::bytes(b""), Durable::No).expect("w");
            fs.root().publish(cx, &Path::new(seg1_rel.as_str()).expect("p"), Content::bytes(raw1.as_slice()), Durable::No).expect("w");
            fs.root().publish(cx, &Path::new(seg2_rel.as_str()).expect("p"), Content::bytes(&raw2_buf), Durable::No).expect("w");

            let short_cx = cx.until(clock.after(Duration::from_secs(10)));
            let cx = &short_cx;
            let stop = AtomicBool::new(false);
            let (ready_tx, ready_rx) = blaze_core::chan::bounded::<SocketAddr>(1);
            let (encodes_tx, encodes_rx) = blaze_core::chan::bounded::<u32>(1);
            let scope = cx.scope();
            let peer_cargo_str = peer_cargo_abs.as_str();
            let segs_rel_str = segs_dir_rel.as_str();
            let stop_ref = &stop;

            let peer_task = scope
                .must_overlap("blaze-peer-ka-server", TASK_FRAME, move |_| -> Result<Served, PeerError> {
                    let peer_io: Io = bstd::test::native("/tmp".as_ref()).expect("peer native world");
                    let peer_workers = NonZeroU32::new(4).expect("four peer workers");
                    peer_io.with_test_workers(peer_workers, |peer_cx| -> Result<Served, PeerError> {
                        let peer_fs = peer_io.need_fs().expect("peer fs");
                        let peer_net = peer_io.need_net().expect("peer net");
                        let peer_clock = peer_io.need_clock().expect("peer clock");
                        let mut peer_rng = peer_io.need_rng().expect("peer rng");
                        let (registry, index) = scan_cargo_cache(peer_cx, &peer_fs, peer_cargo_str, peer_cx.frame())?;
                        let seg_dir = peer_fs.open_dir(peer_cx, &Path::new(segs_rel_str)?)?.read_only();
                        let segz_index = scan_segz_dir(peer_cx, &seg_dir, peer_cx.frame())?;
                        assert_eq!(segz_index.len(), 2, "peer must index both raw BLPS segments");
                        let ip = IpAddr::V4(Ipv4Addr::LOCALHOST);
                        let (mut listener, tcp_port, first_conn) =
                            open_listener(peer_cx, &peer_net, &peer_clock, &mut peer_rng, ip, 0, peer_cx.frame())?;
                        // The listener and the first connection are linear: a failed UDP open closes them.
                        let (udp, _) = match open_udp(peer_cx, &peer_net, ip, udp_port, peer_cx.frame()) {
                            Ok(opened) => opened,
                            Err(why) => {
                                close_server(peer_cx, &peer_clock, listener, None, first_conn);
                                return Err(why);
                            }
                        };
                        let cache = Bzs1Cache::new();
                        _ = ready_tx.send(SocketAddr::new(ip, udp_port));
                        let res = serve_loop_with_cache(
                            peer_cx,
                            &peer_clock,
                            &mut listener,
                            &udp,
                            tcp_port,
                            first_conn,
                            &registry,
                            index.as_slice(),
                            Some(&seg_dir),
                            segz_index.as_slice(),
                            &cache,
                            Duration::from_secs(30),
                            Some(stop_ref),
                            false,
                        );
                        _ = encodes_tx.send(cache.encodes());
                        let close_cx = peer_cx.until(peer_clock.after(CLOSE_WAIT));
                        let _ = udp.close(&close_cx);
                        let _ = listener.close(&close_cx);
                        res
                    })
                })
                .expect("spawn peer ka server");
            let _stop_on_drop = StopOnDrop(&stop);

            let udp_addr = ready_rx.recv_timeout(Duration::from_secs(5)).expect("peer started");
            let nonce = rng.next_u64() ^ (u64::from(udp_port).wrapping_mul(0x9e37_79b9_7f4a_7c15));
            let port_seed = rng.next_u64() ^ u64::from(udp_port);
            let found = probe_lan_segz(cx, &net, &clock, nonce, port_seed, &[udp_addr], &[digest1, digest2], Duration::from_secs(2))
                .expect("probe_lan_segz")
                .expect("peer must answer HAS_SEGZ");
            assert_eq!(found.mask, 0b11, "peer must advertise both raw BLPS segments");

            // Reuse ONE HTTP/1.1 keep-alive connection for 3 requests: seg1, seg2, seg1 again.
            let client = SegzPeerConn::connect(cx, &net, &clock, found.addr).expect("connect keep-alive");
            let mut wire_buf = OwnVec::new_in(alloc);

            let client = {
                let (client, res) = client.fetch_verified(cx, &clock, digest1, u64::try_from(raw1.len()).unwrap_or(MAX_SEGZ_BYTES), true, &mut wire_buf, alloc);
                let v1 = res.expect("first GET seg1");
                assert_eq!(v1.described().digest, digest1);
                assert_eq!(v1.len(), records1.len());
                client
            };
            assert!(client.is_open(), "keep-alive connection must remain open after first GET");
            assert_eq!(wire_buf.len(), wire1.len());

            let client = {
                let (client, res) = client.fetch_verified(cx, &clock, digest2, u64::try_from(raw2_buf.len()).unwrap_or(MAX_SEGZ_BYTES), true, &mut wire_buf, alloc);
                let v2 = res.expect("second GET seg2 on same keep-alive connection");
                assert_eq!(v2.described().digest, digest2);
                assert_eq!(v2.len(), recs2.len());
                client
            };
            assert!(client.is_open(), "keep-alive connection must remain open after second GET");

            let client = {
                let (client, res) = client.fetch_verified(cx, &clock, digest1, u64::try_from(raw1.len()).unwrap_or(MAX_SEGZ_BYTES), false, &mut wire_buf, alloc);
                let v1_again = res.expect("third GET seg1 (cached BZS1) on same keep-alive connection");
                assert_eq!(v1_again.described().digest, digest1);
                assert_eq!(v1_again.len(), records1.len());
                client
            };
            assert!(!client.is_open(), "Connection: close must close the client connection");
            client.finish(cx, &clock);

            stop.store(true, Ordering::Relaxed);
            let served = peer_task.join(cx).expect("the keep-alive peer server ends without a failure");
            let _ = scope.join(cx);
            // All three GETs were answered 200 on one connection: no 503 of either kind.
            assert_eq!(served.unserved, 0, "{served}");
            assert_eq!(served.turned_away, 0, "{served}");
            let encodes = encodes_rx.recv_timeout(Duration::from_secs(5)).expect("encode count");
            assert_eq!(encodes, 2, "Bzs1Cache must compress each RawBlps segment once (3 GETs -> 2 encodes, got {encodes})");

            let _ = fs.root().remove(cx, &Path::new(seg1_rel.as_str()).expect("p"), Durable::No);
            let _ = fs.root().remove(cx, &Path::new(seg2_rel.as_str()).expect("p"), Durable::No);
            let _ = fs.root().remove(cx, &Path::new(cargo_marker_rel.as_str()).expect("p"), Durable::No);
        });
    }

    #[test]
    fn bzs1_s3_fifo_promotes_hot_entries_resists_scans_and_honors_ghost_and_caps() {
        // Put all test digests into shard 0 so S3-FIFO small (2) / main (4) / ghost dynamics are
        // exercised deterministically in a single shard.
        let cache = Bzs1Cache::with_limits(6 * 16, 6, 2, 4);
        let id = |k: u8| -> ContentId {
            let mut b = [0u8; 32];
            b[0] = 0; // shard 0
            b[1] = k;
            ContentId(b)
        };
        let payload = |k: u8| -> Arc<OwnVec<u8, blaze_mem::Kept>, blaze_mem::Kept> {
            let mut v = OwnVec::with_capacity_in(16, BZS1_CACHE_ALLOC);
            v.resize(16, k);
            Arc::new_in(v, BZS1_CACHE_ALLOC)
        };

        // Insert `hot` and hit it twice so freq = 2 (> 0).
        cache.insert(id(1), payload(1));
        assert!(cache.get(&id(1)).is_some());
        assert!(cache.get(&id(1)).is_some());

        // Stream 12 one-hit-wonder scan items through the 6-entry shard: `hot` must be promoted
        // from `small` to `main` and survive the scan while one-hit wonders evict out of `small`!
        for k in 10..22u8 {
            cache.insert(id(k), payload(k));
        }
        assert!(
            cache.get(&id(1)).is_some(),
            "re-accessed hot entry must promote to S3-FIFO main queue and survive one-hit scan"
        );
        assert!(
            cache.total_bytes.load(Ordering::Acquire) <= 6 * 16,
            "byte cap must hold strictly across O(1) ring evictions"
        );

        // One-hit wonder `id(10)` was evicted to `ghost`; re-inserting it promotes straight to `main`.
        assert!(cache.get(&id(10)).is_none());
        cache.insert(id(10), payload(10));
        assert!(cache.get(&id(10)).is_some());
        // Stream 4 more cold items through `small`: `id(10)` in `main` survives small evictions!
        for k in 30..34u8 {
            cache.insert(id(k), payload(k));
        }
        assert!(
            cache.get(&id(10)).is_some(),
            "ghost-promoted entry enters main FIFO directly and survives small-queue churn"
        );
    }
}
