//! Deterministic Boundary Event Log (`BZRL01`).
//!
//! Records ONLY non-deterministic boundary inputs (clocks, RNG draws, network packets, actor
//! ingress, syscall returns, filesystem reads, user input, and panic markers) rather than
//! per-instruction traces. Every record is length-prefixed, canonically little-endian, strictly
//! monotonic in [`EventSeq`], and chained with domain-separated BLAKE3 so corrupt records and partial frames
//! are rejected. Without a required seal, truncation at a record boundary is indistinguishable
//! from a shorter valid stream.
//!
//! # Wire layout (`BZRL01`, little-endian)
//!
//! ## Header ([`HEADER_LEN`] = 56 bytes)
//! | Offset | Size | Field |
//! |---|---|---|
//! | `0..8` | 8 | `magic = b"BZRL01\0\0"` |
//! | `8..10` | 2 | `version: u16 = 1` |
//! | `10..12` | 2 | `flags: u16` (bit 0 reserved for sealed-signed metadata) |
//! | `12..16` | 4 | `reserved: u32 = 0` |
//! | `16..24` | 8 | `initial_seed: u64` |
//! | `24..56` | 32 | `program_digest: [u8; 32]` |
//!
//! Initial chain hash: `chain_0 = BLAKE3_derive_key("blaze-replay BZRL01 header v1", header[0..56])`.
//!
//! ## Event record
//! | Offset | Size | Field |
//! |---|---|---|
//! | `0..4` | 4 | `body_len: u32` (`1..=MAX_EVENT_BODY_LEN`) |
//! | `4..12` | 8 | `seq: u64` (strictly `0, 1, 2, ...`) |
//! | `12..12+L` | `L` | `body` (`[tag: u8 | variant fields...]`) |
//! | `12+L..44+L` | 32 | `chain_hash = BLAKE3_derive_key("blaze-replay BZRL01 event-chain v1", prev_chain \|\| seq_le \|\| body_len_le \|\| body)` |
//!
//! ## Optional sealed trailer (`BZRSIG01`)
//! Starts with sentinel `TRAILER_SENTINEL: u32 = u32::MAX` (impossible as `body_len`), followed by:
//! - `magic: [u8; 8] = b"BZRSIG01"`
//! - `event_count: u64`
//! - `final_chain_hash: [u8; 32]`
//! - `has_sig: u8` (`0` = BLAKE3 digest seal only, `1` = Ed25519 signature present)
//! - when `has_sig == 1`: `public_key: [u8; 32]` + `signature: [u8; 64]`
//! - `trailer_digest: [u8; 32]` (BLAKE3 over header digest + preceding trailer bytes excluding sentinel)

#![blaze::sans_io]

use core::fmt;

use blaze_blake3::Hasher;
use blaze_ed25519::Refused as Ed25519Refused;

/// Canonical `BZRL01` file header magic bytes.
pub const LOG_MAGIC: [u8; 8] = *b"BZRL01\0\0";

/// Current `BZRL01` format version.
pub const LOG_VERSION: u16 = 1;

/// Fixed byte length of the `BZRL01` file header.
pub const HEADER_LEN: usize = 56;

/// Fixed byte framing overhead per event record (`body_len: 4` + `seq: 8` + `chain_hash: 32`).
pub const RECORD_OVERHEAD: usize = 44;

/// Maximum permitted encoded body size of a single boundary event (16 MiB).
pub const MAX_EVENT_BODY_LEN: usize = 16 * 1024 * 1024;

/// Maximum permitted encoded body size as `u32`.
pub const MAX_EVENT_BODY_LEN_U32: u32 = 16 * 1024 * 1024;

/// Sentinel `u32` preceding an optional `BZRSIG01` bundle trailer (`> MAX_EVENT_BODY_LEN_U32`).
pub const TRAILER_SENTINEL: u32 = u32::MAX;

/// Canonical `BZRSIG01` sealed crash-bundle trailer magic bytes.
pub const TRAILER_MAGIC: [u8; 8] = *b"BZRSIG01";

/// Exact byte length of an unsigned `BZRSIG01` trailer (including 4-byte sentinel).
pub const TRAILER_UNSIGNED_LEN: usize = 4 + 8 + 8 + 32 + 1 + 32;

/// Exact byte length of an Ed25519-signed `BZRSIG01` trailer (including 4-byte sentinel).
pub const TRAILER_SIGNED_LEN: usize = TRAILER_UNSIGNED_LEN + 32 + 64;

/// Exact byte length of the canonical Ed25519 signing message returned by [`bundle_signing_message`].
pub const BUNDLE_SIGNING_MESSAGE_LEN: usize = 96;

/// Header flag requiring the bundle to end with a valid Ed25519-signed `BZRSIG01` trailer
/// (headers without this flag accept unsealed, BLAKE3-sealed, or Ed25519-signed streams).
pub const FLAG_SIGNED: u16 = 1 << 0;

/// Mask of all recognized header flag bits.
pub const KNOWN_HEADER_FLAGS: u16 = FLAG_SIGNED;

const DOMAIN_HEADER: &str = "blaze-replay BZRL01 header v1";
const DOMAIN_EVENT_CHAIN: &str = "blaze-replay BZRL01 event-chain v1";
const DOMAIN_TRAILER: &str = "blaze-replay BZRSIG01 trailer v1";
const DOMAIN_BUNDLE_SIG_24: [u8; 24] = *b"blaze-replay-bundle-v01\0";

/// Wire tags for [`BoundaryEvent`] variants.
pub const TAG_CLOCK_TICK: u8 = 0;
pub const TAG_RNG_DRAW: u8 = 1;
pub const TAG_NET_RECV: u8 = 2;
pub const TAG_ACTOR_INGRESS: u8 = 3;
pub const TAG_SYSCALL_RETURN: u8 = 4;
pub const TAG_FS_READ: u8 = 5;
pub const TAG_USER_INPUT: u8 = 6;
pub const TAG_PANIC_MARKER: u8 = 7;

/// Strict monotonic 0-based event sequence number in a `BZRL01` trace.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct EventSeq(pub u64);

impl EventSeq {
    /// Sequence number of the first event in any non-empty trace (`EventSeq(0)`).
    pub const ZERO: EventSeq = EventSeq(0);

    /// Returns the raw `u64` sequence number.
    #[inline]
    #[must_use]
    pub const fn as_u64(self) -> u64 {
        self.0
    }

    /// Returns the next monotonic sequence number, or `None` on `u64::MAX` overflow.
    #[inline]
    #[must_use]
    pub const fn next(self) -> Option<EventSeq> {
        match self.0.checked_add(1) {
            Some(v) => Some(EventSeq(v)),
            None => None,
        }
    }

    /// Returns the preceding sequence number, or `None` for [`EventSeq::ZERO`].
    #[inline]
    #[must_use]
    pub const fn prev(self) -> Option<EventSeq> {
        match self.0.checked_sub(1) {
            Some(v) => Some(EventSeq(v)),
            None => None,
        }
    }

    /// Saturating addition of `delta`.
    #[inline]
    #[must_use]
    pub const fn saturating_add(self, delta: u64) -> EventSeq {
        EventSeq(self.0.saturating_add(delta))
    }

    /// Saturating subtraction of `delta`.
    #[inline]
    #[must_use]
    pub const fn saturating_sub(self, delta: u64) -> EventSeq {
        EventSeq(self.0.saturating_sub(delta))
    }
}

impl fmt::Display for EventSeq {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "#{}", self.0)
    }
}

/// Zero-copy non-deterministic boundary input recorded in a `BZRL01` trace.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BoundaryEvent<'a> {
    /// Monotonic clock reading in nanoseconds.
    ClockTick { mono_ns: u64 },
    /// Randomness bytes drawn from a host or seeded RNG seam.
    RngDraw { bytes: &'a [u8] },
    /// Incoming network payload on logical connection `conn_id`.
    NetRecv { conn_id: u64, payload: &'a [u8] },
    /// Incoming actor mailbox payload delivered to actor `dst`.
    ActorIngress { dst: u64, payload: &'a [u8] },
    /// Host/guest syscall completion return value and output bytes.
    SyscallReturn { nr: u32, ret: i64, out_bytes: &'a [u8] },
    /// Filesystem read result keyed by the 32-byte path BLAKE3 hash.
    FsRead { path_hash: [u8; 32], bytes: &'a [u8] },
    /// Interactive user input bytes (keyboard, terminal, RPC command).
    UserInput { bytes: &'a [u8] },
    /// Panic or trap site marker with 32-byte call-site hash and UTF-8 message.
    PanicMarker { site_hash: [u8; 32], msg: &'a str },
}

impl<'a> BoundaryEvent<'a> {
    /// Canonical 1-byte wire tag for this variant.
    #[inline]
    #[must_use]
    pub const fn kind_tag(&self) -> u8 {
        match self {
            BoundaryEvent::ClockTick { .. } => TAG_CLOCK_TICK,
            BoundaryEvent::RngDraw { .. } => TAG_RNG_DRAW,
            BoundaryEvent::NetRecv { .. } => TAG_NET_RECV,
            BoundaryEvent::ActorIngress { .. } => TAG_ACTOR_INGRESS,
            BoundaryEvent::SyscallReturn { .. } => TAG_SYSCALL_RETURN,
            BoundaryEvent::FsRead { .. } => TAG_FS_READ,
            BoundaryEvent::UserInput { .. } => TAG_USER_INPUT,
            BoundaryEvent::PanicMarker { .. } => TAG_PANIC_MARKER,
        }
    }

    /// Canonical human- and LLM-readable variant name.
    #[inline]
    #[must_use]
    pub const fn kind_name(&self) -> &'static str {
        match self {
            BoundaryEvent::ClockTick { .. } => "ClockTick",
            BoundaryEvent::RngDraw { .. } => "RngDraw",
            BoundaryEvent::NetRecv { .. } => "NetRecv",
            BoundaryEvent::ActorIngress { .. } => "ActorIngress",
            BoundaryEvent::SyscallReturn { .. } => "SyscallReturn",
            BoundaryEvent::FsRead { .. } => "FsRead",
            BoundaryEvent::UserInput { .. } => "UserInput",
            BoundaryEvent::PanicMarker { .. } => "PanicMarker",
        }
    }

    /// Number of variable payload bytes carried by this event (`0` for `ClockTick`).
    #[inline]
    #[must_use]
    pub const fn payload_len(&self) -> usize {
        match self {
            BoundaryEvent::ClockTick { .. } => 0,
            BoundaryEvent::RngDraw { bytes }
            | BoundaryEvent::NetRecv { payload: bytes, .. }
            | BoundaryEvent::ActorIngress { payload: bytes, .. }
            | BoundaryEvent::SyscallReturn { out_bytes: bytes, .. }
            | BoundaryEvent::FsRead { bytes, .. }
            | BoundaryEvent::UserInput { bytes } => bytes.len(),
            BoundaryEvent::PanicMarker { msg, .. } => msg.len(),
        }
    }

    /// Exact encoded body byte length (tag + variant fields), or `None` on overflow.
    #[inline]
    #[must_use]
    pub const fn encoded_body_len(&self) -> Option<usize> {
        let fixed: usize = match self {
            BoundaryEvent::ClockTick { .. } => 1 + 8,
            BoundaryEvent::RngDraw { .. } | BoundaryEvent::UserInput { .. } => 1 + 4,
            BoundaryEvent::NetRecv { .. } | BoundaryEvent::ActorIngress { .. } => 1 + 8 + 4,
            BoundaryEvent::SyscallReturn { .. } => 1 + 4 + 8 + 4,
            BoundaryEvent::FsRead { .. } | BoundaryEvent::PanicMarker { .. } => 1 + 32 + 4,
        };
        fixed.checked_add(self.payload_len())
    }
}

/// Per-variant event counts collected when scanning or summarizing a `BZRL01` trace.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct EventKindCounts {
    pub clock_tick: u64,
    pub rng_draw: u64,
    pub net_recv: u64,
    pub actor_ingress: u64,
    pub syscall_return: u64,
    pub fs_read: u64,
    pub user_input: u64,
    pub panic_marker: u64,
}

impl EventKindCounts {
    /// Increments the counter matching `ev`.
    #[inline]
    pub fn record(&mut self, ev: &BoundaryEvent<'_>) {
        match ev {
            BoundaryEvent::ClockTick { .. } => self.clock_tick = self.clock_tick.saturating_add(1),
            BoundaryEvent::RngDraw { .. } => self.rng_draw = self.rng_draw.saturating_add(1),
            BoundaryEvent::NetRecv { .. } => self.net_recv = self.net_recv.saturating_add(1),
            BoundaryEvent::ActorIngress { .. } => self.actor_ingress = self.actor_ingress.saturating_add(1),
            BoundaryEvent::SyscallReturn { .. } => self.syscall_return = self.syscall_return.saturating_add(1),
            BoundaryEvent::FsRead { .. } => self.fs_read = self.fs_read.saturating_add(1),
            BoundaryEvent::UserInput { .. } => self.user_input = self.user_input.saturating_add(1),
            BoundaryEvent::PanicMarker { .. } => self.panic_marker = self.panic_marker.saturating_add(1),
        }
    }

    /// Sum of all recorded event counts.
    #[inline]
    #[must_use]
    pub const fn total(&self) -> u64 {
        self.clock_tick
            .saturating_add(self.rng_draw)
            .saturating_add(self.net_recv)
            .saturating_add(self.actor_ingress)
            .saturating_add(self.syscall_return)
            .saturating_add(self.fs_read)
            .saturating_add(self.user_input)
            .saturating_add(self.panic_marker)
    }
}

/// Decoded `BZRL01` file header.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LogHeader {
    /// Format version (always [`LOG_VERSION`] = `1`).
    pub version: u16,
    /// Bitmask of header flags.
    pub flags: u16,
    /// Root deterministic seed associated with the recorded execution.
    pub initial_seed: u64,
    /// Content-addressed BLAKE3 digest of the recorded target program / state machine.
    pub program_digest: [u8; 32],
    /// Initial BLAKE3 chain hash derived from the canonical 56-byte header.
    pub header_digest: [u8; 32],
}

impl LogHeader {
    /// Constructs a canonical `BZRL01` header and computes its initial BLAKE3 digest.
    #[must_use]
    pub fn new(initial_seed: u64, program_digest: [u8; 32]) -> Self {
        Self::with_flags(0, initial_seed, program_digest)
    }

    /// Preserves explicit flags so [`ReplayRecorder::with_header`] can reject unknown bits.
    #[must_use]
    pub fn with_flags(flags: u16, initial_seed: u64, program_digest: [u8; 32]) -> Self {
        let raw = encode_header_bytes(LOG_VERSION, flags, initial_seed, &program_digest);
        let header_digest = compute_header_digest(&raw);
        Self { version: LOG_VERSION, flags, initial_seed, program_digest, header_digest }
    }

    /// Serializes this header into its canonical 56-byte wire representation.
    #[must_use]
    pub fn to_bytes(&self) -> [u8; HEADER_LEN] {
        encode_header_bytes(self.version, self.flags, self.initial_seed, &self.program_digest)
    }

    /// Parses and validates a 56-byte `BZRL01` header prefix from `bytes`.
    pub fn decode(bytes: &[u8]) -> Result<Self, ReplayError> {
        if bytes.len() < HEADER_LEN {
            return Err(ReplayError::TruncatedHeader { available: bytes.len() });
        }
        let header_slice = &bytes[..HEADER_LEN];
        if header_slice[0..8] != LOG_MAGIC {
            return Err(ReplayError::InvalidMagic);
        }
        let version = read_u16_le(header_slice, 8)?;
        if version != LOG_VERSION {
            return Err(ReplayError::UnsupportedVersion { found: version });
        }
        let flags = read_u16_le(header_slice, 10)?;
        if (flags & !KNOWN_HEADER_FLAGS) != 0 {
            return Err(ReplayError::UnknownHeaderFlags { flags });
        }
        let reserved = read_u32_le(header_slice, 12)?;
        if reserved != 0 {
            return Err(ReplayError::NonZeroReserved { value: reserved });
        }
        let initial_seed = read_u64_le(header_slice, 16)?;
        let program_digest = read_array_32(header_slice, 24)?;
        let header_digest = compute_header_digest(header_slice);
        Ok(Self { version, flags, initial_seed, program_digest, header_digest })
    }
}

/// Optional Ed25519 signature attached to a sealed `BZRSIG01` crash bundle.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BundleSignature {
    /// 32-byte Ed25519 public verifying key.
    pub public_key: [u8; 32],
    /// 64-byte strict RFC 8032 Ed25519 signature over [`bundle_signing_message`].
    pub signature: [u8; 64],
}

/// Decoded and verified `BZRSIG01` trailer sealing a portable crash bundle.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BundleTrailer {
    /// Total number of boundary events covered by this bundle.
    pub event_count: u64,
    /// Final BLAKE3 chain hash after event `event_count - 1` (or `header_digest` when empty).
    pub final_chain_hash: [u8; 32],
    /// Optional Ed25519 signature verified via `blaze-ed25519`.
    pub signature: Option<BundleSignature>,
    /// BLAKE3 integrity digest over the trailer body.
    pub trailer_digest: [u8; 32],
}

/// External Ed25519 signing hook for sealing portable crash bundles (`blaze-ed25519` itself is
/// verification-only by design, so secret keys live exclusively in caller/CI signers).
pub trait BundleSigner {
    /// Returns the 32-byte Ed25519 public key corresponding to this signer.
    fn public_key(&self) -> [u8; 32];

    /// Produces a strict RFC 8032 64-byte Ed25519 signature over `message`.
    fn sign(&self, message: &[u8; BUNDLE_SIGNING_MESSAGE_LEN]) -> [u8; 64];
}

/// Builds the canonical 96-byte signing payload verified by [`verify_bundle_signature`].
///
/// Layout: `DOMAIN_BUNDLE_SIG_24 (24 B) || header_digest (32 B) || final_chain_hash (32 B) || event_count_le (8 B)`.
#[must_use]
pub fn bundle_signing_message(
    header_digest: &[u8; 32],
    final_chain_hash: &[u8; 32],
    event_count: u64,
) -> [u8; BUNDLE_SIGNING_MESSAGE_LEN] {
    let mut msg = [0u8; BUNDLE_SIGNING_MESSAGE_LEN];
    msg[0..24].copy_from_slice(&DOMAIN_BUNDLE_SIG_24);
    msg[24..56].copy_from_slice(header_digest);
    msg[56..88].copy_from_slice(final_chain_hash);
    msg[88..96].copy_from_slice(&event_count.to_le_bytes());
    msg
}

/// Verifies an Ed25519 [`BundleSignature`] over `(header_digest, final_chain_hash, event_count)`
/// using `blaze-ed25519`'s strict cofactorless RFC 8032 verifier.
pub fn verify_bundle_signature(
    header_digest: &[u8; 32],
    final_chain_hash: &[u8; 32],
    event_count: u64,
    sig: &BundleSignature,
) -> Result<(), ReplayError> {
    let msg = bundle_signing_message(header_digest, final_chain_hash, event_count);
    blaze_ed25519::verify(&sig.public_key, &msg, &sig.signature)
        .map_err(ReplayError::InvalidSignature)
}

/// One decoded boundary event together with its sequence number, chain hash, and wire offsets.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RecordedEvent<'a> {
    /// Monotonic sequence number of this event.
    pub seq: EventSeq,
    /// Zero-copy boundary event payload.
    pub event: BoundaryEvent<'a>,
    /// BLAKE3 chain hash immediately after this event.
    pub chain_hash: [u8; 32],
    /// Byte offset where this record begins in the `BZRL01` buffer.
    pub record_offset: usize,
    /// Byte offset immediately following this record (start of next record or trailer).
    pub next_offset: usize,
}

/// Typed refusal errors for `BZRL01` recording, decoding, verification, and replay stepping.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReplayError {
    /// Output sink lacked capacity to accept the encoded bytes.
    SinkFull { needed: usize, remaining: usize },
    /// Recorder encountered an earlier sink write failure and is poisoned to prevent partial-frame corruption.
    RecorderPoisoned,
    /// Recorder was already sealed with a `BZRSIG01` trailer and cannot accept more events.
    RecorderSealed,
    /// Event sequence number overflowed `u64::MAX`.
    SequenceOverflow,
    /// Encoded event body exceeded [`MAX_EVENT_BODY_LEN`].
    PayloadTooLarge { body_len: usize },
    /// Input buffer was shorter than [`HEADER_LEN`].
    TruncatedHeader { available: usize },
    /// Magic bytes did not equal [`LOG_MAGIC`].
    InvalidMagic,
    /// Header version did not equal [`LOG_VERSION`].
    UnsupportedVersion { found: u16 },
    /// Header carried unrecognized flag bits.
    UnknownHeaderFlags { flags: u16 },
    /// Header reserved field was non-zero.
    NonZeroReserved { value: u32 },
    /// Event record was truncated before its declared `body_len` + 32-byte chain hash.
    TruncatedRecord { seq: EventSeq, needed: usize, available: usize },
    /// Record carried a `body_len` of `0` or above [`MAX_EVENT_BODY_LEN`].
    InvalidBodyLength { offset: usize, body_len: u32 },
    /// Record sequence number broke strict monotonicity (`expected != found`).
    SequenceMismatch { expected: EventSeq, found: EventSeq },
    /// Record BLAKE3 chain hash did not match the recomputed hash (corruption or tampering).
    ChainHashMismatch { seq: EventSeq },
    /// Event body began with an unrecognized variant tag byte.
    UnknownEventTag { seq: EventSeq, tag: u8 },
    /// Event body length did not match the exact bytes required by its variant fields.
    MalformedEventBody { seq: EventSeq, tag: u8 },
    /// `PanicMarker` message bytes were not valid UTF-8.
    InvalidUtf8 { seq: EventSeq },
    /// Sealed trailer was truncated or malformed.
    MalformedTrailer { offset: usize },
    /// Sealed trailer `event_count` or `final_chain_hash` disagreed with the event stream.
    TrailerMismatch { expected_events: u64, found_events: u64 },
    /// Sealed trailer BLAKE3 integrity digest did not match.
    TrailerDigestMismatch,
    /// Unexpected trailing bytes appeared after a sealed `BZRSIG01` trailer.
    TrailingBytes { extra: usize },
    /// Ed25519 signature verification failed.
    InvalidSignature(Ed25519Refused),
    /// Expected a signed bundle with a specific public key, but the bundle was unsigned or signed by another key.
    UnexpectedSigner,
    /// Requested sequence number exceeded the number of events in the trace.
    SeqOutOfBounds { requested: u64, total_events: u64 },
    /// Replay adapter encountered a different boundary event kind than requested by the program.
    UnexpectedEventKind { seq: EventSeq, expected: &'static str, found: &'static str },
    /// Replay adapter requested more bytes than the recorded `RngDraw` or payload contained.
    PayloadLengthMismatch { seq: EventSeq, expected: usize, found: usize },
    /// Replay adapter reached end-of-trace before the program finished requesting boundary inputs.
    UnexpectedEndOfLog { expected_seq: EventSeq },
    /// Internal checkpoint offset was out of range for the underlying log buffer.
    InvalidCheckpointOffset { offset: usize, log_len: usize },
}

impl fmt::Display for ReplayError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ReplayError::SinkFull { needed, remaining } => {
                write!(f, "replay sink full: needed {needed} bytes with {remaining} remaining")
            }
            ReplayError::RecorderPoisoned => {
                f.write_str("replay recorder is poisoned after a prior sink write failure")
            }
            ReplayError::RecorderSealed => f.write_str("replay recorder is already sealed"),
            ReplayError::SequenceOverflow => f.write_str("replay event sequence overflowed u64::MAX"),
            ReplayError::PayloadTooLarge { body_len } => {
                write!(f, "boundary event body length {body_len} exceeds max {MAX_EVENT_BODY_LEN}")
            }
            ReplayError::TruncatedHeader { available } => {
                write!(f, "truncated BZRL01 header: got {available} bytes, need {HEADER_LEN}")
            }
            ReplayError::InvalidMagic => f.write_str("invalid BZRL01 header magic"),
            ReplayError::UnsupportedVersion { found } => {
                write!(f, "unsupported BZRL01 version {found} (expected {LOG_VERSION})")
            }
            ReplayError::UnknownHeaderFlags { flags } => {
                write!(f, "unrecognized BZRL01 header flags 0x{flags:04x}")
            }
            ReplayError::NonZeroReserved { value } => {
                write!(f, "non-zero BZRL01 reserved header field 0x{value:08x}")
            }
            ReplayError::TruncatedRecord { seq, needed, available } => {
                write!(f, "truncated BZRL01 record at {seq}: need {needed} bytes, have {available}")
            }
            ReplayError::InvalidBodyLength { offset, body_len } => {
                write!(f, "invalid BZRL01 record body length {body_len} at offset {offset}")
            }
            ReplayError::SequenceMismatch { expected, found } => {
                write!(f, "BZRL01 sequence mismatch: expected {expected}, found {found}")
            }
            ReplayError::ChainHashMismatch { seq } => {
                write!(f, "BZRL01 BLAKE3 chain hash mismatch at {seq}")
            }
            ReplayError::UnknownEventTag { seq, tag } => {
                write!(f, "unknown BZRL01 event tag {tag} at {seq}")
            }
            ReplayError::MalformedEventBody { seq, tag } => {
                write!(f, "malformed BZRL01 event body for tag {tag} at {seq}")
            }
            ReplayError::InvalidUtf8 { seq } => {
                write!(f, "invalid UTF-8 in BZRL01 PanicMarker at {seq}")
            }
            ReplayError::MalformedTrailer { offset } => {
                write!(f, "malformed BZRSIG01 trailer at offset {offset}")
            }
            ReplayError::TrailerMismatch { expected_events, found_events } => {
                write!(
                    f,
                    "BZRSIG01 trailer mismatch: stream had {expected_events} events, trailer declared {found_events}"
                )
            }
            ReplayError::TrailerDigestMismatch => {
                f.write_str("BZRSIG01 trailer BLAKE3 integrity digest mismatch")
            }
            ReplayError::TrailingBytes { extra } => {
                write!(f, "unexpected {extra} trailing bytes after BZRSIG01 trailer")
            }
            ReplayError::InvalidSignature(refused) => {
                write!(f, "BZRSIG01 Ed25519 signature verification failed: {refused}")
            }
            ReplayError::UnexpectedSigner => {
                f.write_str("BZRSIG01 bundle is unsigned or signed by a different Ed25519 public key")
            }
            ReplayError::SeqOutOfBounds { requested, total_events } => {
                write!(f, "requested replay sequence #{requested} out of bounds (total events: {total_events})")
            }
            ReplayError::UnexpectedEventKind { seq, expected, found } => {
                write!(f, "replay divergence at {seq}: expected {expected}, log contained {found}")
            }
            ReplayError::PayloadLengthMismatch { seq, expected, found } => {
                write!(f, "replay payload length mismatch at {seq}: expected {expected} bytes, log had {found}")
            }
            ReplayError::UnexpectedEndOfLog { expected_seq } => {
                write!(f, "unexpected end of replay log waiting for {expected_seq}")
            }
            ReplayError::InvalidCheckpointOffset { offset, log_len } => {
                write!(f, "invalid replay checkpoint offset {offset} for log of {log_len} bytes")
            }
        }
    }
}

/// Sans-IO byte sink for streaming [`ReplayRecorder`] output without implicit heap allocation.
pub trait LogSink {
    /// Appends all bytes of `bytes` to the sink or returns [`ReplayError::SinkFull`].
    fn write_all(&mut self, bytes: &[u8]) -> Result<(), ReplayError>;
}

/// Zero-allocation [`LogSink`] writing into a caller-supplied `&mut [u8]`.
#[derive(Debug)]
pub struct SliceSink<'a> {
    buf: &'a mut [u8],
    pos: usize,
}

impl<'a> SliceSink<'a> {
    /// Creates a slice sink writing from offset `0`.
    #[inline]
    pub fn new(buf: &'a mut [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    /// Number of bytes written so far.
    #[inline]
    #[must_use]
    pub const fn written_len(&self) -> usize {
        self.pos
    }

    /// Remaining writable byte capacity.
    #[inline]
    #[must_use]
    pub const fn remaining(&self) -> usize {
        self.buf.len().saturating_sub(self.pos)
    }

    /// Borrows the written prefix.
    #[inline]
    #[must_use]
    pub fn as_slice(&self) -> &[u8] {
        &self.buf[..self.pos]
    }
}

impl LogSink for SliceSink<'_> {
    fn write_all(&mut self, bytes: &[u8]) -> Result<(), ReplayError> {
        let remaining = self.remaining();
        if bytes.len() > remaining {
            return Err(ReplayError::SinkFull { needed: bytes.len(), remaining });
        }
        let end = self.pos + bytes.len();
        self.buf[self.pos..end].copy_from_slice(bytes);
        self.pos = end;
        Ok(())
    }
}

/// Zero-allocation fixed-capacity owned inline buffer implementing [`LogSink`].
#[derive(Clone, Debug)]
pub struct FixedLogBuf<const N: usize> {
    buf: [u8; N],
    len: usize,
}

impl<const N: usize> FixedLogBuf<N> {
    /// Creates an empty inline log buffer of capacity `N` bytes.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self { buf: [0u8; N], len: 0 }
    }

    /// Number of valid bytes stored.
    #[inline]
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` when zero bytes have been written.
    #[inline]
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Remaining writable capacity in bytes.
    #[inline]
    #[must_use]
    pub const fn remaining(&self) -> usize {
        N.saturating_sub(self.len)
    }

    /// Borrows the valid written bytes.
    #[inline]
    #[must_use]
    pub fn as_slice(&self) -> &[u8] {
        &self.buf[..self.len]
    }

    /// Mutably borrows the valid written bytes (useful for corruption testing).
    #[inline]
    #[must_use]
    pub fn as_mut_slice(&mut self) -> &mut [u8] {
        &mut self.buf[..self.len]
    }

    /// Resets the buffer length to `0`.
    #[inline]
    pub fn clear(&mut self) {
        self.len = 0;
    }
}

impl<const N: usize> Default for FixedLogBuf<N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const N: usize> LogSink for FixedLogBuf<N> {
    fn write_all(&mut self, bytes: &[u8]) -> Result<(), ReplayError> {
        let remaining = self.remaining();
        if bytes.len() > remaining {
            return Err(ReplayError::SinkFull { needed: bytes.len(), remaining });
        }
        let end = self.len + bytes.len();
        self.buf[self.len..end].copy_from_slice(bytes);
        self.len = end;
        Ok(())
    }
}

/// Zero-storage [`LogSink`] that only counts exact encoded byte length.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct CountingSink {
    bytes_written: usize,
}

impl CountingSink {
    /// Creates a new counting sink starting at 0 bytes.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self { bytes_written: 0 }
    }

    /// Exact number of encoded bytes counted so far.
    #[inline]
    #[must_use]
    pub const fn bytes_written(&self) -> usize {
        self.bytes_written
    }
}

impl LogSink for CountingSink {
    fn write_all(&mut self, bytes: &[u8]) -> Result<(), ReplayError> {
        match self.bytes_written.checked_add(bytes.len()) {
            Some(total) => {
                self.bytes_written = total;
                Ok(())
            }
            None => Err(ReplayError::SinkFull {
                needed: bytes.len(),
                remaining: usize::MAX - self.bytes_written,
            }),
        }
    }
}

#[derive(Debug)]
enum RecorderState {
    Open,
    Poisoned,
    Sealed,
}

/// Streaming `BZRL01` boundary-event recorder with incremental BLAKE3 hash chaining and optional
/// Ed25519 crash-bundle sealing.
#[derive(Debug)]
pub struct ReplayRecorder<S> {
    sink: S,
    header: LogHeader,
    next_seq: u64,
    chain_hash: [u8; 32],
    bytes_written: usize,
    counts: EventKindCounts,
    state: RecorderState,
}

impl<S: LogSink> ReplayRecorder<S> {
    pub(crate) fn require_open(&self) -> Result<(), ReplayError> {
        match self.state {
            RecorderState::Open => Ok(()),
            RecorderState::Poisoned => Err(ReplayError::RecorderPoisoned),
            RecorderState::Sealed => Err(ReplayError::RecorderSealed),
        }
    }

    fn end_after(&self, needed: usize) -> Result<usize, ReplayError> {
        self.bytes_written.checked_add(needed).ok_or(ReplayError::SinkFull {
            needed,
            remaining: usize::MAX - self.bytes_written,
        })
    }

    /// Initializes a new `BZRL01` stream by writing the 56-byte header to `sink`.
    pub fn new(sink: S, initial_seed: u64, program_digest: [u8; 32]) -> Result<Self, ReplayError> {
        Self::with_header(sink, LogHeader::new(initial_seed, program_digest))
    }

    /// Initializes a new `BZRL01` stream with an explicit [`LogHeader`].
    pub fn with_header(mut sink: S, header: LogHeader) -> Result<Self, ReplayError> {
        if header.version != LOG_VERSION {
            return Err(ReplayError::UnsupportedVersion { found: header.version });
        }
        if (header.flags & !KNOWN_HEADER_FLAGS) != 0 {
            return Err(ReplayError::UnknownHeaderFlags { flags: header.flags });
        }
        let raw_header = header.to_bytes();
        let header_digest = compute_header_digest(&raw_header);
        let validated = LogHeader { header_digest, ..header };
        sink.write_all(&raw_header)?;
        Ok(Self {
            sink,
            header: validated,
            next_seq: 0,
            chain_hash: header_digest,
            bytes_written: HEADER_LEN,
            counts: EventKindCounts::default(),
            state: RecorderState::Open,
        })
    }

    /// Returns the encoded body length and the end offset of the complete frame.
    pub(crate) fn checked_body_len(&self, event: &BoundaryEvent<'_>) -> Result<(usize, usize), ReplayError> {
        self.require_open()?;
        let body_len = event.encoded_body_len().ok_or(ReplayError::PayloadTooLarge { body_len: usize::MAX })?;
        if body_len == 0 || body_len > MAX_EVENT_BODY_LEN {
            return Err(ReplayError::PayloadTooLarge { body_len });
        }
        let end = self.end_after(RECORD_OVERHEAD + body_len)?;
        Ok((body_len, end))
    }

    /// Appends one [`BoundaryEvent`] to the stream, advancing the BLAKE3 chain hash and returning
    /// its assigned monotonic [`EventSeq`].
    pub fn record(&mut self, event: &BoundaryEvent<'_>) -> Result<EventSeq, ReplayError> {
        let (body_len, end) = self.checked_body_len(event)?;
        let body_len_u32 = u32::try_from(body_len).map_err(|_| ReplayError::PayloadTooLarge { body_len })?;
        let seq = EventSeq(self.next_seq);
        let next_seq = self.next_seq.checked_add(1).ok_or(ReplayError::SequenceOverflow)?;

        let mut hasher = Hasher::new_derive_key(DOMAIN_EVENT_CHAIN);
        hasher.update(&self.chain_hash);
        hasher.update(&seq.0.to_le_bytes());
        hasher.update(&body_len_u32.to_le_bytes());

        // A failed or unwinding sink may have already emitted a frame prefix.
        self.state = RecorderState::Poisoned;
        self.sink.write_all(&body_len_u32.to_le_bytes())?;
        self.sink.write_all(&seq.0.to_le_bytes())?;
        write_and_hash_body(&mut self.sink, &mut hasher, event)?;
        let new_chain_hash = hasher.finalize();
        self.sink.write_all(&new_chain_hash)?;

        self.chain_hash = new_chain_hash;
        self.next_seq = next_seq;
        self.bytes_written = end;
        self.counts.record(event);
        self.state = RecorderState::Open;
        Ok(seq)
    }

    /// Appends an unsigned `BZRSIG01` BLAKE3-sealed trailer and locks the stream against further writes.
    ///
    /// Refuses with [`ReplayError::UnexpectedSigner`] if the header declared [`FLAG_SIGNED`].
    pub fn seal(&mut self) -> Result<BundleTrailer, ReplayError> {
        self.require_open()?;
        if (self.header.flags & FLAG_SIGNED) != 0 {
            return Err(ReplayError::UnexpectedSigner);
        }
        self.write_trailer(None)
    }

    /// Appends an Ed25519-signed `BZRSIG01` trailer using `signer`, self-verifying the signature
    /// via `blaze-ed25519` before sealing so corrupted or malformed signatures never leave the recorder.
    pub fn seal_signed<K: BundleSigner>(&mut self, signer: &K) -> Result<BundleTrailer, ReplayError> {
        self.require_open()?;
        let msg = bundle_signing_message(&self.header.header_digest, &self.chain_hash, self.next_seq);
        let sig = BundleSignature { public_key: signer.public_key(), signature: signer.sign(&msg) };
        verify_bundle_signature(&self.header.header_digest, &self.chain_hash, self.next_seq, &sig)?;
        self.write_trailer(Some(sig))
    }

    fn write_trailer(&mut self, signature: Option<BundleSignature>) -> Result<BundleTrailer, ReplayError> {
        let trailer_digest =
            compute_trailer_digest(&self.header.header_digest, self.next_seq, &self.chain_hash, signature.as_ref());

        let len = match signature {
            None => TRAILER_UNSIGNED_LEN,
            Some(_) => TRAILER_SIGNED_LEN,
        };
        let end = self.end_after(len)?;
        self.state = RecorderState::Poisoned;
        self.sink.write_all(&TRAILER_SENTINEL.to_le_bytes())?;
        self.sink.write_all(&TRAILER_MAGIC)?;
        self.sink.write_all(&self.next_seq.to_le_bytes())?;
        self.sink.write_all(&self.chain_hash)?;
        match signature {
            None => self.sink.write_all(&[0u8])?,
            Some(sig) => {
                self.sink.write_all(&[1u8])?;
                self.sink.write_all(&sig.public_key)?;
                self.sink.write_all(&sig.signature)?;
            }
        }
        self.sink.write_all(&trailer_digest)?;
        self.bytes_written = end;
        self.state = RecorderState::Sealed;
        Ok(BundleTrailer {
            event_count: self.next_seq,
            final_chain_hash: self.chain_hash,
            signature,
            trailer_digest,
        })
    }

    /// Returns the `BZRL01` header written at stream start.
    #[inline]
    #[must_use]
    pub const fn header(&self) -> &LogHeader {
        &self.header
    }

    /// Total number of boundary events recorded so far.
    #[inline]
    #[must_use]
    pub const fn event_count(&self) -> u64 {
        self.next_seq
    }

    /// Current BLAKE3 chain head digest.
    #[inline]
    #[must_use]
    pub const fn chain_hash(&self) -> [u8; 32] {
        self.chain_hash
    }

    /// Encoded bytes committed through the last successful write of a header, event or trailer.
    /// A poisoned sink may also contain a partial frame beyond this prefix.
    #[inline]
    #[must_use]
    pub const fn bytes_written(&self) -> usize {
        self.bytes_written
    }

    /// Per-variant event counts recorded so far.
    #[inline]
    #[must_use]
    pub const fn counts(&self) -> EventKindCounts {
        self.counts
    }

    /// True if [`seal`](Self::seal) or [`seal_signed`](Self::seal_signed) succeeded.
    #[inline]
    #[must_use]
    pub const fn is_sealed(&self) -> bool {
        match self.state {
            RecorderState::Open | RecorderState::Poisoned => false,
            RecorderState::Sealed => true,
        }
    }

    /// Shared reference to the underlying sink.
    #[inline]
    #[must_use]
    pub const fn sink(&self) -> &S {
        &self.sink
    }

    /// Unwraps and returns the underlying sink.
    #[inline]
    #[must_use]
    pub fn into_sink(self) -> S {
        self.sink
    }
}

/// Rule-74 private-field proof token returned by [`ReplayReader::verify_all`].
///
/// Guarantees that the entire `BZRL01` header, every event record's length/UTF-8/monotonicity,
/// the complete BLAKE3 chain hash, and any `BZRSIG01` trailer + Ed25519 signature were verified
/// once over immutable bytes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VerifiedLog<'a> {
    bytes: &'a [u8],
    header: LogHeader,
    event_count: u64,
    final_chain_hash: [u8; 32],
    counts: EventKindCounts,
    events_end_offset: usize,
    trailer: Option<BundleTrailer>,
}

impl<'a> VerifiedLog<'a> {
    /// Raw verified `BZRL01` bytes.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &'a [u8] {
        self.bytes
    }

    /// Decoded `BZRL01` header.
    #[inline]
    #[must_use]
    pub const fn header(&self) -> &LogHeader {
        &self.header
    }

    /// Total verified event count in this trace.
    #[inline]
    #[must_use]
    pub const fn event_count(&self) -> u64 {
        self.event_count
    }

    /// Final BLAKE3 chain hash over all events (equals `header.header_digest` when empty).
    #[inline]
    #[must_use]
    pub const fn final_chain_hash(&self) -> [u8; 32] {
        self.final_chain_hash
    }

    /// Per-variant event counts across the entire verified log.
    #[inline]
    #[must_use]
    pub const fn counts(&self) -> EventKindCounts {
        self.counts
    }

    /// Byte offset where the event stream ends (either `bytes.len()` or start of `BZRSIG01` trailer).
    #[inline]
    #[must_use]
    pub const fn events_end_offset(&self) -> usize {
        self.events_end_offset
    }

    /// Optional verified `BZRSIG01` trailer if this log was sealed as a portable crash bundle.
    #[inline]
    #[must_use]
    pub const fn trailer(&self) -> Option<&BundleTrailer> {
        self.trailer.as_ref()
    }

    /// Confirms this verified log carries a valid Ed25519 signature from `expected_pubkey`.
    pub fn verify_with_key(&self, expected_pubkey: &[u8; 32]) -> Result<(), ReplayError> {
        let Some(trailer) = &self.trailer else {
            return Err(ReplayError::UnexpectedSigner);
        };
        let Some(sig) = &trailer.signature else {
            return Err(ReplayError::UnexpectedSigner);
        };
        if &sig.public_key != expected_pubkey {
            return Err(ReplayError::UnexpectedSigner);
        }
        verify_bundle_signature(&self.header.header_digest, &self.final_chain_hash, self.event_count, sig)
    }

    /// Opens a fresh zero-copy [`ReplayReader`] starting at event `#0`.
    #[inline]
    #[must_use]
    pub const fn reader(&self) -> ReplayReader<'a> {
        ReplayReader {
            bytes: self.bytes,
            header: self.header,
            offset: HEADER_LEN,
            expected_seq: 0,
            chain_hash: self.header.header_digest,
            trailer: None,
            finished: false,
        }
    }

    /// Validates an external checkpoint by walking verified frame lengths up to its offset.
    /// Neither payload bytes nor their hashes are rescanned. Both endpoints take constant time.
    pub fn reader_at(
        &self,
        offset: usize,
        expected_seq: u64,
        chain_hash: [u8; 32],
    ) -> Result<ReplayReader<'a>, ReplayError> {
        let reader = self.reader_at_checkpoint(offset, expected_seq, chain_hash)?;
        if offset != self.events_end_offset {
            // Arbitrary payload bytes can imitate both a preceding hash and a record header.
            // Only a walk from a known boundary establishes that this is a real frame.
            let invalid = ReplayError::InvalidCheckpointOffset { offset, log_len: self.bytes.len() };
            let mut cursor = HEADER_LEN;
            while cursor < offset {
                let len = usize::try_from(read_u32_le(self.bytes, cursor)?).map_err(|_| invalid)?;
                cursor = cursor.checked_add(RECORD_OVERHEAD)
                    .and_then(|start| start.checked_add(len))
                    .ok_or(invalid)?;
            }
            if cursor != offset {
                return Err(invalid);
            }
        }
        Ok(reader)
    }

    /// Constant-time restore for checkpoints captured by the engine from this verified log.
    /// External callers must establish frame alignment through [`Self::reader_at`].
    pub(crate) fn reader_at_checkpoint(
        &self,
        offset: usize,
        expected_seq: u64,
        chain_hash: [u8; 32],
    ) -> Result<ReplayReader<'a>, ReplayError> {
        if offset == HEADER_LEN {
            if expected_seq != 0 || chain_hash != self.header.header_digest {
                return Err(ReplayError::InvalidCheckpointOffset { offset, log_len: self.bytes.len() });
            }
            return Ok(self.reader());
        }
        if offset == self.events_end_offset {
            if expected_seq != self.event_count || chain_hash != self.final_chain_hash {
                return Err(ReplayError::InvalidCheckpointOffset { offset, log_len: self.bytes.len() });
            }
            return Ok(ReplayReader {
                bytes: self.bytes,
                header: self.header,
                offset,
                expected_seq,
                chain_hash,
                trailer: None,
                finished: false,
            });
        }
        // Interior checkpoint: verify O(1) against the preceding record's trailing chain hash
        // and the next record's exact sequence header.
        let min_interior = HEADER_LEN.saturating_add(RECORD_OVERHEAD);
        if offset < min_interior
            || offset.saturating_add(12) > self.events_end_offset
            || expected_seq == 0
            || expected_seq >= self.event_count
        {
            return Err(ReplayError::InvalidCheckpointOffset { offset, log_len: self.bytes.len() });
        }
        let prev_hash = read_array_32(self.bytes, offset - 32)?;
        let next_record_seq = read_u64_le(self.bytes, offset + 4)?;
        if prev_hash != chain_hash || next_record_seq != expected_seq {
            return Err(ReplayError::InvalidCheckpointOffset { offset, log_len: self.bytes.len() });
        }
        Ok(ReplayReader {
            bytes: self.bytes,
            header: self.header,
            offset,
            expected_seq,
            chain_hash,
            trailer: None,
            finished: false,
        })
    }
}

/// Zero-copy streaming decoder and integrity verifier for `BZRL01` boundary event logs.
#[derive(Clone, Debug)]
pub struct ReplayReader<'a> {
    bytes: &'a [u8],
    header: LogHeader,
    offset: usize,
    expected_seq: u64,
    chain_hash: [u8; 32],
    trailer: Option<BundleTrailer>,
    finished: bool,
}

impl<'a> ReplayReader<'a> {
    /// Opens a `BZRL01` byte slice and validates its 56-byte header.
    pub fn new(bytes: &'a [u8]) -> Result<Self, ReplayError> {
        let header = LogHeader::decode(bytes)?;
        Ok(Self {
            bytes,
            header,
            offset: HEADER_LEN,
            expected_seq: 0,
            chain_hash: header.header_digest,
            trailer: None,
            finished: false,
        })
    }

    /// Verifies the entire `BZRL01` byte slice from header to EOF (including BLAKE3 chain hash
    /// and any `BZRSIG01` trailer + Ed25519 signature) and returns a [`VerifiedLog`] proof token.
    pub fn verify_all(bytes: &'a [u8]) -> Result<VerifiedLog<'a>, ReplayError> {
        let mut reader = Self::new(bytes)?;
        let mut counts = EventKindCounts::default();
        let mut events_end_offset = HEADER_LEN;
        while let Some(rec) = reader.next_event()? {
            counts.record(&rec.event);
            events_end_offset = rec.next_offset;
        }
        Ok(VerifiedLog {
            bytes,
            header: reader.header,
            event_count: reader.expected_seq,
            final_chain_hash: reader.chain_hash,
            counts,
            events_end_offset,
            trailer: reader.trailer,
        })
    }

    /// Decodes and verifies the next boundary event without allocating or copying payload bytes.
    ///
    /// Returns `Ok(None)` cleanly at end-of-stream (verifying any `BZRSIG01` trailer + Ed25519
    /// signature encountered at EOF).
    pub fn next_event(&mut self) -> Result<Option<RecordedEvent<'a>>, ReplayError> {
        if self.finished {
            return Ok(None);
        }
        if self.offset == self.bytes.len() {
            if (self.header.flags & FLAG_SIGNED) != 0 {
                return Err(ReplayError::UnexpectedSigner);
            }
            self.finished = true;
            return Ok(None);
        }
        let record_offset = self.offset;
        let remaining = self.bytes.len().saturating_sub(record_offset);
        if remaining < 4 {
            return Err(ReplayError::TruncatedRecord {
                seq: EventSeq(self.expected_seq),
                needed: 4,
                available: remaining,
            });
        }

        let first_u32 = read_u32_le(self.bytes, record_offset)?;
        if first_u32 == TRAILER_SENTINEL {
            let trailer = self.decode_and_verify_trailer(record_offset)?;
            self.trailer = Some(trailer);
            self.finished = true;
            return Ok(None);
        }

        if first_u32 == 0 || first_u32 > MAX_EVENT_BODY_LEN_U32 {
            return Err(ReplayError::InvalidBodyLength { offset: record_offset, body_len: first_u32 });
        }
        let body_len = usize::try_from(first_u32)
            .map_err(|_| ReplayError::InvalidBodyLength { offset: record_offset, body_len: first_u32 })?;
        let record_len = RECORD_OVERHEAD
            .checked_add(body_len)
            .ok_or(ReplayError::InvalidBodyLength { offset: record_offset, body_len: first_u32 })?;
        if remaining < record_len {
            return Err(ReplayError::TruncatedRecord {
                seq: EventSeq(self.expected_seq),
                needed: record_len,
                available: remaining,
            });
        }

        let seq_raw = read_u64_le(self.bytes, record_offset + 4)?;
        let found_seq = EventSeq(seq_raw);
        let expected_seq = EventSeq(self.expected_seq);
        if found_seq != expected_seq {
            return Err(ReplayError::SequenceMismatch { expected: expected_seq, found: found_seq });
        }

        let body_start = record_offset + 12;
        let body_end = body_start + body_len;
        let body = &self.bytes[body_start..body_end];
        let stored_chain_hash = read_array_32(self.bytes, body_end)?;

        let mut hasher = Hasher::new_derive_key(DOMAIN_EVENT_CHAIN);
        hasher.update(&self.chain_hash);
        hasher.update(&seq_raw.to_le_bytes());
        hasher.update(&first_u32.to_le_bytes());
        hasher.update(body);
        let computed_chain_hash = hasher.finalize();
        if computed_chain_hash != stored_chain_hash {
            return Err(ReplayError::ChainHashMismatch { seq: expected_seq });
        }

        let event = decode_event_body(expected_seq, body)?;
        let next_seq = self.expected_seq.checked_add(1).ok_or(ReplayError::SequenceOverflow)?;
        let next_offset = body_end + 32;
        self.offset = next_offset;
        self.expected_seq = next_seq;
        self.chain_hash = computed_chain_hash;

        Ok(Some(RecordedEvent {
            seq: expected_seq,
            event,
            chain_hash: computed_chain_hash,
            record_offset,
            next_offset,
        }))
    }

    fn decode_and_verify_trailer(&mut self, offset: usize) -> Result<BundleTrailer, ReplayError> {
        let remaining = self.bytes.len().saturating_sub(offset);
        if remaining < TRAILER_UNSIGNED_LEN {
            return Err(ReplayError::MalformedTrailer { offset });
        }
        if self.bytes[offset + 4..offset + 12] != TRAILER_MAGIC {
            return Err(ReplayError::MalformedTrailer { offset });
        }
        let declared_events = read_u64_le(self.bytes, offset + 12)?;
        let declared_chain_hash = read_array_32(self.bytes, offset + 20)?;
        let has_sig = self.bytes[offset + 52];

        let (signature, trailer_len, digest_offset) = match has_sig {
            0 => (None, TRAILER_UNSIGNED_LEN, offset + 53),
            1 => {
                if remaining < TRAILER_SIGNED_LEN {
                    return Err(ReplayError::MalformedTrailer { offset });
                }
                let public_key = read_array_32(self.bytes, offset + 53)?;
                let signature = read_array_64(self.bytes, offset + 85)?;
                (Some(BundleSignature { public_key, signature }), TRAILER_SIGNED_LEN, offset + 149)
            }
            _ => return Err(ReplayError::MalformedTrailer { offset }),
        };

        if remaining > trailer_len {
            return Err(ReplayError::TrailingBytes { extra: remaining - trailer_len });
        }

        let stored_digest = read_array_32(self.bytes, digest_offset)?;
        let expected_digest = compute_trailer_digest(
            &self.header.header_digest,
            declared_events,
            &declared_chain_hash,
            signature.as_ref(),
        );
        if stored_digest != expected_digest {
            return Err(ReplayError::TrailerDigestMismatch);
        }

        if declared_events != self.expected_seq || declared_chain_hash != self.chain_hash {
            return Err(ReplayError::TrailerMismatch {
                expected_events: self.expected_seq,
                found_events: declared_events,
            });
        }

        match &signature {
            Some(sig) => {
                verify_bundle_signature(&self.header.header_digest, &declared_chain_hash, declared_events, sig)?;
            }
            None if (self.header.flags & FLAG_SIGNED) != 0 => {
                return Err(ReplayError::UnexpectedSigner);
            }
            None => {}
        }

        self.offset = offset + trailer_len;
        Ok(BundleTrailer {
            event_count: declared_events,
            final_chain_hash: declared_chain_hash,
            signature,
            trailer_digest: stored_digest,
        })
    }

    /// Returns the decoded `BZRL01` header.
    #[inline]
    #[must_use]
    pub const fn header(&self) -> &LogHeader {
        &self.header
    }

    /// Current byte offset in the underlying `BZRL01` buffer.
    #[inline]
    #[must_use]
    pub const fn offset(&self) -> usize {
        self.offset
    }

    /// Next expected sequence number (equals number of events read so far).
    #[inline]
    #[must_use]
    pub const fn next_seq(&self) -> EventSeq {
        EventSeq(self.expected_seq)
    }

    /// Current BLAKE3 chain hash.
    #[inline]
    #[must_use]
    pub const fn chain_hash(&self) -> [u8; 32] {
        self.chain_hash
    }

    /// Verified trailer if EOF with a `BZRSIG01` trailer has been reached.
    #[inline]
    #[must_use]
    pub const fn trailer(&self) -> Option<&BundleTrailer> {
        self.trailer.as_ref()
    }
}

fn encode_header_bytes(
    version: u16,
    flags: u16,
    initial_seed: u64,
    program_digest: &[u8; 32],
) -> [u8; HEADER_LEN] {
    let mut out = [0u8; HEADER_LEN];
    out[0..8].copy_from_slice(&LOG_MAGIC);
    out[8..10].copy_from_slice(&version.to_le_bytes());
    out[10..12].copy_from_slice(&flags.to_le_bytes());
    out[12..16].copy_from_slice(&0u32.to_le_bytes());
    out[16..24].copy_from_slice(&initial_seed.to_le_bytes());
    out[24..56].copy_from_slice(program_digest);
    out
}

fn compute_header_digest(raw_header: &[u8]) -> [u8; 32] {
    blaze_blake3::derive_key(DOMAIN_HEADER, raw_header)
}

fn compute_trailer_digest(
    header_digest: &[u8; 32],
    event_count: u64,
    final_chain_hash: &[u8; 32],
    signature: Option<&BundleSignature>,
) -> [u8; 32] {
    let mut h = Hasher::new_derive_key(DOMAIN_TRAILER);
    h.update(header_digest);
    h.update(&TRAILER_MAGIC);
    h.update(&event_count.to_le_bytes());
    h.update(final_chain_hash);
    match signature {
        None => {
            h.update(&[0u8]);
        }
        Some(sig) => {
            h.update(&[1u8]);
            h.update(&sig.public_key);
            h.update(&sig.signature);
        }
    }
    h.finalize()
}

fn emit_and_hash<S: LogSink>(sink: &mut S, hasher: &mut Hasher, bytes: &[u8]) -> Result<(), ReplayError> {
    hasher.update(bytes);
    sink.write_all(bytes)
}

fn write_and_hash_body<S: LogSink>(
    sink: &mut S,
    hasher: &mut Hasher,
    event: &BoundaryEvent<'_>,
) -> Result<(), ReplayError> {
    emit_and_hash(sink, hasher, &[event.kind_tag()])?;
    match event {
        BoundaryEvent::ClockTick { mono_ns } => {
            emit_and_hash(sink, hasher, &mono_ns.to_le_bytes())?;
        }
        BoundaryEvent::RngDraw { bytes } | BoundaryEvent::UserInput { bytes } => {
            let len = u32::try_from(bytes.len()).map_err(|_| ReplayError::PayloadTooLarge { body_len: bytes.len() })?;
            emit_and_hash(sink, hasher, &len.to_le_bytes())?;
            emit_and_hash(sink, hasher, bytes)?;
        }
        BoundaryEvent::NetRecv { conn_id: id, payload }
        | BoundaryEvent::ActorIngress { dst: id, payload } => {
            let len =
                u32::try_from(payload.len()).map_err(|_| ReplayError::PayloadTooLarge { body_len: payload.len() })?;
            emit_and_hash(sink, hasher, &id.to_le_bytes())?;
            emit_and_hash(sink, hasher, &len.to_le_bytes())?;
            emit_and_hash(sink, hasher, payload)?;
        }
        BoundaryEvent::SyscallReturn { nr, ret, out_bytes } => {
            let len = u32::try_from(out_bytes.len())
                .map_err(|_| ReplayError::PayloadTooLarge { body_len: out_bytes.len() })?;
            emit_and_hash(sink, hasher, &nr.to_le_bytes())?;
            emit_and_hash(sink, hasher, &ret.to_le_bytes())?;
            emit_and_hash(sink, hasher, &len.to_le_bytes())?;
            emit_and_hash(sink, hasher, out_bytes)?;
        }
        BoundaryEvent::FsRead { path_hash, bytes } => {
            let len = u32::try_from(bytes.len()).map_err(|_| ReplayError::PayloadTooLarge { body_len: bytes.len() })?;
            emit_and_hash(sink, hasher, path_hash)?;
            emit_and_hash(sink, hasher, &len.to_le_bytes())?;
            emit_and_hash(sink, hasher, bytes)?;
        }
        BoundaryEvent::PanicMarker { site_hash, msg } => {
            let msg_bytes = msg.as_bytes();
            let len = u32::try_from(msg_bytes.len())
                .map_err(|_| ReplayError::PayloadTooLarge { body_len: msg_bytes.len() })?;
            emit_and_hash(sink, hasher, site_hash)?;
            emit_and_hash(sink, hasher, &len.to_le_bytes())?;
            emit_and_hash(sink, hasher, msg_bytes)?;
        }
    }
    Ok(())
}

fn decode_event_body(seq: EventSeq, body: &[u8]) -> Result<BoundaryEvent<'_>, ReplayError> {
    let Some((&tag, rest)) = body.split_first() else {
        return Err(ReplayError::MalformedEventBody { seq, tag: 0xFF });
    };
    match tag {
        TAG_CLOCK_TICK => {
            if rest.len() != 8 {
                return Err(ReplayError::MalformedEventBody { seq, tag });
            }
            let mono_ns = read_u64_le(rest, 0)?;
            Ok(BoundaryEvent::ClockTick { mono_ns })
        }
        TAG_RNG_DRAW => {
            let bytes = decode_len_prefixed(seq, tag, rest, 0)?;
            Ok(BoundaryEvent::RngDraw { bytes })
        }
        TAG_NET_RECV => {
            if rest.len() < 12 {
                return Err(ReplayError::MalformedEventBody { seq, tag });
            }
            let conn_id = read_u64_le(rest, 0)?;
            let payload = decode_len_prefixed(seq, tag, rest, 8)?;
            Ok(BoundaryEvent::NetRecv { conn_id, payload })
        }
        TAG_ACTOR_INGRESS => {
            if rest.len() < 12 {
                return Err(ReplayError::MalformedEventBody { seq, tag });
            }
            let dst = read_u64_le(rest, 0)?;
            let payload = decode_len_prefixed(seq, tag, rest, 8)?;
            Ok(BoundaryEvent::ActorIngress { dst, payload })
        }
        TAG_SYSCALL_RETURN => {
            if rest.len() < 16 {
                return Err(ReplayError::MalformedEventBody { seq, tag });
            }
            let nr = read_u32_le(rest, 0)?;
            let ret = read_i64_le(rest, 4)?;
            let out_bytes = decode_len_prefixed(seq, tag, rest, 12)?;
            Ok(BoundaryEvent::SyscallReturn { nr, ret, out_bytes })
        }
        TAG_FS_READ => {
            if rest.len() < 36 {
                return Err(ReplayError::MalformedEventBody { seq, tag });
            }
            let path_hash = read_array_32(rest, 0)?;
            let bytes = decode_len_prefixed(seq, tag, rest, 32)?;
            Ok(BoundaryEvent::FsRead { path_hash, bytes })
        }
        TAG_USER_INPUT => {
            let bytes = decode_len_prefixed(seq, tag, rest, 0)?;
            Ok(BoundaryEvent::UserInput { bytes })
        }
        TAG_PANIC_MARKER => {
            if rest.len() < 36 {
                return Err(ReplayError::MalformedEventBody { seq, tag });
            }
            let site_hash = read_array_32(rest, 0)?;
            let raw = decode_len_prefixed(seq, tag, rest, 32)?;
            let msg = core::str::from_utf8(raw).map_err(|_| ReplayError::InvalidUtf8 { seq })?;
            Ok(BoundaryEvent::PanicMarker { site_hash, msg })
        }
        _ => Err(ReplayError::UnknownEventTag { seq, tag }),
    }
}

fn decode_len_prefixed(
    seq: EventSeq,
    tag: u8,
    buf: &[u8],
    offset: usize,
) -> Result<&[u8], ReplayError> {
    let Some(len_end) = offset.checked_add(4) else {
        return Err(ReplayError::MalformedEventBody { seq, tag });
    };
    if buf.len() < len_end {
        return Err(ReplayError::MalformedEventBody { seq, tag });
    }
    let len_u32 = read_u32_le(buf, offset)?;
    let len = usize::try_from(len_u32).map_err(|_| ReplayError::MalformedEventBody { seq, tag })?;
    let Some(payload_end) = len_end.checked_add(len) else {
        return Err(ReplayError::MalformedEventBody { seq, tag });
    };
    if payload_end != buf.len() {
        return Err(ReplayError::MalformedEventBody { seq, tag });
    }
    Ok(&buf[len_end..payload_end])
}

fn read_u16_le(bytes: &[u8], offset: usize) -> Result<u16, ReplayError> {
    let slice = bytes
        .get(offset..offset.saturating_add(2))
        .ok_or(ReplayError::TruncatedHeader { available: bytes.len() })?;
    let arr: [u8; 2] = slice.try_into().map_err(|_| ReplayError::TruncatedHeader { available: bytes.len() })?;
    Ok(u16::from_le_bytes(arr))
}

fn read_u32_le(bytes: &[u8], offset: usize) -> Result<u32, ReplayError> {
    let slice = bytes
        .get(offset..offset.saturating_add(4))
        .ok_or(ReplayError::TruncatedHeader { available: bytes.len() })?;
    let arr: [u8; 4] = slice.try_into().map_err(|_| ReplayError::TruncatedHeader { available: bytes.len() })?;
    Ok(u32::from_le_bytes(arr))
}

fn read_u64_le(bytes: &[u8], offset: usize) -> Result<u64, ReplayError> {
    let slice = bytes
        .get(offset..offset.saturating_add(8))
        .ok_or(ReplayError::TruncatedHeader { available: bytes.len() })?;
    let arr: [u8; 8] = slice.try_into().map_err(|_| ReplayError::TruncatedHeader { available: bytes.len() })?;
    Ok(u64::from_le_bytes(arr))
}

fn read_i64_le(bytes: &[u8], offset: usize) -> Result<i64, ReplayError> {
    let slice = bytes
        .get(offset..offset.saturating_add(8))
        .ok_or(ReplayError::TruncatedHeader { available: bytes.len() })?;
    let arr: [u8; 8] = slice.try_into().map_err(|_| ReplayError::TruncatedHeader { available: bytes.len() })?;
    Ok(i64::from_le_bytes(arr))
}

fn read_array_32(bytes: &[u8], offset: usize) -> Result<[u8; 32], ReplayError> {
    let slice = bytes
        .get(offset..offset.saturating_add(32))
        .ok_or(ReplayError::TruncatedHeader { available: bytes.len() })?;
    slice.try_into().map_err(|_| ReplayError::TruncatedHeader { available: bytes.len() })
}

fn read_array_64(bytes: &[u8], offset: usize) -> Result<[u8; 64], ReplayError> {
    let slice = bytes
        .get(offset..offset.saturating_add(64))
        .ok_or(ReplayError::TruncatedHeader { available: bytes.len() })?;
    slice.try_into().map_err(|_| ReplayError::TruncatedHeader { available: bytes.len() })
}
