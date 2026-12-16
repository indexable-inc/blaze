//! Zero-copy `IXTP01` / `BZP2P1` UDP wire framing strictly under the 1200-byte MTU.
//!
//! Every frame carries a 16-byte canonical header (`IXTP01` transport magic, wire version,
//! frame kind, flags, payload length, and session ID) followed by its fixed little-endian body
//! and borrowed payload slice. Maximum encoded packet size is [`MAX_UDP_PACKET_BYTES`] (1192 B,
//! strictly below 1200 B so IPv4/IPv6 + UDP never fragments across Ethernet, VLANs, or WireGuard).

#![blaze::sans_io]

use core::fmt;

use crate::bloom::{
    BLOOM_FRAGMENT_MAX_BYTES, BLOOM_MAX_BYTES, BLOOM_MAX_HASH_K, BLOOM_MIN_BYTES,
    BLOOM_MIN_HASH_K, MAX_BLOOM_FRAGMENTS,
};
use crate::fec::{MAX_STRIPE_DATA_SLICES, PARITY_SLICE_COUNT};
use crate::trust::MAX_NAMESPACE_LEN;

/// Outer 6-byte transport magic for Blaze's `IXTP01` UDP transport.
pub const IXTP_MAGIC: [u8; 6] = *b"IXTP01";

/// 6-byte subprotocol identifier for Blaze's P2P content-addressed artifact cache.
pub const BZP2P_MAGIC: [u8; 6] = *b"BZP2P1";

/// Wire protocol version.
pub const WIRE_VERSION: u8 = 1;

/// Fixed 16-byte common wire header length.
pub const FRAME_HEADER_LEN: usize = 16;

/// Hard maximum UDP datagram size in bytes (strictly `< 1200` to prevent IP fragmentation).
pub const MAX_UDP_PACKET_BYTES: usize = 1192;

/// Maximum payload length following the 16-byte common header.
pub const MAX_FRAME_PAYLOAD_BYTES: usize = MAX_UDP_PACKET_BYTES - FRAME_HEADER_LEN;

/// Maximum payload bytes carried in a single [`DataSliceFrame`] or [`ParitySliceFrame`].
pub const MAX_SLICE_DATA_BYTES: usize = 1024;

/// Maximum 32-byte `CodeRecord` digests packed into a single [`RecordWantBatchFrame`].
pub const MAX_WANT_BATCH_KEYS: usize = 32;

// Compile-time proofs that every worst-case frame stays strictly below 1200-byte MTU.
const _: () = assert!(MAX_UDP_PACKET_BYTES < 1200);
const _: () = assert!(FRAME_HEADER_LEN + 62 <= MAX_UDP_PACKET_BYTES); // PeerAnnounce
const _: () = assert!(FRAME_HEADER_LEN + 66 + BLOOM_FRAGMENT_MAX_BYTES <= MAX_UDP_PACKET_BYTES); // RecordHaveBloom
const _: () = assert!(FRAME_HEADER_LEN + 20 + MAX_WANT_BATCH_KEYS * 32 <= MAX_UDP_PACKET_BYTES); // RecordWantBatch
const _: () = assert!(FRAME_HEADER_LEN + 146 + MAX_NAMESPACE_LEN <= MAX_UDP_PACKET_BYTES); // RecordStatement
const _: () = assert!(FRAME_HEADER_LEN + 54 + MAX_SLICE_DATA_BYTES <= MAX_UDP_PACKET_BYTES); // DataSlice
const _: () = assert!(FRAME_HEADER_LEN + 50 + MAX_SLICE_DATA_BYTES <= MAX_UDP_PACKET_BYTES); // ParitySlice
const _: () = assert!(FRAME_HEADER_LEN + 44 <= MAX_UDP_PACKET_BYTES); // CancelTransfer
const _: () = assert!(FRAME_HEADER_LEN + 64 <= MAX_UDP_PACKET_BYTES); // AckNack

/// Discriminator byte for `IXTP01` / `BZP2P1` frames.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum FrameKind {
    PeerAnnounce = 1,
    RecordHaveBloom = 2,
    RecordWantBatch = 3,
    RecordStatement = 4,
    DataSlice = 5,
    ParitySlice = 6,
    CancelTransfer = 7,
    AckNack = 8,
}

impl FrameKind {
    const fn to_u8(self) -> u8 {
        match self {
            FrameKind::PeerAnnounce => 1,
            FrameKind::RecordHaveBloom => 2,
            FrameKind::RecordWantBatch => 3,
            FrameKind::RecordStatement => 4,
            FrameKind::DataSlice => 5,
            FrameKind::ParitySlice => 6,
            FrameKind::CancelTransfer => 7,
            FrameKind::AckNack => 8,
        }
    }

    fn from_u8(raw: u8) -> Result<Self, WireError> {
        match raw {
            1 => Ok(FrameKind::PeerAnnounce),
            2 => Ok(FrameKind::RecordHaveBloom),
            3 => Ok(FrameKind::RecordWantBatch),
            4 => Ok(FrameKind::RecordStatement),
            5 => Ok(FrameKind::DataSlice),
            6 => Ok(FrameKind::ParitySlice),
            7 => Ok(FrameKind::CancelTransfer),
            8 => Ok(FrameKind::AckNack),
            other => Err(WireError::UnknownFrameKind(other)),
        }
    }
}

/// Reason code carried in [`CancelTransferFrame`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum CancelReason {
    /// A faster racing peer completed and cryptographically verified the artifact first.
    CompletedByFasterPeer = 0,
    /// Peer violated cryptographic trust boundary (forged/tampered/cross-namespace/over-limit).
    UntrustedRejected = 1,
    /// Local caller no longer needs the artifact.
    CallerCancelled = 2,
    /// Transfer timed out.
    TimedOut = 3,
}

impl CancelReason {
    const fn to_u8(self) -> u8 {
        match self {
            CancelReason::CompletedByFasterPeer => 0,
            CancelReason::UntrustedRejected => 1,
            CancelReason::CallerCancelled => 2,
            CancelReason::TimedOut => 3,
        }
    }

    fn from_u8(raw: u8) -> Result<Self, WireError> {
        match raw {
            0 => Ok(CancelReason::CompletedByFasterPeer),
            1 => Ok(CancelReason::UntrustedRejected),
            2 => Ok(CancelReason::CallerCancelled),
            3 => Ok(CancelReason::TimedOut),
            other => Err(WireError::InvalidFieldValue { field: "cancel_reason", value: u64::from(other) }),
        }
    }
}

/// Status byte carried in [`AckNackFrame`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum AckStatus {
    /// Transfer verified and complete.
    Complete = 0,
    /// Missing more slices than FEC parity could recover; peer should retransmit unmasked indices.
    NeedRetransmit = 1,
    /// Receiver is backpressured; sender should pace down.
    BusyBackoff = 2,
    /// Transfer rejected.
    Rejected = 3,
}

impl AckStatus {
    const fn to_u8(self) -> u8 {
        match self {
            AckStatus::Complete => 0,
            AckStatus::NeedRetransmit => 1,
            AckStatus::BusyBackoff => 2,
            AckStatus::Rejected => 3,
        }
    }

    fn from_u8(raw: u8) -> Result<Self, WireError> {
        match raw {
            0 => Ok(AckStatus::Complete),
            1 => Ok(AckStatus::NeedRetransmit),
            2 => Ok(AckStatus::BusyBackoff),
            3 => Ok(AckStatus::Rejected),
            other => Err(WireError::InvalidFieldValue { field: "ack_status", value: u64::from(other) }),
        }
    }
}

/// Typed wire framing errors (never panics on hostile or truncated UDP datagrams).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum WireError {
    /// Datagram exceeded [`MAX_UDP_PACKET_BYTES`] (1192 B).
    PacketExceedsMtu { actual: usize, max: usize },
    /// Output buffer passed to [`encode_frame`] was too small.
    BufferTooSmall { needed: usize, provided: usize },
    /// Packet ended before the expected header or field bytes.
    Truncated,
    /// Packet contained unparsed trailing bytes past `FRAME_HEADER_LEN + payload_len`.
    TrailingBytes(usize),
    /// Outer magic bytes were not `IXTP01`.
    BadMagic,
    /// Subprotocol magic bytes were not `BZP2P1`.
    BadSubprotocol,
    /// Wire version byte was not [`WIRE_VERSION`].
    UnsupportedVersion(u8),
    /// Frame kind discriminator was not a known [`FrameKind`].
    UnknownFrameKind(u8),
    /// Non-zero reserved or flag bits in a canonical header/body.
    NonZeroReserved,
    /// A field failed canonical bounds or UTF-8 validation.
    InvalidFieldValue { field: &'static str, value: u64 },
}

impl fmt::Display for WireError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            WireError::PacketExceedsMtu { actual, max } => write!(
                f,
                "blaze-p2p::wire: UDP packet size {actual} exceeds MTU ceiling {max}"
            ),
            WireError::BufferTooSmall { needed, provided } => write!(
                f,
                "blaze-p2p::wire: output buffer too small (need {needed} bytes, got {provided})"
            ),
            WireError::Truncated => f.write_str("blaze-p2p::wire: truncated UDP frame"),
            WireError::TrailingBytes(n) => {
                write!(f, "blaze-p2p::wire: frame has {n} unexpected trailing bytes")
            }
            WireError::BadMagic => f.write_str("blaze-p2p::wire: invalid IXTP01 frame magic"),
            WireError::BadSubprotocol => {
                f.write_str("blaze-p2p::wire: invalid BZP2P1 subprotocol identifier")
            }
            WireError::UnsupportedVersion(v) => {
                write!(f, "blaze-p2p::wire: unsupported wire version {v} (expected {WIRE_VERSION})")
            }
            WireError::UnknownFrameKind(k) => {
                write!(f, "blaze-p2p::wire: unknown frame kind {k}")
            }
            WireError::NonZeroReserved => {
                f.write_str("blaze-p2p::wire: non-zero reserved/flags field in canonical frame")
            }
            WireError::InvalidFieldValue { field, value } => {
                write!(f, "blaze-p2p::wire: invalid field `{field}` value {value}")
            }
        }
    }
}

impl core::error::Error for WireError {}

/// Decoded 16-byte common `IXTP01` frame header.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FrameHeader {
    pub version: u8,
    pub kind: FrameKind,
    pub flags: u16,
    pub payload_len: u16,
    pub session_id: u32,
}

/// Peer capability and namespace announcement (`kind = 1`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PeerAnnounceFrame {
    pub peer_id: u64,
    pub subproto: [u8; 6],
    pub fec_max_k: u16,
    pub max_slice_bytes: u16,
    pub advertised_records: u32,
    pub namespace_hash: [u8; 32],
    pub sent_at_us: u64,
}

/// One 1024-byte fragment of a peer's 1–4 packet Bloom filter (`kind = 2`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RecordHaveBloomFrame<'a> {
    pub peer_id: u64,
    pub epoch: u64,
    pub fragment_index: u8,
    pub fragment_count: u8,
    pub hash_k: u8,
    pub total_bloom_bytes: u16,
    pub item_count: u32,
    pub seed: u64,
    pub namespace_hash: [u8; 32],
    pub fragment_bytes: &'a [u8],
}

/// Single-flight batched request for `1..=32` missing `CodeRecord` digests (`kind = 3`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RecordWantBatchFrame<'a> {
    pub transfer_id: u64,
    pub sent_at_us: u64,
    pub want_parity: u8,
    pub count: u8,
    pub digests_bytes: &'a [u8],
}

impl<'a> RecordWantBatchFrame<'a> {
    /// Number of 32-byte digests in this batch (`1..=MAX_WANT_BATCH_KEYS`).
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        usize::from(self.count)
    }

    /// Reads the `idx`-th 32-byte digest from the zero-copy wire slice.
    #[must_use]
    pub fn digest(&self, idx: usize) -> Option<[u8; 32]> {
        if idx >= usize::from(self.count) {
            return None;
        }
        let start = idx * 32;
        let slice = self.digests_bytes.get(start..start + 32)?;
        let mut out = [0u8; 32];
        out.copy_from_slice(slice);
        Some(out)
    }
}

/// Signed Ed25519 trust statement announcing a `CodeRecord` in 0-RTT (`kind = 4`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RecordStatementFrame<'a> {
    pub transfer_id: u64,
    pub record_digest: [u8; 32],
    pub byte_len: u64,
    pub publisher_key: [u8; 32],
    pub ed25519_sig: [u8; 64],
    pub namespace: &'a [u8],
}

/// One data slice of a `CodeRecord` FEC stripe (`kind = 5`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DataSliceFrame<'a> {
    pub transfer_id: u64,
    pub record_digest: [u8; 32],
    pub stripe_id: u32,
    pub slice_index: u16,
    pub stripe_data_slices: u16,
    pub total_bytes: u32,
    pub slice_len: u16,
    pub data: &'a [u8],
}

/// One GF(256) Reed-Solomon parity slice (`parity_index` 0 = `P`, 1 = `Q`) (`kind = 6`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ParitySliceFrame<'a> {
    pub transfer_id: u64,
    pub record_digest: [u8; 32],
    pub stripe_id: u32,
    pub parity_index: u8,
    pub stripe_data_slices: u16,
    pub slice_len: u16,
    pub data: &'a [u8],
}

/// Proactive cancellation frame sent to losing racing peers or untrusted peers (`kind = 7`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CancelTransferFrame {
    pub transfer_id: u64,
    pub record_digest: [u8; 32],
    pub reason: CancelReason,
}

/// Stripe completion acknowledgement / selective NACK / RTT echo (`kind = 8`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AckNackFrame {
    pub transfer_id: u64,
    pub record_digest: [u8; 32],
    pub stripe_id: u32,
    pub echo_sent_at_us: u64,
    pub received_mask: u64,
    pub status: AckStatus,
}

/// Zero-copy decoded `IXTP01` / `BZP2P1` frame borrowing directly from the UDP datagram buffer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Frame<'a> {
    PeerAnnounce(PeerAnnounceFrame),
    RecordHaveBloom(RecordHaveBloomFrame<'a>),
    RecordWantBatch(RecordWantBatchFrame<'a>),
    RecordStatement(RecordStatementFrame<'a>),
    DataSlice(DataSliceFrame<'a>),
    ParitySlice(ParitySliceFrame<'a>),
    CancelTransfer(CancelTransferFrame),
    AckNack(AckNackFrame),
}

impl Frame<'_> {
    /// Discriminator kind of this frame.
    #[inline]
    #[must_use]
    pub const fn kind(&self) -> FrameKind {
        match self {
            Frame::PeerAnnounce(_) => FrameKind::PeerAnnounce,
            Frame::RecordHaveBloom(_) => FrameKind::RecordHaveBloom,
            Frame::RecordWantBatch(_) => FrameKind::RecordWantBatch,
            Frame::RecordStatement(_) => FrameKind::RecordStatement,
            Frame::DataSlice(_) => FrameKind::DataSlice,
            Frame::ParitySlice(_) => FrameKind::ParitySlice,
            Frame::CancelTransfer(_) => FrameKind::CancelTransfer,
            Frame::AckNack(_) => FrameKind::AckNack,
        }
    }
}

struct Reader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    const fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    fn remaining(&self) -> usize {
        self.buf.len().saturating_sub(self.pos)
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8], WireError> {
        let end = self.pos.checked_add(n).ok_or(WireError::Truncated)?;
        let slice = self.buf.get(self.pos..end).ok_or(WireError::Truncated)?;
        self.pos = end;
        Ok(slice)
    }

    fn take_array<const N: usize>(&mut self) -> Result<[u8; N], WireError> {
        let slice = self.take(N)?;
        let mut out = [0u8; N];
        out.copy_from_slice(slice);
        Ok(out)
    }

    fn take_u8(&mut self) -> Result<u8, WireError> {
        let [b] = self.take_array::<1>()?;
        Ok(b)
    }

    fn take_u16(&mut self) -> Result<u16, WireError> {
        Ok(u16::from_le_bytes(self.take_array::<2>()?))
    }

    fn take_u32(&mut self) -> Result<u32, WireError> {
        Ok(u32::from_le_bytes(self.take_array::<4>()?))
    }

    fn take_u64(&mut self) -> Result<u64, WireError> {
        Ok(u64::from_le_bytes(self.take_array::<8>()?))
    }

    fn ensure_eof(&self) -> Result<(), WireError> {
        let rem = self.remaining();
        if rem != 0 {
            return Err(WireError::TrailingBytes(rem));
        }
        Ok(())
    }
}

struct Writer<'a> {
    buf: &'a mut [u8],
    pos: usize,
}

impl<'a> Writer<'a> {
    fn new(buf: &'a mut [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    fn put_slice(&mut self, src: &[u8]) -> Result<(), WireError> {
        let end = self.pos.checked_add(src.len()).ok_or(WireError::PacketExceedsMtu {
            actual: usize::MAX,
            max: MAX_UDP_PACKET_BYTES,
        })?;
        if end > MAX_UDP_PACKET_BYTES {
            return Err(WireError::PacketExceedsMtu { actual: end, max: MAX_UDP_PACKET_BYTES });
        }
        let provided = self.buf.len();
        let dst = self
            .buf
            .get_mut(self.pos..end)
            .ok_or(WireError::BufferTooSmall { needed: end, provided })?;
        dst.copy_from_slice(src);
        self.pos = end;
        Ok(())
    }

    fn put_u8(&mut self, v: u8) -> Result<(), WireError> {
        self.put_slice(&[v])
    }

    fn put_u16(&mut self, v: u16) -> Result<(), WireError> {
        self.put_slice(&v.to_le_bytes())
    }

    fn put_u32(&mut self, v: u32) -> Result<(), WireError> {
        self.put_slice(&v.to_le_bytes())
    }

    fn put_u64(&mut self, v: u64) -> Result<(), WireError> {
        self.put_slice(&v.to_le_bytes())
    }
}

fn validate_bloom_frame(f: &RecordHaveBloomFrame<'_>) -> Result<(), WireError> {
    let total = usize::from(f.total_bloom_bytes);
    if !(BLOOM_MIN_BYTES..=BLOOM_MAX_BYTES).contains(&total)
        || !total.is_multiple_of(BLOOM_FRAGMENT_MAX_BYTES)
    {
        return Err(WireError::InvalidFieldValue {
            field: "total_bloom_bytes",
            value: u64::from(f.total_bloom_bytes),
        });
    }
    if f.fragment_count == 0
        || f.fragment_count > MAX_BLOOM_FRAGMENTS
        || usize::from(f.fragment_count) * BLOOM_FRAGMENT_MAX_BYTES != total
    {
        return Err(WireError::InvalidFieldValue {
            field: "fragment_count",
            value: u64::from(f.fragment_count),
        });
    }
    if f.fragment_index >= f.fragment_count {
        return Err(WireError::InvalidFieldValue {
            field: "fragment_index",
            value: u64::from(f.fragment_index),
        });
    }
    if !(BLOOM_MIN_HASH_K..=BLOOM_MAX_HASH_K).contains(&f.hash_k) {
        return Err(WireError::InvalidFieldValue { field: "hash_k", value: u64::from(f.hash_k) });
    }
    if f.fragment_bytes.len() != BLOOM_FRAGMENT_MAX_BYTES {
        return Err(WireError::InvalidFieldValue {
            field: "fragment_bytes_len",
            value: u64::try_from(f.fragment_bytes.len()).unwrap_or(u64::MAX),
        });
    }
    Ok(())
}

pub(crate) fn validate_want_batch(f: &RecordWantBatchFrame<'_>) -> Result<(), WireError> {
    let count = usize::from(f.count);
    if count == 0 || count > MAX_WANT_BATCH_KEYS {
        return Err(WireError::InvalidFieldValue { field: "want_count", value: u64::from(f.count) });
    }
    if usize::from(f.want_parity) > PARITY_SLICE_COUNT {
        return Err(WireError::InvalidFieldValue {
            field: "want_parity",
            value: u64::from(f.want_parity),
        });
    }
    if f.digests_bytes.len() != count * 32 {
        return Err(WireError::InvalidFieldValue {
            field: "digests_bytes_len",
            value: u64::try_from(f.digests_bytes.len()).unwrap_or(u64::MAX),
        });
    }
    Ok(())
}

fn validate_statement_frame(f: &RecordStatementFrame<'_>) -> Result<(), WireError> {
    if f.namespace.is_empty()
        || f.namespace.len() > MAX_NAMESPACE_LEN
        || core::str::from_utf8(f.namespace).is_err()
    {
        return Err(WireError::InvalidFieldValue {
            field: "namespace_len",
            value: u64::try_from(f.namespace.len()).unwrap_or(u64::MAX),
        });
    }
    Ok(())
}

fn validate_stripe(
    stripe_id: u32,
    stripe_data_slices: u16,
    slice_len: u16,
    data: &[u8],
    total_bytes: u32,
) -> Result<(), WireError> {
    let k = usize::from(stripe_data_slices);
    if k == 0 || k > MAX_STRIPE_DATA_SLICES {
        return Err(WireError::InvalidFieldValue {
            field: "stripe_data_slices",
            value: u64::from(stripe_data_slices),
        });
    }
    let sl = usize::from(slice_len);
    if sl == 0 || sl > MAX_SLICE_DATA_BYTES || data.len() != sl {
        return Err(WireError::InvalidFieldValue {
            field: "slice_len",
            value: u64::from(slice_len),
        });
    }
    // Only the final stripe may be short. Every preceding stripe therefore
    // contains at least this many slices. The widened product is at most 2^32 * 64.
    let min_slices = (u64::from(stripe_id) + 1) * u64::from(stripe_data_slices);
    if min_slices > u64::from(total_bytes).div_ceil(u64::from(slice_len)) {
        return Err(WireError::InvalidFieldValue {
            field: "stripe_data_slices",
            value: u64::from(stripe_data_slices),
        });
    }
    Ok(())
}

fn validate_data_slice(f: &DataSliceFrame<'_>) -> Result<(), WireError> {
    if f.total_bytes == 0 {
        return Err(WireError::InvalidFieldValue { field: "total_bytes", value: 0 });
    }
    validate_stripe(f.stripe_id, f.stripe_data_slices, f.slice_len, f.data, f.total_bytes)?;
    if f.slice_index >= f.stripe_data_slices {
        return Err(WireError::InvalidFieldValue {
            field: "slice_index",
            value: u64::from(f.slice_index),
        });
    }
    Ok(())
}

fn validate_parity_slice(f: &ParitySliceFrame<'_>) -> Result<(), WireError> {
    if usize::from(f.parity_index) >= PARITY_SLICE_COUNT {
        return Err(WireError::InvalidFieldValue {
            field: "parity_index",
            value: u64::from(f.parity_index),
        });
    }
    // Parity omits total_bytes, but the corresponding data frames must represent it.
    validate_stripe(f.stripe_id, f.stripe_data_slices, f.slice_len, f.data, u32::MAX)
}

/// Encodes `frame` with its 16-byte `IXTP01` common header into `out`, returning the exact UDP
/// datagram byte length (guaranteed `<= MAX_UDP_PACKET_BYTES < 1200`).
pub fn encode_frame(
    session_id: u32,
    frame: &Frame<'_>,
    out: &mut [u8],
) -> Result<usize, WireError> {
    if out.len() < FRAME_HEADER_LEN {
        return Err(WireError::BufferTooSmall { needed: FRAME_HEADER_LEN, provided: out.len() });
    }
    let mut w = Writer::new(out);
    // Reserve header bytes; backfill exact payload_len after writing payload.
    w.put_slice(&IXTP_MAGIC)?;
    w.put_u8(WIRE_VERSION)?;
    w.put_u8(frame.kind().to_u8())?;
    w.put_u16(0)?; // flags
    w.put_u16(0)?; // payload_len placeholder
    w.put_u32(session_id)?;

    match frame {
        Frame::PeerAnnounce(f) => {
            if f.subproto != BZP2P_MAGIC {
                return Err(WireError::BadSubprotocol);
            }
            let k = usize::from(f.fec_max_k);
            if k == 0 || k > MAX_STRIPE_DATA_SLICES {
                return Err(WireError::InvalidFieldValue {
                    field: "fec_max_k",
                    value: u64::from(f.fec_max_k),
                });
            }
            let sl = usize::from(f.max_slice_bytes);
            if sl == 0 || sl > MAX_SLICE_DATA_BYTES {
                return Err(WireError::InvalidFieldValue {
                    field: "max_slice_bytes",
                    value: u64::from(f.max_slice_bytes),
                });
            }
            w.put_u64(f.peer_id)?;
            w.put_slice(&f.subproto)?;
            w.put_u16(f.fec_max_k)?;
            w.put_u16(f.max_slice_bytes)?;
            w.put_u32(f.advertised_records)?;
            w.put_slice(&f.namespace_hash)?;
            w.put_u64(f.sent_at_us)?;
        }
        Frame::RecordHaveBloom(f) => {
            validate_bloom_frame(f)?;
            w.put_u64(f.peer_id)?;
            w.put_u64(f.epoch)?;
            w.put_u8(f.fragment_index)?;
            w.put_u8(f.fragment_count)?;
            w.put_u8(f.hash_k)?;
            w.put_u8(0)?; // reserved
            w.put_u16(f.total_bloom_bytes)?;
            w.put_u32(f.item_count)?;
            w.put_u64(f.seed)?;
            w.put_slice(&f.namespace_hash)?;
            w.put_slice(f.fragment_bytes)?;
        }
        Frame::RecordWantBatch(f) => {
            validate_want_batch(f)?;
            w.put_u64(f.transfer_id)?;
            w.put_u64(f.sent_at_us)?;
            w.put_u8(f.want_parity)?;
            w.put_u8(f.count)?;
            w.put_u16(0)?; // reserved
            w.put_slice(f.digests_bytes)?;
        }
        Frame::RecordStatement(f) => {
            validate_statement_frame(f)?;
            let ns_len = u16::try_from(f.namespace.len()).map_err(|_| {
                WireError::InvalidFieldValue {
                    field: "namespace_len",
                    value: u64::try_from(f.namespace.len()).unwrap_or(u64::MAX),
                }
            })?;
            w.put_u64(f.transfer_id)?;
            w.put_slice(&f.record_digest)?;
            w.put_u64(f.byte_len)?;
            w.put_slice(&f.publisher_key)?;
            w.put_slice(&f.ed25519_sig)?;
            w.put_u16(ns_len)?;
            w.put_slice(f.namespace)?;
        }
        Frame::DataSlice(f) => {
            validate_data_slice(f)?;
            w.put_u64(f.transfer_id)?;
            w.put_slice(&f.record_digest)?;
            w.put_u32(f.stripe_id)?;
            w.put_u16(f.slice_index)?;
            w.put_u16(f.stripe_data_slices)?;
            w.put_u32(f.total_bytes)?;
            w.put_u16(f.slice_len)?;
            w.put_slice(f.data)?;
        }
        Frame::ParitySlice(f) => {
            validate_parity_slice(f)?;
            w.put_u64(f.transfer_id)?;
            w.put_slice(&f.record_digest)?;
            w.put_u32(f.stripe_id)?;
            w.put_u8(f.parity_index)?;
            w.put_u8(0)?; // reserved
            w.put_u16(f.stripe_data_slices)?;
            w.put_u16(f.slice_len)?;
            w.put_slice(f.data)?;
        }
        Frame::CancelTransfer(f) => {
            w.put_u64(f.transfer_id)?;
            w.put_slice(&f.record_digest)?;
            w.put_u8(f.reason.to_u8())?;
            w.put_slice(&[0u8; 3])?;
        }
        Frame::AckNack(f) => {
            w.put_u64(f.transfer_id)?;
            w.put_slice(&f.record_digest)?;
            w.put_u32(f.stripe_id)?;
            w.put_u64(f.echo_sent_at_us)?;
            w.put_u64(f.received_mask)?;
            w.put_u8(f.status.to_u8())?;
            w.put_slice(&[0u8; 3])?;
        }
    }

    let total_len = w.pos;
    let payload_len = total_len - FRAME_HEADER_LEN;
    let payload_len_u16 = u16::try_from(payload_len).map_err(|_| WireError::PacketExceedsMtu {
        actual: total_len,
        max: MAX_UDP_PACKET_BYTES,
    })?;
    w.buf[10..12].copy_from_slice(&payload_len_u16.to_le_bytes());
    Ok(total_len)
}

/// Zero-copy decodes an `IXTP01` / `BZP2P1` UDP datagram into `(FrameHeader, Frame<'_>)`.
///
/// Refuses oversized packets (`> 1192 B`), wrong magic/version, non-zero reserved bits,
/// truncated packets, trailing bytes, and invalid field bounds with zero panics.
pub fn decode_frame(packet: &[u8]) -> Result<(FrameHeader, Frame<'_>), WireError> {
    if packet.len() > MAX_UDP_PACKET_BYTES {
        return Err(WireError::PacketExceedsMtu {
            actual: packet.len(),
            max: MAX_UDP_PACKET_BYTES,
        });
    }
    if packet.len() < FRAME_HEADER_LEN {
        return Err(WireError::Truncated);
    }

    let mut hdr_reader = Reader::new(packet);
    let magic = hdr_reader.take_array::<6>()?;
    if magic != IXTP_MAGIC {
        return Err(WireError::BadMagic);
    }
    let version = hdr_reader.take_u8()?;
    if version != WIRE_VERSION {
        return Err(WireError::UnsupportedVersion(version));
    }
    let kind = FrameKind::from_u8(hdr_reader.take_u8()?)?;
    let flags = hdr_reader.take_u16()?;
    if flags != 0 {
        return Err(WireError::NonZeroReserved);
    }
    let payload_len = hdr_reader.take_u16()?;
    let session_id = hdr_reader.take_u32()?;

    let payload = hdr_reader.take(usize::from(payload_len))?;
    hdr_reader.ensure_eof()?;

    let header = FrameHeader { version, kind, flags, payload_len, session_id };
    let mut r = Reader::new(payload);

    let frame = match kind {
        FrameKind::PeerAnnounce => {
            let peer_id = r.take_u64()?;
            let subproto = r.take_array::<6>()?;
            if subproto != BZP2P_MAGIC {
                return Err(WireError::BadSubprotocol);
            }
            let fec_max_k = r.take_u16()?;
            let k = usize::from(fec_max_k);
            if k == 0 || k > MAX_STRIPE_DATA_SLICES {
                return Err(WireError::InvalidFieldValue {
                    field: "fec_max_k",
                    value: u64::from(fec_max_k),
                });
            }
            let max_slice_bytes = r.take_u16()?;
            let sl = usize::from(max_slice_bytes);
            if sl == 0 || sl > MAX_SLICE_DATA_BYTES {
                return Err(WireError::InvalidFieldValue {
                    field: "max_slice_bytes",
                    value: u64::from(max_slice_bytes),
                });
            }
            let advertised_records = r.take_u32()?;
            let namespace_hash = r.take_array::<32>()?;
            let sent_at_us = r.take_u64()?;
            r.ensure_eof()?;
            Frame::PeerAnnounce(PeerAnnounceFrame {
                peer_id,
                subproto,
                fec_max_k,
                max_slice_bytes,
                advertised_records,
                namespace_hash,
                sent_at_us,
            })
        }
        FrameKind::RecordHaveBloom => {
            let peer_id = r.take_u64()?;
            let epoch = r.take_u64()?;
            let fragment_index = r.take_u8()?;
            let fragment_count = r.take_u8()?;
            let hash_k = r.take_u8()?;
            let reserved = r.take_u8()?;
            if reserved != 0 {
                return Err(WireError::NonZeroReserved);
            }
            let total_bloom_bytes = r.take_u16()?;
            let item_count = r.take_u32()?;
            let seed = r.take_u64()?;
            let namespace_hash = r.take_array::<32>()?;
            let fragment_bytes = r.take(r.remaining())?;
            let frame = RecordHaveBloomFrame {
                peer_id,
                epoch,
                fragment_index,
                fragment_count,
                hash_k,
                total_bloom_bytes,
                item_count,
                seed,
                namespace_hash,
                fragment_bytes,
            };
            validate_bloom_frame(&frame)?;
            Frame::RecordHaveBloom(frame)
        }
        FrameKind::RecordWantBatch => {
            let transfer_id = r.take_u64()?;
            let sent_at_us = r.take_u64()?;
            let want_parity = r.take_u8()?;
            let count = r.take_u8()?;
            let reserved = r.take_u16()?;
            if reserved != 0 {
                return Err(WireError::NonZeroReserved);
            }
            let digests_bytes = r.take(r.remaining())?;
            let frame = RecordWantBatchFrame {
                transfer_id,
                sent_at_us,
                want_parity,
                count,
                digests_bytes,
            };
            validate_want_batch(&frame)?;
            Frame::RecordWantBatch(frame)
        }
        FrameKind::RecordStatement => {
            let transfer_id = r.take_u64()?;
            let record_digest = r.take_array::<32>()?;
            let byte_len = r.take_u64()?;
            let publisher_key = r.take_array::<32>()?;
            let ed25519_sig = r.take_array::<64>()?;
            let ns_len = r.take_u16()?;
            let namespace = r.take(usize::from(ns_len))?;
            r.ensure_eof()?;
            let frame = RecordStatementFrame {
                transfer_id,
                record_digest,
                byte_len,
                publisher_key,
                ed25519_sig,
                namespace,
            };
            validate_statement_frame(&frame)?;
            Frame::RecordStatement(frame)
        }
        FrameKind::DataSlice => {
            let transfer_id = r.take_u64()?;
            let record_digest = r.take_array::<32>()?;
            let stripe_id = r.take_u32()?;
            let slice_index = r.take_u16()?;
            let stripe_data_slices = r.take_u16()?;
            let total_bytes = r.take_u32()?;
            let slice_len = r.take_u16()?;
            let data = r.take(usize::from(slice_len))?;
            r.ensure_eof()?;
            let frame = DataSliceFrame {
                transfer_id,
                record_digest,
                stripe_id,
                slice_index,
                stripe_data_slices,
                total_bytes,
                slice_len,
                data,
            };
            validate_data_slice(&frame)?;
            Frame::DataSlice(frame)
        }
        FrameKind::ParitySlice => {
            let transfer_id = r.take_u64()?;
            let record_digest = r.take_array::<32>()?;
            let stripe_id = r.take_u32()?;
            let parity_index = r.take_u8()?;
            let reserved = r.take_u8()?;
            if reserved != 0 {
                return Err(WireError::NonZeroReserved);
            }
            let stripe_data_slices = r.take_u16()?;
            let slice_len = r.take_u16()?;
            let data = r.take(usize::from(slice_len))?;
            r.ensure_eof()?;
            let frame = ParitySliceFrame {
                transfer_id,
                record_digest,
                stripe_id,
                parity_index,
                stripe_data_slices,
                slice_len,
                data,
            };
            validate_parity_slice(&frame)?;
            Frame::ParitySlice(frame)
        }
        FrameKind::CancelTransfer => {
            let transfer_id = r.take_u64()?;
            let record_digest = r.take_array::<32>()?;
            let reason = CancelReason::from_u8(r.take_u8()?)?;
            let reserved = r.take_array::<3>()?;
            if reserved != [0u8; 3] {
                return Err(WireError::NonZeroReserved);
            }
            r.ensure_eof()?;
            Frame::CancelTransfer(CancelTransferFrame { transfer_id, record_digest, reason })
        }
        FrameKind::AckNack => {
            let transfer_id = r.take_u64()?;
            let record_digest = r.take_array::<32>()?;
            let stripe_id = r.take_u32()?;
            let echo_sent_at_us = r.take_u64()?;
            let received_mask = r.take_u64()?;
            let status = AckStatus::from_u8(r.take_u8()?)?;
            let reserved = r.take_array::<3>()?;
            if reserved != [0u8; 3] {
                return Err(WireError::NonZeroReserved);
            }
            r.ensure_eof()?;
            Frame::AckNack(AckNackFrame {
                transfer_id,
                record_digest,
                stripe_id,
                echo_sent_at_us,
                received_mask,
                status,
            })
        }
    };

    Ok((header, frame))
}
