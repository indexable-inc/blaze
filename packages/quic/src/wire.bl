//! RFC 9000 §17–19, RFC 9001 §5.4, and RFC 9221 QUIC packet header, transport parameter, and frame codecs.

#![blaze::sans_io]

use blaze_own::SharedAlloc;
use blaze_tls::{AEAD_TAG_LEN, MAX_QUIC_TRANSPORT_PARAMS_LEN, QuicPacketKeys};

use crate::Buffer;
use crate::config::TransportConfig;
use crate::types::{ConnectionId, Dir, MAX_CID_LEN, Side, StreamId, TransportErrorCode, TransportFailure};
use crate::varint::{VARINT_MAX, VarInt};

/// QUIC version 1 wire identifier (RFC 9000 §15).
pub const QUIC_VERSION_1: u32 = 0x0000_0001;

/// Long header packet types (RFC 9000 §17.2).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LongPacketType {
    Initial = 0,
    ZeroRtt = 1,
    Handshake = 2,
    Retry = 3,
}

impl LongPacketType {
    #[must_use]
    pub const fn from_bits(bits: u8) -> Self {
        match bits & 0x03 {
            0 => Self::Initial,
            1 => Self::ZeroRtt,
            2 => Self::Handshake,
            _ => Self::Retry,
        }
    }
}

/// Parsed outer packet envelope before header-unprotection and AEAD decryption.
#[derive(Clone, Copy, Debug)]
pub enum PacketHeader {
    Long {
        ty: LongPacketType,
        version: u32,
        dcid: ConnectionId,
        scid: ConnectionId,
        /// Start of the packet number, or the token for a v1 Retry.
        pn_offset: usize,
        /// End of this coalesced packet inside the UDP datagram slice.
        packet_end: usize,
    },
    Short {
        dcid: ConnectionId,
        pn_offset: usize,
        packet_end: usize,
    },
}

/// Maximum valid QUIC packet number (`2^62 - 1`, RFC 9000 §12.3).
pub const MAX_PACKET_NUMBER: u64 = VARINT_MAX;

/// Maximum valid QUIC stream count (`2^60`, RFC 9000 §4.6 / §19.11).
pub const MAX_STREAM_COUNT: u64 = 1u64 << 60;

pub(crate) const MAX_UDP_PAYLOAD: usize = 65_527;

fn read_cid(packet: &[u8], pos: &mut usize) -> Result<ConnectionId, ()> {
    let len = usize::from(*packet.get(*pos).ok_or(())?);
    let start = pos.checked_add(1).ok_or(())?;
    let end = start.checked_add(len).ok_or(())?;
    let cid = ConnectionId::from_slice(packet.get(start..end).ok_or(())?).ok_or(())?;
    *pos = end;
    Ok(cid)
}

/// Inspect the leading packet header inside `datagram` (`local_cid_len` is used only for Short headers).
///
/// Enforces the RFC 9000 §17.2/§17.3 Fixed Bit (`0x40`) for QUIC v1 Long and Short headers.
pub fn inspect_packet(datagram: &[u8], local_cid_len: usize) -> Result<PacketHeader, ()> {
    if datagram.len() > MAX_UDP_PAYLOAD {
        return Err(());
    }
    let &first = datagram.first().ok_or(())?;
    if first & 0x80 != 0 {
        // Long header (RFC 9000 §17.2)
        let [_, a, b, c, d, ..] = datagram else { return Err(()) };
        let version = u32::from_be_bytes([*a, *b, *c, *d]);
        // Only interpret version-specific bits for QUIC v1.
        if version == QUIC_VERSION_1 && (first & 0x40) == 0 {
            return Err(());
        }
        let ty = LongPacketType::from_bits(first.checked_shr(4).ok_or(())?);
        let mut pos = 5usize;

        let dcid = read_cid(datagram, &mut pos)?;
        let scid = read_cid(datagram, &mut pos)?;

        if version != QUIC_VERSION_1 || ty == LongPacketType::Retry {
            let remaining = datagram.len().checked_sub(pos).ok_or(())?;
            // Version Negotiation lists one or more versions. A v1 Retry has
            // a nonempty token followed by its 16-byte integrity tag.
            if (version == 0 && (remaining == 0 || remaining % 4 != 0))
                || (version == QUIC_VERSION_1 && remaining <= AEAD_TAG_LEN)
            {
                return Err(());
            }
            return Ok(PacketHeader::Long {
                ty,
                version,
                dcid,
                scid,
                pn_offset: pos,
                packet_end: datagram.len(),
            });
        }

        if ty == LongPacketType::Initial {
            let (_, end) = read_token(datagram, pos)?;
            pos = end;
        }

        let (pkt_len, n) = VarInt::decode(datagram.get(pos..).ok_or(())?).ok_or(())?;
        pos = pos.checked_add(n).ok_or(())?;
        let Ok(payload_len) = usize::try_from(pkt_len.into_inner()) else { return Err(()) };
        let packet_end = pos.checked_add(payload_len).ok_or(())?;
        if payload_len < 4 + 16 || packet_end > datagram.len() {
            return Err(());
        }
        Ok(PacketHeader::Long { ty, version, dcid, scid, pn_offset: pos, packet_end })
    } else {
        // Short header (1-RTT, RFC 9000 §17.3): Fixed bit (0x40) MUST be 1.
        if (first & 0x40) == 0 {
            return Err(());
        }
        let pn_offset = 1usize.checked_add(local_cid_len).ok_or(())?;
        if datagram.len() < pn_offset.checked_add(4 + 16).ok_or(())? {
            return Err(());
        }
        let dcid = ConnectionId::from_slice(datagram.get(1..pn_offset).ok_or(())?).ok_or(())?;
        Ok(PacketHeader::Short { dcid, pn_offset, packet_end: datagram.len() })
    }
}

fn read_token(packet: &[u8], pos: usize) -> Result<(&[u8], usize), ()> {
    let (len, n) = VarInt::decode(packet.get(pos..).ok_or(())?).ok_or(())?;
    let start = pos.checked_add(n).ok_or(())?;
    let Ok(len) = usize::try_from(len.into_inner()) else { return Err(()) };
    let end = start.checked_add(len).ok_or(())?;
    Ok((packet.get(start..end).ok_or(())?, end))
}

/// Read the token from a v1 Initial identified by `inspect_packet`.
pub(crate) fn initial_token(packet: &[u8]) -> Result<&[u8], ()> {
    let mut pos = 5usize;
    read_cid(packet, &mut pos)?;
    read_cid(packet, &mut pos)?;
    let (token, _) = read_token(packet, pos)?;
    Ok(token)
}

/// RFC 9000 Appendix A.3 packet number reconstruction from truncated wire packet number.
/// Invalid inputs or an out-of-space candidate return the first invalid number (2^62).
#[must_use]
pub fn decode_packet_number(largest_pn: Option<u64>, truncated_pn: u64, pn_nbits: u32) -> u64 {
    const INVALID: u64 = MAX_PACKET_NUMBER + 1;
    if !matches!(pn_nbits, 8 | 16 | 24 | 32) {
        return INVALID;
    }
    let expected_pn = match largest_pn {
        Some(largest) if largest > MAX_PACKET_NUMBER => return INVALID,
        Some(largest) => largest.saturating_add(1),
        None => 0,
    };
    let Some(pn_win) = 1u64.checked_shl(pn_nbits) else { return INVALID };
    if truncated_pn >= pn_win {
        return INVALID;
    }
    let Some(pn_hwin) = pn_win.checked_div(2) else { return INVALID };
    let pn_mask = pn_win.saturating_sub(1);
    let candidate = (expected_pn & !pn_mask) | truncated_pn;
    if candidate.saturating_add(pn_hwin) <= expected_pn
        && candidate < INVALID.saturating_sub(pn_win)
    {
        candidate.saturating_add(pn_win)
    } else if candidate > expected_pn.saturating_add(pn_hwin) && candidate >= pn_win {
        candidate.saturating_sub(pn_win)
    } else {
        candidate.min(INVALID)
    }
}

/// Failure cause when unprotecting and decrypting a QUIC packet.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OpenPacketError {
    /// Truncated or invalid packet envelope.
    DecryptFailed,
    /// Packet authentication failed. Discard just like an invalid envelope.
    Record(blaze_tls::RecordError),
    /// Authenticated header violated RFC 9000 §17.2/§17.3 (non-zero reserved bits).
    ProtocolViolation,
}

/// Decrypted QUIC packet metadata.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct OpenedPacket {
    pub pn: u64,
    pub key_phase: bool,
    pub payload_start: usize,
    pub payload_end: usize,
}

/// Remove RFC 9001 §5.4 header protection and decrypt a single QUIC packet in place.
///
/// Validates reserved header bits (`0x0c` for Long, `0x18` for Short) AFTER AEAD authentication
/// per RFC 9000 §17.2/§17.3, and rejects packet numbers >= `2^62`.
pub fn unprotect_and_open(
    packet: &mut [u8],
    pn_offset: usize,
    is_long: bool,
    largest_pn: Option<u64>,
    keys: &QuicPacketKeys,
) -> Result<OpenedPacket, OpenPacketError> {
    use OpenPacketError::DecryptFailed;
    if pn_offset == 0 || packet.len() > MAX_UDP_PAYLOAD {
        return Err(DecryptFailed);
    }
    let sample_start = pn_offset.checked_add(4).ok_or(DecryptFailed)?;
    let mut sample = [0; 16];
    sample.copy_from_slice(packet.get(sample_start..).and_then(|tail| tail.get(..16))
        .ok_or(DecryptFailed)?);
    let mask = keys.header_protection_mask(sample);
    let (&first_mask, pn_mask) = mask.split_first().ok_or(DecryptFailed)?;
    let first = packet.first_mut().ok_or(DecryptFailed)?;
    *first ^= first_mask & if is_long { 0x0f } else { 0x1f };
    let header = *first;
    let pn_bytes = (header & 0x03).checked_add(1).ok_or(DecryptFailed)?;
    let payload_start = pn_offset.checked_add(usize::from(pn_bytes)).ok_or(DecryptFailed)?;

    let mut trunc_pn = 0u64;
    let pn_slice = packet.get_mut(pn_offset..payload_start).ok_or(DecryptFailed)?;
    for (byte, &mask_byte) in pn_slice.iter_mut().zip(pn_mask) {
        *byte ^= mask_byte;
        trunc_pn = trunc_pn.checked_mul(256).ok_or(DecryptFailed)? | u64::from(*byte);
    }
    let pn_bits = u32::from(pn_bytes).checked_mul(8).ok_or(DecryptFailed)?;
    let pn = decode_packet_number(largest_pn, trunc_pn, pn_bits);
    if pn > MAX_PACKET_NUMBER {
        // No valid AEAD nonce exists. Unauthenticated input must not close the connection.
        return Err(OpenPacketError::DecryptFailed);
    }

    // Split header (AAD) and ciphertext + tag.
    let ct_end = packet.len().checked_sub(AEAD_TAG_LEN).ok_or(DecryptFailed)?;
    if payload_start > ct_end {
        return Err(DecryptFailed);
    }
    let (ciphertext, suffix) = packet.split_at_mut(ct_end);
    let mut tag = [0; AEAD_TAG_LEN];
    tag.copy_from_slice(suffix);
    let (aad, body) = ciphertext.split_at_mut(payload_start);
    keys.open_in_place(pn, aad, body, &tag).map_err(OpenPacketError::Record)?;
    if body.is_empty() {
        return Err(OpenPacketError::ProtocolViolation);
    }

    // RFC 9000 §17.2 / §17.3: Reserved bits MUST be zero (checked AFTER AEAD succeeds!).
    let reserved_mask = if is_long { 0x0c } else { 0x18 };
    if (header & reserved_mask) != 0 {
        return Err(OpenPacketError::ProtocolViolation);
    }
    let key_phase = !is_long && (header & 0x04) != 0;
    Ok(OpenedPacket { pn, key_phase, payload_start, payload_end: ct_end })
}

/// Seal a Long Header QUIC packet (Initial / 0-RTT / Handshake) with 4-byte packet number,
/// AEAD encryption, and RFC 9001 §5.4 header protection, appending it to `out`.
/// An empty payload gets one PADDING frame to satisfy RFC 9000 §12.4.
/// Invalid packet numbers, Retry, and lengths beyond the UDP limit leave `out` unchanged.
pub fn write_long_packet(
    ty: LongPacketType,
    dcid: &ConnectionId,
    scid: &ConnectionId,
    pn: u64,
    payload: &[u8],
    pad_to_min_total: usize,
    keys: &QuicPacketKeys,
    out: &mut Buffer<'_, u8>,
) -> Result<(), TransportFailure> {
    write_long_packet_with_token(ty, dcid, scid, &[], pn, payload, pad_to_min_total, keys, out)
}

/// Include the Retry token in both the Initial header and the authenticated data.
pub(crate) fn write_long_packet_with_token(
    ty: LongPacketType,
    dcid: &ConnectionId,
    scid: &ConnectionId,
    token: &[u8],
    pn: u64,
    payload: &[u8],
    pad_to_min_total: usize,
    keys: &QuicPacketKeys,
    out: &mut Buffer<'_, u8>,
) -> Result<(), TransportFailure> {
    let invalid = TransportErrorCode::INTERNAL_ERROR;
    if ty == LongPacketType::Retry || pn > MAX_PACKET_NUMBER || pad_to_min_total > MAX_UDP_PAYLOAD
        || token.len() > MAX_UDP_PAYLOAD || (ty != LongPacketType::Initial && !token.is_empty())
    {
        return Err(invalid.into());
    }
    let token_len = u32::try_from(token.len())?;
    let token_len = VarInt::from_u32(token_len);
    // Saturate oversized totals so they fail the UDP size check before any writes.
    let mut header_so_far = 7usize.saturating_add(dcid.len()).saturating_add(scid.len());
    if ty == LongPacketType::Initial {
        header_so_far = header_so_far.saturating_add(token_len.encoded_len()).saturating_add(token.len());
    }
    let unpadded = payload.len().saturating_add(4 + AEAD_TAG_LEN);
    if unpadded > MAX_UDP_PAYLOAD {
        return Err(invalid.into());
    }
    let mut field_val = unpadded.saturating_add(usize::from(payload.is_empty()));
    // At a varint width transition reducing padding by the full width delta can undershoot.
    let (length, total) = loop {
        let field = u32::try_from(field_val)?;
        let vi = VarInt::from_u32(field);
        let total = header_so_far.saturating_add(vi.encoded_len()).saturating_add(field_val);
        if total > MAX_UDP_PAYLOAD {
            return Err(invalid.into());
        }
        if total >= pad_to_min_total {
            break (vi, total);
        }
        let target = field_val.saturating_add(pad_to_min_total.saturating_sub(total));
        let target_len = u32::try_from(target)?;
        let wider = VarInt::from_u32(target_len).encoded_len().saturating_sub(vi.encoded_len());
        field_val = target.saturating_sub(wider).max(field_val.saturating_add(1));
    };
    let pad_len = field_val.checked_sub(unpadded).ok_or(invalid)?;
    let first = match ty {
        LongPacketType::Initial => 0xc3,
        LongPacketType::ZeroRtt => 0xd3,
        LongPacketType::Handshake => 0xe3,
        LongPacketType::Retry => return Err(invalid.into()),
    };
    out.try_reserve(total)?;
    let start = out.len();
    let encoded = (|| {
        out.try_push(first)?;
        out.try_extend_from_slice(&QUIC_VERSION_1.to_be_bytes())?;
        out.try_push(dcid.wire_len())?;
        out.try_extend_from_slice(dcid.as_bytes())?;
        out.try_push(scid.wire_len())?;
        out.try_extend_from_slice(scid.as_bytes())?;
        if ty == LongPacketType::Initial {
            append_varint(out, token_len)?;
            out.try_extend_from_slice(token)?;
        }
        append_varint(out, length)?;
        seal_packet(out, start, pn, payload, pad_len, keys, 0x0f)
    })();
    if encoded.is_err() {
        out.truncate(start);
    }
    encoded
}

/// Seal a Short Header (1-RTT) QUIC packet with 4-byte packet number, AEAD encryption,
/// and RFC 9001 §5.4 header protection, appending it to `out`.
/// An empty payload gets one PADDING frame to satisfy RFC 9000 §12.4.
/// Invalid packet numbers and lengths beyond the UDP limit leave `out` unchanged.
pub fn write_short_packet(
    dcid: &ConnectionId,
    pn: u64,
    key_phase: bool,
    payload: &[u8],
    keys: &QuicPacketKeys,
    out: &mut Buffer<'_, u8>,
) -> Result<(), TransportFailure> {
    let payload: &[u8] = if payload.is_empty() { &[0] } else { payload };
    let total = payload.len().saturating_add(dcid.len()).saturating_add(1 + 4 + AEAD_TAG_LEN);
    if pn > MAX_PACKET_NUMBER || total > MAX_UDP_PAYLOAD {
        return Err(TransportErrorCode::INTERNAL_ERROR.into());
    }
    out.try_reserve(total)?;
    let start = out.len();
    let first = 0x43 | if key_phase { 0x04 } else { 0x00 };
    let encoded = (|| {
        out.try_push(first)?;
        out.try_extend_from_slice(dcid.as_bytes())?;
        seal_packet(out, start, pn, payload, 0, keys, 0x1f)
    })();
    if encoded.is_err() {
        out.truncate(start);
    }
    encoded
}

// The caller reserves a complete bounded packet and rolls back to start on failure.
fn seal_packet(
    out: &mut Buffer<'_, u8>,
    start: usize,
    pn: u64,
    payload: &[u8],
    pad_len: usize,
    keys: &QuicPacketKeys,
    first_mask: u8,
) -> Result<(), TransportFailure> {
    let invalid = TransportErrorCode::INTERNAL_ERROR;
    let pn_start = out.len();
    // QUIC transmits only the low four bytes but authenticates with the entire PN.
    out.try_extend_from_slice(pn.to_be_bytes().get(4..).ok_or(invalid)?)?;
    let payload_start = out.len();
    out.try_extend_from_slice(payload)?;
    for _ in 0..pad_len {
        out.try_push(0)?;
    }
    if payload_start > out.len() {
        return Err(invalid.into());
    }
    let (prefix, body) = out.as_mut_slice().split_at_mut(payload_start);
    let tag = keys.try_seal_in_place(pn, prefix.get(start..).ok_or(invalid)?, body)
        .map_err(TransportFailure::Seal)?;
    out.try_extend_from_slice(&tag)?;

    let out = out.as_mut_slice();
    let sample = out.get(payload_start..).and_then(|bytes| bytes.get(..16)).ok_or(invalid)?;
    let Ok(sample) = sample.try_into() else {
        return Err(invalid.into());
    };
    let mask = keys.header_protection_mask(sample);
    let (&header, pn_mask) = mask.split_first().ok_or(invalid)?;
    *out.get_mut(start).ok_or(invalid)? ^= header & first_mask;
    let number = out.get_mut(pn_start..payload_start).ok_or(invalid)?;
    for (byte, &mask_byte) in number.iter_mut().zip(pn_mask) {
        *byte ^= mask_byte;
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// RFC 9000 §18 Transport Parameters (+ RFC 9221 max_datagram_frame_size)
// ---------------------------------------------------------------------------

const TP_ORIG_DCID: u64 = 0x00;
const TP_MAX_IDLE_TIMEOUT: u64 = 0x01;
const TP_STATELESS_RESET_TOKEN: u64 = 0x02;
const TP_MAX_UDP_PAYLOAD: u64 = 0x03;
const TP_INITIAL_MAX_DATA: u64 = 0x04;
const TP_INITIAL_MAX_STREAM_DATA_BIDI_LOCAL: u64 = 0x05;
const TP_INITIAL_MAX_STREAM_DATA_BIDI_REMOTE: u64 = 0x06;
const TP_INITIAL_MAX_STREAM_DATA_UNI: u64 = 0x07;
const TP_INITIAL_MAX_STREAMS_BIDI: u64 = 0x08;
const TP_INITIAL_MAX_STREAMS_UNI: u64 = 0x09;
const TP_ACK_DELAY_EXPONENT: u64 = 0x0a;
const TP_MAX_ACK_DELAY: u64 = 0x0b;
const TP_DISABLE_ACTIVE_MIGRATION: u64 = 0x0c;
const TP_PREFERRED_ADDRESS: u64 = 0x0d;
const TP_ACTIVE_CID_LIMIT: u64 = 0x0e;
const TP_INITIAL_SCID: u64 = 0x0f;
const TP_RETRY_SCID: u64 = 0x10;
const TP_MAX_DATAGRAM_FRAME_SIZE: u64 = 0x20;
const MIN_ACTIVE_CID_LIMIT: u64 = 2;

/// Reset authority for the server's initial connection ID (RFC 9000 §10.3).
#[derive(Clone, Copy)]
pub struct StatelessResetToken([u8; 16]);

impl core::fmt::Debug for StatelessResetToken {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("StatelessResetToken([REDACTED])")
    }
}

impl PartialEq for StatelessResetToken {
    fn eq(&self, other: &Self) -> bool {
        let mut diff = 0u8;
        for (&a, &b) in self.0.iter().zip(&other.0) {
            diff |= core::hint::black_box(a ^ b);
        }
        diff == 0
    }
}

impl Eq for StatelessResetToken {}

impl StatelessResetToken {
    // Route by digest so ordered map comparisons never inspect raw token prefixes.
    pub(crate) fn route_key(&self) -> [u8; 32] {
        let mut hash = blaze_sha256::Sha256::new();
        hash.update(&self.0);
        hash.finish()
    }

    pub(crate) fn candidate(packet: &[u8]) -> Option<Self> {
        // A short header, at least 38 unpredictable bits and a full token.
        if packet.len() < 21 || packet.first()? & 0xc0 != 0x40 {
            return None;
        }
        let start = packet.len().checked_sub(16)?;
        let Ok(token) = packet.get(start..)?.try_into() else { return None };
        Some(Self(token))
    }

    pub(crate) fn matches(self, packet: &[u8]) -> bool {
        Self::candidate(packet) == Some(self)
    }
}

/// Decoded QUIC transport parameters (RFC 9000 §18.2).
#[derive(Clone, Copy, Debug)]
pub struct TransportParams {
    pub orig_dcid: Option<ConnectionId>,
    pub initial_scid: Option<ConnectionId>,
    pub stateless_reset_token: Option<StatelessResetToken>,
    pub max_idle_timeout_ms: u64,
    pub max_udp_payload_size: u64,
    pub initial_max_data: u64,
    pub initial_max_stream_data_bidi_local: u64,
    pub initial_max_stream_data_bidi_remote: u64,
    pub initial_max_stream_data_uni: u64,
    pub initial_max_streams_bidi: u64,
    pub initial_max_streams_uni: u64,
    pub ack_delay_exponent: u64,
    pub max_ack_delay_ms: u64,
    pub active_connection_id_limit: u64,
    pub max_datagram_frame_size: Option<u64>,
}

impl Default for TransportParams {
    fn default() -> Self {
        Self {
            orig_dcid: None,
            initial_scid: None,
            stateless_reset_token: None,
            max_idle_timeout_ms: 0,
            max_udp_payload_size: 65_527,
            initial_max_data: 0,
            initial_max_stream_data_bidi_local: 0,
            initial_max_stream_data_bidi_remote: 0,
            initial_max_stream_data_uni: 0,
            initial_max_streams_bidi: 0,
            initial_max_streams_uni: 0,
            ack_delay_exponent: 3,
            max_ack_delay_ms: 25,
            active_connection_id_limit: MIN_ACTIVE_CID_LIMIT,
            max_datagram_frame_size: None,
        }
    }
}

impl TransportParams {
    /// Build transport parameters from a local [`TransportConfig`].
    #[must_use]
    pub fn from_config(
        cfg: &TransportConfig,
        initial_scid: ConnectionId,
        orig_dcid: Option<ConnectionId>,
        max_udp_payload: usize,
    ) -> Self {
        Self {
            orig_dcid,
            initial_scid: Some(initial_scid),
            // Preserve an out-of-range sentinel for encode() instead of wrapping to zero.
            max_idle_timeout_ms: cfg.max_idle_timeout.map_or(0, |d| {
                u64::try_from(d.as_millis()).unwrap_or(u64::MAX).min(VARINT_MAX + 1)
            }),
            max_udp_payload_size: u64::try_from(max_udp_payload).unwrap_or(u64::MAX),
            initial_max_data: cfg.initial_max_data,
            initial_max_stream_data_bidi_local: cfg.initial_max_stream_data,
            initial_max_stream_data_bidi_remote: cfg.initial_max_stream_data,
            initial_max_stream_data_uni: cfg.initial_max_stream_data,
            initial_max_streams_bidi: cfg.initial_max_streams_bidi,
            initial_max_streams_uni: cfg.initial_max_streams_uni,
            max_datagram_frame_size: cfg.max_datagram_frame_size,
            ..Self::default()
        }
    }

    /// Encode into `out`, returning bytes written.
    #[must_use]
    pub fn encode(&self, out: &mut [u8]) -> Option<usize> {
        if self.max_udp_payload_size < 1200
            || self.initial_max_streams_bidi > MAX_STREAM_COUNT
            || self.initial_max_streams_uni > MAX_STREAM_COUNT
            || self.ack_delay_exponent > 20
            || self.max_ack_delay_ms >= 1 << 14
            || self.active_connection_id_limit < MIN_ACTIVE_CID_LIMIT
        {
            return None;
        }
        let mut pos = 0usize;
        let put_varint = |out: &mut [u8], pos: &mut usize, v: u64| -> Option<()> {
            let Ok(vi) = VarInt::from_u64(v) else { return None };
            let n = vi.encode(out.get_mut(*pos..)?)?;
            *pos = pos.checked_add(n)?;
            Some(())
        };
        let put_param_varint = |out: &mut [u8], pos: &mut usize, id: u64, val: u64| -> Option<()> {
            let Ok(vi) = VarInt::from_u64(val) else { return None };
            put_varint(out, pos, id)?;
            let Ok(len) = u64::try_from(vi.encoded_len()) else { return None };
            put_varint(out, pos, len)?;
            put_varint(out, pos, val)
        };
        let put_param_bytes = |out: &mut [u8], pos: &mut usize, id: u64, data: &[u8]| -> Option<()> {
            put_varint(out, pos, id)?;
            let Ok(len) = u64::try_from(data.len()) else { return None };
            put_varint(out, pos, len)?;
            let end = pos.checked_add(data.len())?;
            let dst = out.get_mut(*pos..end)?;
            for (byte, &source) in dst.iter_mut().zip(data) {
                *byte = source;
            }
            *pos = end;
            Some(())
        };

        if let Some(orig) = self.orig_dcid {
            put_param_bytes(out, &mut pos, TP_ORIG_DCID, orig.as_bytes())?;
        }
        if self.max_idle_timeout_ms > 0 {
            put_param_varint(out, &mut pos, TP_MAX_IDLE_TIMEOUT, self.max_idle_timeout_ms)?;
        }
        if let Some(token) = self.stateless_reset_token {
            put_param_bytes(out, &mut pos, TP_STATELESS_RESET_TOKEN, &token.0)?;
        }
        put_param_varint(out, &mut pos, TP_MAX_UDP_PAYLOAD, self.max_udp_payload_size)?;
        put_param_varint(out, &mut pos, TP_INITIAL_MAX_DATA, self.initial_max_data)?;
        put_param_varint(
            out,
            &mut pos,
            TP_INITIAL_MAX_STREAM_DATA_BIDI_LOCAL,
            self.initial_max_stream_data_bidi_local,
        )?;
        put_param_varint(
            out,
            &mut pos,
            TP_INITIAL_MAX_STREAM_DATA_BIDI_REMOTE,
            self.initial_max_stream_data_bidi_remote,
        )?;
        put_param_varint(
            out,
            &mut pos,
            TP_INITIAL_MAX_STREAM_DATA_UNI,
            self.initial_max_stream_data_uni,
        )?;
        put_param_varint(out, &mut pos, TP_INITIAL_MAX_STREAMS_BIDI, self.initial_max_streams_bidi)?;
        put_param_varint(out, &mut pos, TP_INITIAL_MAX_STREAMS_UNI, self.initial_max_streams_uni)?;
        put_param_varint(out, &mut pos, TP_ACK_DELAY_EXPONENT, self.ack_delay_exponent)?;
        put_param_varint(out, &mut pos, TP_MAX_ACK_DELAY, self.max_ack_delay_ms)?;
        if self.active_connection_id_limit != MIN_ACTIVE_CID_LIMIT {
            put_param_varint(out, &mut pos, TP_ACTIVE_CID_LIMIT, self.active_connection_id_limit)?;
        }
        if let Some(scid) = self.initial_scid {
            put_param_bytes(out, &mut pos, TP_INITIAL_SCID, scid.as_bytes())?;
        }
        if let Some(dgram_max) = self.max_datagram_frame_size {
            put_param_varint(out, &mut pos, TP_MAX_DATAGRAM_FRAME_SIZE, dgram_max)?;
        }
        Some(pos)
    }

    /// Decode transport parameters from TLS extension `0x0039` payload, enforcing RFC 9000 §18
    /// duplicate-ID rejection and value range bounds.
    pub fn decode(bytes: &[u8]) -> Result<Self, TransportErrorCode> {
        Self::decode_inner(bytes, None, None)
    }

    /// RFC 9000 §7.4.1 excludes connection IDs and ACK timing from 0-RTT state.
    pub(crate) fn decode_remembered(bytes: &[u8]) -> Result<Self, TransportErrorCode> {
        let defaults = Self::default();
        Ok(Self {
            orig_dcid: None,
            initial_scid: None,
            stateless_reset_token: None,
            ack_delay_exponent: defaults.ack_delay_exponent,
            max_ack_delay_ms: defaults.max_ack_delay_ms,
            ..Self::decode(bytes)?
        })
    }

    pub(crate) fn decode_for_peer(
        bytes: &[u8],
        local_side: Side,
        expected_retry_scid: Option<ConnectionId>,
    ) -> Result<Self, TransportErrorCode> {
        Self::decode_inner(bytes, Some(local_side), expected_retry_scid)
    }

    fn decode_inner(
        mut bytes: &[u8],
        local_side: Option<Side>,
        expected_retry_scid: Option<ConnectionId>,
    ) -> Result<Self, TransportErrorCode> {
        let mut tp = Self::default();
        let mut retry_scid = None;
        // TLS bounds the extension. Each ID and length require at least one byte each.
        if bytes.len() > MAX_QUIC_TRANSPORT_PARAMS_LEN {
            return Err(TransportErrorCode::TRANSPORT_PARAMETER_ERROR);
        }
        let mut seen_ids = [0u64; MAX_QUIC_TRANSPORT_PARAMS_LEN / 2];
        let mut seen_count = 0usize;
        while !bytes.is_empty() {
            let (id, n1) = VarInt::decode(bytes).ok_or(TransportErrorCode::TRANSPORT_PARAMETER_ERROR)?;
            bytes = bytes.get(n1..).ok_or(TransportErrorCode::TRANSPORT_PARAMETER_ERROR)?;
            let id_val = id.into_inner();
            if local_side == Some(Side::Server)
                && matches!(id_val,
                    TP_ORIG_DCID | TP_STATELESS_RESET_TOKEN | TP_PREFERRED_ADDRESS | TP_RETRY_SCID)
            {
                return Err(TransportErrorCode::TRANSPORT_PARAMETER_ERROR);
            }
            let (len, n2) = VarInt::decode(bytes).ok_or(TransportErrorCode::TRANSPORT_PARAMETER_ERROR)?;
            bytes = bytes.get(n2..).ok_or(TransportErrorCode::TRANSPORT_PARAMETER_ERROR)?;
            // Both varints have been consumed, so the two-byte minimum holds.
            *seen_ids.get_mut(seen_count).ok_or(TransportErrorCode::TRANSPORT_PARAMETER_ERROR)? = id_val;
            seen_count = seen_count.checked_add(1).ok_or(TransportErrorCode::TRANSPORT_PARAMETER_ERROR)?;
            let Ok(len_u) = usize::try_from(len.into_inner()) else {
                return Err(TransportErrorCode::TRANSPORT_PARAMETER_ERROR);
            };
            let val = bytes.get(..len_u).ok_or(TransportErrorCode::TRANSPORT_PARAMETER_ERROR)?;
            bytes = bytes.get(len_u..).ok_or(TransportErrorCode::TRANSPORT_PARAMETER_ERROR)?;

            let read_vi = |b: &[u8]| -> Result<u64, TransportErrorCode> {
                let (v, used) =
                    VarInt::decode(b).ok_or(TransportErrorCode::TRANSPORT_PARAMETER_ERROR)?;
                if used != b.len() {
                    return Err(TransportErrorCode::TRANSPORT_PARAMETER_ERROR);
                }
                Ok(v.into_inner())
            };

            match id_val {
                TP_ORIG_DCID => {
                    tp.orig_dcid = Some(
                        ConnectionId::from_slice(val)
                            .ok_or(TransportErrorCode::TRANSPORT_PARAMETER_ERROR)?,
                    );
                }
                TP_MAX_IDLE_TIMEOUT => tp.max_idle_timeout_ms = read_vi(val)?,
                TP_STATELESS_RESET_TOKEN => {
                    let Ok(token) = <[u8; 16]>::try_from(val) else {
                        return Err(TransportErrorCode::TRANSPORT_PARAMETER_ERROR);
                    };
                    tp.stateless_reset_token = Some(StatelessResetToken(token));
                }
                TP_DISABLE_ACTIVE_MIGRATION => {
                    if !val.is_empty() {
                        return Err(TransportErrorCode::TRANSPORT_PARAMETER_ERROR);
                    }
                }
                TP_ACTIVE_CID_LIMIT => {
                    let limit = read_vi(val)?;
                    if limit < MIN_ACTIVE_CID_LIMIT {
                        return Err(TransportErrorCode::TRANSPORT_PARAMETER_ERROR);
                    }
                    tp.active_connection_id_limit = limit;
                }
                TP_PREFERRED_ADDRESS => {
                    // IPv4 + port, IPv6 + port, CID length and CID, reset token.
                    let cid_len = usize::from(*val.get(24)
                        .ok_or(TransportErrorCode::TRANSPORT_PARAMETER_ERROR)?);
                    if !(1..=MAX_CID_LEN).contains(&cid_len) || cid_len.checked_add(41) != Some(val.len()) {
                        return Err(TransportErrorCode::TRANSPORT_PARAMETER_ERROR);
                    }
                }
                TP_RETRY_SCID => {
                    retry_scid = Some(
                        ConnectionId::from_slice(val)
                            .ok_or(TransportErrorCode::TRANSPORT_PARAMETER_ERROR)?,
                    );
                }
                TP_MAX_UDP_PAYLOAD => {
                    let v = read_vi(val)?;
                    if v < 1200 {
                        return Err(TransportErrorCode::TRANSPORT_PARAMETER_ERROR);
                    }
                    tp.max_udp_payload_size = v;
                }
                TP_INITIAL_MAX_DATA => tp.initial_max_data = read_vi(val)?,
                TP_INITIAL_MAX_STREAM_DATA_BIDI_LOCAL => {
                    tp.initial_max_stream_data_bidi_local = read_vi(val)?;
                }
                TP_INITIAL_MAX_STREAM_DATA_BIDI_REMOTE => {
                    tp.initial_max_stream_data_bidi_remote = read_vi(val)?;
                }
                TP_INITIAL_MAX_STREAM_DATA_UNI => tp.initial_max_stream_data_uni = read_vi(val)?,
                TP_INITIAL_MAX_STREAMS_BIDI => {
                    let v = read_vi(val)?;
                    if v > MAX_STREAM_COUNT {
                        return Err(TransportErrorCode::TRANSPORT_PARAMETER_ERROR);
                    }
                    tp.initial_max_streams_bidi = v;
                }
                TP_INITIAL_MAX_STREAMS_UNI => {
                    let v = read_vi(val)?;
                    if v > MAX_STREAM_COUNT {
                        return Err(TransportErrorCode::TRANSPORT_PARAMETER_ERROR);
                    }
                    tp.initial_max_streams_uni = v;
                }
                TP_ACK_DELAY_EXPONENT => {
                    let v = read_vi(val)?;
                    if v > 20 {
                        return Err(TransportErrorCode::TRANSPORT_PARAMETER_ERROR);
                    }
                    tp.ack_delay_exponent = v;
                }
                TP_MAX_ACK_DELAY => {
                    let v = read_vi(val)?;
                    if v >= (1u64 << 14) {
                        return Err(TransportErrorCode::TRANSPORT_PARAMETER_ERROR);
                    }
                    tp.max_ack_delay_ms = v;
                }
                TP_INITIAL_SCID => {
                    tp.initial_scid = Some(
                        ConnectionId::from_slice(val)
                            .ok_or(TransportErrorCode::TRANSPORT_PARAMETER_ERROR)?,
                    );
                }
                TP_MAX_DATAGRAM_FRAME_SIZE => tp.max_datagram_frame_size = Some(read_vi(val)?),
                _ => {
                    // Ignore unknown transport parameters per RFC 9000 §18.1.
                }
            }
        }
        let ids = seen_ids.get_mut(..seen_count).ok_or(TransportErrorCode::TRANSPORT_PARAMETER_ERROR)?;
        ids.sort_unstable();
        // RFC 9000 §7.3 requires presence exactly when a Retry was accepted.
        // A zero-length CID remains distinct from an absent parameter.
        if (local_side.is_some() && retry_scid != expected_retry_scid)
            || (tp.initial_scid == Some(ConnectionId::empty()) && ids.contains(&TP_PREFERRED_ADDRESS))
            || ids.windows(2).any(|pair| pair.first() == pair.last())
        {
            return Err(TransportErrorCode::TRANSPORT_PARAMETER_ERROR);
        }
        Ok(tp)
    }

    /// Validate peer-role and CID transport parameter requirements (RFC 9000 §7.3 & §18.2).
    pub fn validate_for_peer(
        &self,
        local_side: Side,
        expected_peer_scid: ConnectionId,
        expected_orig_dcid: ConnectionId,
    ) -> Result<(), TransportErrorCode> {
        if self.initial_scid != Some(expected_peer_scid) {
            return Err(TransportErrorCode::TRANSPORT_PARAMETER_ERROR);
        }
        match local_side {
            Side::Client => {
                // Server MUST echo original_destination_connection_id matching client's initial DCID.
                if self.orig_dcid != Some(expected_orig_dcid)
                    || (expected_peer_scid.is_empty() && self.stateless_reset_token.is_some())
                {
                    return Err(TransportErrorCode::TRANSPORT_PARAMETER_ERROR);
                }
            }
            Side::Server => {
                // Both parameters are server-only.
                if self.orig_dcid.is_some() || self.stateless_reset_token.is_some() {
                    return Err(TransportErrorCode::TRANSPORT_PARAMETER_ERROR);
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod transport_parameter_tests {
    use super::{ConnectionId, Side, TransportParams};
    use crate::{must_ok, must_some};

    #[test]
    fn retry_scid_must_match_accepted_retry() {
        let cid = ConnectionId::from_slice(&[42]);
        let raw = &[0x10, 1, 42];
        assert!(TransportParams::decode_for_peer(raw, Side::Client, cid).is_ok());
        assert!(TransportParams::decode_for_peer(raw, Side::Server, cid).is_err());
        assert!(TransportParams::decode_for_peer(raw, Side::Client, None).is_err());
        assert!(TransportParams::decode_for_peer(&[], Side::Client, cid).is_err());
        assert!(TransportParams::decode_for_peer(&[0x10, 1, 43], Side::Client, cid).is_err());
        assert!(TransportParams::decode_for_peer(
            &[0x10, 1, 42, 0x40, 0x10, 1, 42], Side::Client, cid,
        ).is_err());
        assert!(TransportParams::decode_for_peer(
            &[0x10, 0], Side::Client, Some(ConnectionId::empty()),
        ).is_ok());
    }

    #[test]
    fn zero_length_server_cid_forbids_preferred_address_in_either_order() {
        let mut raw = [0u8; 46];
        raw[..2].copy_from_slice(&[0x0d, 42]);
        raw[26] = 1;
        raw[44] = 0x0f;
        assert!(TransportParams::decode(&raw[..44]).is_ok());
        assert!(TransportParams::decode(&raw).is_err());
        raw.rotate_right(2);
        assert!(TransportParams::decode(&raw).is_err());
    }

    #[test]
    fn zero_rtt_remembers_active_cid_limit() {
        let defaults = must_ok(TransportParams::decode_remembered(&[]), "default parameters");
        assert_eq!(defaults.active_connection_id_limit, 2);
        let mut tp = must_ok(TransportParams::decode_remembered(&[0x0e, 1, 7]), "CID limit");
        assert_eq!(tp.active_connection_id_limit, 7);
        let mut buf = [0u8; 128];
        let len = must_some(tp.encode(&mut buf), "parameters fit");
        let decoded = must_ok(TransportParams::decode(&buf[..len]), "decode CID limit");
        assert_eq!(decoded.active_connection_id_limit, 7);
        tp.active_connection_id_limit = 1;
        assert!(tp.encode(&mut buf).is_none());
    }

    #[test]
    fn zero_rtt_remembers_flow_control_without_cids_or_ack_settings() {
        let tp = must_ok(TransportParams::decode_remembered(&[
            0, 1, 42, 0x0f, 1, 43, 0x10, 1, 44, 0x0a, 1, 2, 0x0b, 1, 13, 4, 1, 47,
        ]), "remembered flow control");
        assert_eq!(tp.orig_dcid, None);
        assert_eq!(tp.initial_scid, None);
        assert_eq!(tp.ack_delay_exponent, 3);
        assert_eq!(tp.max_ack_delay_ms, 25);
        assert_eq!(tp.initial_max_data, 47);
    }
}

// ---------------------------------------------------------------------------
// RFC 9000 §19 + RFC 9221 QUIC Frames
// ---------------------------------------------------------------------------

pub const FRAME_PADDING: u64 = 0x00;
pub const FRAME_PING: u64 = 0x01;
pub const FRAME_ACK: u64 = 0x02;
pub const FRAME_ACK_ECN: u64 = 0x03;
pub const FRAME_RESET_STREAM: u64 = 0x04;
pub const FRAME_STOP_SENDING: u64 = 0x05;
pub const FRAME_CRYPTO: u64 = 0x06;
pub const FRAME_NEW_TOKEN: u64 = 0x07;
pub const FRAME_STREAM_BASE: u64 = 0x08;
pub const FRAME_MAX_DATA: u64 = 0x10;
pub const FRAME_MAX_STREAM_DATA: u64 = 0x11;
pub const FRAME_MAX_STREAMS_BIDI: u64 = 0x12;
pub const FRAME_MAX_STREAMS_UNI: u64 = 0x13;
pub const FRAME_DATA_BLOCKED: u64 = 0x14;
pub const FRAME_STREAM_DATA_BLOCKED: u64 = 0x15;
pub const FRAME_STREAMS_BLOCKED_BIDI: u64 = 0x16;
pub const FRAME_STREAMS_BLOCKED_UNI: u64 = 0x17;
pub const FRAME_NEW_CONNECTION_ID: u64 = 0x18;
pub const FRAME_RETIRE_CONNECTION_ID: u64 = 0x19;
pub const FRAME_PATH_CHALLENGE: u64 = 0x1a;
pub const FRAME_PATH_RESPONSE: u64 = 0x1b;
pub const FRAME_CONNECTION_CLOSE_TRANSPORT: u64 = 0x1c;
pub const FRAME_CONNECTION_CLOSE_APP: u64 = 0x1d;
pub const FRAME_HANDSHAKE_DONE: u64 = 0x1e;
pub const FRAME_DATAGRAM_NO_LEN: u64 = 0x30;
pub const FRAME_DATAGRAM_LEN: u64 = 0x31;

/// Decoded QUIC `ACK` frame ranges (inclusive `[start, end]` pairs, descending).
#[derive(Debug)]
pub struct AckFrame<'a> {
    pub largest: u64,
    pub delay: u64,
    pub ranges: Buffer<'a, (u64, u64)>,
}

/// Decoded QUIC frame (RFC 9000 §19 + RFC 9221).
pub enum Frame<'a, 'alloc> {
    Padding,
    Ping,
    Ack(AckFrame<'alloc>),
    ResetStream { id: StreamId, error_code: VarInt, final_size: u64 },
    StopSending { id: StreamId, error_code: VarInt },
    Crypto { offset: u64, data: &'a [u8] },
    NewToken(&'a [u8]),
    Stream { id: StreamId, offset: u64, fin: bool, data: &'a [u8] },
    MaxData(u64),
    MaxStreamData { id: StreamId, limit: u64 },
    MaxStreams { dir: Dir, limit: u64 },
    DataBlocked(u64),
    StreamDataBlocked { id: StreamId, limit: u64 },
    StreamsBlocked { dir: Dir, limit: u64 },
    NewConnectionId { seq: u64, retire_prior_to: u64, cid: ConnectionId },
    RetireConnectionId(u64),
    PathChallenge([u8; 8]),
    PathResponse([u8; 8]),
    ConnectionCloseTransport { error_code: TransportErrorCode, frame_type: u64, reason: &'a [u8] },
    ConnectionCloseApp { error_code: VarInt, reason: &'a [u8] },
    HandshakeDone,
    Datagram { data: &'a [u8], encoded_len: usize },
}

// NEW_TOKEN carries a bearer credential. CRYPTO and STREAM can carry
// tickets and application secrets, so log metadata only for opaque data.
impl core::fmt::Debug for Frame<'_, '_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Padding => f.write_str("Padding"),
            Self::Ping => f.write_str("Ping"),
            Self::Ack(ack) => f.debug_tuple("Ack").field(ack).finish(),
            Self::ResetStream { id, error_code, final_size } =>
                write!(f, "ResetStream({id:?}, {error_code:?}, {final_size})"),
            Self::StopSending { id, error_code } => write!(f, "StopSending({id:?}, {error_code:?})"),
            Self::Crypto { offset, data } => write!(f, "Crypto(offset={offset}, len={})", data.len()),
            Self::NewToken(_) => f.write_str("NewToken([REDACTED])"),
            Self::Stream { id, offset, fin, data } =>
                write!(f, "Stream({id:?}, offset={offset}, fin={fin}, len={})", data.len()),
            Self::MaxData(limit) => write!(f, "MaxData({limit})"),
            Self::MaxStreamData { id, limit } => write!(f, "MaxStreamData({id:?}, {limit})"),
            Self::MaxStreams { dir, limit } => write!(f, "MaxStreams({dir:?}, {limit})"),
            Self::DataBlocked(limit) => write!(f, "DataBlocked({limit})"),
            Self::StreamDataBlocked { id, limit } => write!(f, "StreamDataBlocked({id:?}, {limit})"),
            Self::StreamsBlocked { dir, limit } => write!(f, "StreamsBlocked({dir:?}, {limit})"),
            Self::NewConnectionId { seq, retire_prior_to, cid } =>
                write!(f, "NewConnectionId({seq}, {retire_prior_to}, {cid:?})"),
            Self::RetireConnectionId(seq) => write!(f, "RetireConnectionId({seq})"),
            Self::PathChallenge(_) => f.write_str("PathChallenge([REDACTED])"),
            Self::PathResponse(_) => f.write_str("PathResponse([REDACTED])"),
            Self::ConnectionCloseTransport { error_code, frame_type, .. } =>
                write!(f, "ConnectionCloseTransport({error_code:?}, {frame_type})"),
            Self::ConnectionCloseApp { error_code, .. } => write!(f, "ConnectionCloseApp({error_code:?})"),
            Self::HandshakeDone => f.write_str("HandshakeDone"),
            Self::Datagram { encoded_len, .. } => write!(f, "Datagram(encoded_len={encoded_len})"),
        }
    }
}

impl Frame<'_, '_> {
    /// Whether this frame is ack-eliciting (RFC 9000 §13.2.1: everything except PADDING, ACK, CONNECTION_CLOSE).
    #[inline]
    #[must_use]
    pub const fn is_ack_eliciting(&self) -> bool {
        !matches!(
            self,
            Self::Padding
                | Self::Ack(_)
                | Self::ConnectionCloseTransport { .. }
                | Self::ConnectionCloseApp { .. }
        )
    }
}

// Both CRYPTO and STREAM constrain the end offset to the QUIC varint domain.
fn frame_data_len(offset: u64, data: &[u8]) -> Result<u64, TransportFailure> {
    let len = u64::try_from(data.len()).map_err(TransportFailure::FrameLength)?;
    if offset.checked_add(len).is_some_and(|end| end <= VARINT_MAX) {
        Ok(len)
    } else {
        Err(TransportErrorCode::FRAME_ENCODING_ERROR.into())
    }
}

/// Decode one QUIC frame from `bytes`, returning `(frame, bytes_consumed)`.
/// This interface reports the wire code. Use [`decode_frame_detailed`] to
/// retain allocation and length conversion errors.
pub fn decode_frame<'a, 'alloc>(
    bytes: &'a [u8],
    alloc: SharedAlloc<'alloc>,
) -> Result<(Frame<'a, 'alloc>, usize), TransportErrorCode> {
    match decode_frame_detailed(bytes, alloc) {
        Ok(decoded) => Ok(decoded),
        Err(failure) => Err(failure.code()),
    }
}

/// Decode one frame, preserving the cause of local failures alongside protocol errors.
pub fn decode_frame_detailed<'a, 'alloc>(
    bytes: &'a [u8],
    alloc: SharedAlloc<'alloc>,
) -> Result<(Frame<'a, 'alloc>, usize), TransportFailure> {
    let mut pos = 0usize;
    if bytes.len() > MAX_UDP_PAYLOAD {
        return Err(TransportErrorCode::FRAME_ENCODING_ERROR.into());
    }
    let take_vi = |pos: &mut usize| -> Result<VarInt, TransportErrorCode> {
        let slice = bytes.get(*pos..).ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?;
        let (v, n) = VarInt::decode(slice).ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?;
        *pos = pos.checked_add(n).ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?;
        Ok(v)
    };
    let take_bytes = |pos: &mut usize, len: usize| -> Result<&'a [u8], TransportFailure> {
        let end = pos.checked_add(len).ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?;
        let slice = bytes.get(*pos..end).ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?;
        *pos = end;
        Ok(slice)
    };

    let take_vector = |pos: &mut usize| {
        let len = usize::try_from(take_vi(pos)?.into_inner()).map_err(TransportFailure::FrameLength)?;
        take_bytes(pos, len)
    };

    // RFC 9000 §12.4 requires the shortest encoding only for the frame type.
    let frame_type = take_vi(&mut pos)?;
    if pos != frame_type.encoded_len() {
        return Err(TransportErrorCode::FRAME_ENCODING_ERROR.into());
    }
    let ty = frame_type.into_inner();
    match ty {
        FRAME_PADDING => {
            while bytes.get(pos) == Some(&0x00) {
                pos = pos.checked_add(1).ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?;
            }
            Ok((Frame::Padding, pos))
        }
        FRAME_PING => Ok((Frame::Ping, pos)),
        FRAME_ACK | FRAME_ACK_ECN => {
            let largest = take_vi(&mut pos)?.into_inner();
            let delay = take_vi(&mut pos)?.into_inner();
            let range_count = take_vi(&mut pos)?.into_inner();
            let first_range = take_vi(&mut pos)?.into_inner();
            // RFC 9000 §19.3 excludes the first range from the count. Bound
            // allocation by the actual frame bytes (at most MAX_UDP_PAYLOAD).
            // Each additional range needs two bytes and two packet numbers.
            let mut smallest = largest.checked_sub(first_range)
                .ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?;
            let min_bytes = range_count.checked_mul(2).ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?;
            let remaining = bytes.len().checked_sub(pos).ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?;
            let needed = usize::try_from(min_bytes).map_err(TransportFailure::FrameLength)?;
            // ACK_ECN also needs three counters, at least one byte each.
            let tail = if ty == FRAME_ACK_ECN { 3 } else { 0 };
            if min_bytes > smallest || needed.saturating_add(tail) > remaining {
                return Err(TransportErrorCode::FRAME_ENCODING_ERROR.into());
            }
            let count = needed / 2;
            let capacity = count.checked_add(1).ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?;
            let mut ranges = Buffer::new(alloc);
            ranges.try_reserve(capacity)?;
            ranges.try_push((smallest, largest))?;
            for _ in 0..range_count {
                let gap = take_vi(&mut pos)?.into_inner();
                let ack_len = take_vi(&mut pos)?.into_inner();
                let gap_plus = gap.checked_add(2).ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?;
                let range_end =
                    smallest.checked_sub(gap_plus).ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?;
                let range_start =
                    range_end.checked_sub(ack_len).ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?;
                ranges.try_push((range_start, range_end))?;
                smallest = range_start;
            }
            if ty == FRAME_ACK_ECN {
                let _ect0 = take_vi(&mut pos)?;
                let _ect1 = take_vi(&mut pos)?;
                let _ce = take_vi(&mut pos)?;
            }
            Ok((Frame::Ack(AckFrame { largest, delay, ranges }), pos))
        }
        FRAME_RESET_STREAM => {
            let id = StreamId::from(take_vi(&mut pos)?);
            let error_code = take_vi(&mut pos)?;
            let final_size = take_vi(&mut pos)?.into_inner();
            Ok((Frame::ResetStream { id, error_code, final_size }, pos))
        }
        FRAME_STOP_SENDING => {
            let id = StreamId::from(take_vi(&mut pos)?);
            let error_code = take_vi(&mut pos)?;
            Ok((Frame::StopSending { id, error_code }, pos))
        }
        FRAME_CRYPTO => {
            let offset = take_vi(&mut pos)?.into_inner();
            let data = take_vector(&mut pos)?;
            frame_data_len(offset, data)?;
            Ok((Frame::Crypto { offset, data }, pos))
        }
        FRAME_NEW_TOKEN => {
            let tok = take_vector(&mut pos)?;
            if tok.is_empty() {
                return Err(TransportErrorCode::FRAME_ENCODING_ERROR.into());
            }
            Ok((Frame::NewToken(tok), pos))
        }
        0x08..=0x0f => {
            let has_off = (ty & 0x04) != 0;
            let has_len = (ty & 0x02) != 0;
            let fin = (ty & 0x01) != 0;
            let id = StreamId::from(take_vi(&mut pos)?);
            let offset = if has_off { take_vi(&mut pos)?.into_inner() } else { 0 };
            let data = if has_len {
                take_vector(&mut pos)?
            } else {
                let rem = bytes.len().checked_sub(pos).ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?;
                take_bytes(&mut pos, rem)?
            };
            frame_data_len(offset, data)?;
            Ok((Frame::Stream { id, offset, fin, data }, pos))
        }
        FRAME_MAX_DATA => Ok((Frame::MaxData(take_vi(&mut pos)?.into_inner()), pos)),
        FRAME_MAX_STREAM_DATA => {
            let id = StreamId::from(take_vi(&mut pos)?);
            let limit = take_vi(&mut pos)?.into_inner();
            Ok((Frame::MaxStreamData { id, limit }, pos))
        }
        FRAME_DATA_BLOCKED => Ok((Frame::DataBlocked(take_vi(&mut pos)?.into_inner()), pos)),
        FRAME_STREAM_DATA_BLOCKED => {
            let id = StreamId::from(take_vi(&mut pos)?);
            let limit = take_vi(&mut pos)?.into_inner();
            Ok((Frame::StreamDataBlocked { id, limit }, pos))
        }
        FRAME_MAX_STREAMS_BIDI | FRAME_MAX_STREAMS_UNI
        | FRAME_STREAMS_BLOCKED_BIDI | FRAME_STREAMS_BLOCKED_UNI => {
            let limit = take_vi(&mut pos)?.into_inner();
            if limit > MAX_STREAM_COUNT {
                return Err(TransportErrorCode::FRAME_ENCODING_ERROR.into());
            }
            let dir = if matches!(ty, FRAME_MAX_STREAMS_BIDI | FRAME_STREAMS_BLOCKED_BIDI) {
                Dir::Bi
            } else {
                Dir::Uni
            };
            let frame = if matches!(ty, FRAME_MAX_STREAMS_BIDI | FRAME_MAX_STREAMS_UNI) {
                Frame::MaxStreams { dir, limit }
            } else {
                Frame::StreamsBlocked { dir, limit }
            };
            Ok((frame, pos))
        }
        FRAME_NEW_CONNECTION_ID => {
            let seq = take_vi(&mut pos)?.into_inner();
            let retire_prior_to = take_vi(&mut pos)?.into_inner();
            if retire_prior_to > seq {
                return Err(TransportErrorCode::FRAME_ENCODING_ERROR.into());
            }
            let cid_len = usize::from(*take_bytes(&mut pos, 1)?.first()
                .ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?);
            if !(1..=MAX_CID_LEN).contains(&cid_len) {
                return Err(TransportErrorCode::FRAME_ENCODING_ERROR.into());
            }
            let cid_bytes = take_bytes(&mut pos, cid_len)?;
            let cid =
                ConnectionId::from_slice(cid_bytes).ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?;
            let _token = take_bytes(&mut pos, 16)?;
            Ok((Frame::NewConnectionId { seq, retire_prior_to, cid }, pos))
        }
        FRAME_RETIRE_CONNECTION_ID => {
            let seq = take_vi(&mut pos)?.into_inner();
            Ok((Frame::RetireConnectionId(seq), pos))
        }
        FRAME_PATH_CHALLENGE | FRAME_PATH_RESPONSE => {
            let Ok(data) = <[u8; 8]>::try_from(take_bytes(&mut pos, 8)?) else {
                return Err(TransportErrorCode::FRAME_ENCODING_ERROR.into());
            };
            let frame = if ty == FRAME_PATH_CHALLENGE { Frame::PathChallenge(data) } else { Frame::PathResponse(data) };
            Ok((frame, pos))
        }
        FRAME_CONNECTION_CLOSE_TRANSPORT => {
            let error_code = TransportErrorCode(take_vi(&mut pos)?.into_inner());
            let frame_type = take_vi(&mut pos)?.into_inner();
            let reason = take_vector(&mut pos)?;
            Ok((Frame::ConnectionCloseTransport { error_code, frame_type, reason }, pos))
        }
        FRAME_CONNECTION_CLOSE_APP => {
            let error_code = take_vi(&mut pos)?;
            let reason = take_vector(&mut pos)?;
            Ok((Frame::ConnectionCloseApp { error_code, reason }, pos))
        }
        FRAME_HANDSHAKE_DONE => Ok((Frame::HandshakeDone, pos)),
        FRAME_DATAGRAM_NO_LEN => {
            let rem = bytes.len().checked_sub(pos).ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?;
            let data = take_bytes(&mut pos, rem)?;
            Ok((Frame::Datagram { data, encoded_len: pos }, pos))
        }
        FRAME_DATAGRAM_LEN => {
            let data = take_vector(&mut pos)?;
            Ok((Frame::Datagram { data, encoded_len: pos }, pos))
        }
        _ => Err(TransportErrorCode::FRAME_ENCODING_ERROR.into()),
    }
}

// ---------------------------------------------------------------------------
// Frame Encoders
// ---------------------------------------------------------------------------

impl Buffer<'_, u8> {
    /// Append an ACK for sorted, disjoint, nonadjacent ranges. An invalid range
    /// in the emitted subset leaves the output unchanged.
    pub fn put_ack(&mut self, ranges_asc: &[(u64, u64)], delay: u64) -> Result<(), TransportFailure> {
        // Emit up to 32 highest ACK ranges in descending order (RFC 9000 §19.3).
        let mut selected = ranges_asc.iter().rev().take(32);
        let invalid = TransportErrorCode::FRAME_ENCODING_ERROR;
        let &(first_start, largest) = selected.next().ok_or(invalid)?;
        let first_range = largest.checked_sub(first_start).ok_or(invalid)?;
        let extra = u64::try_from(selected.len())?;
        let start = self.len();
        append_frame(self, &[FRAME_ACK, largest, delay, extra, first_range], &[])?;
        let mut prev_smallest = first_start;
        for &(r_start, r_end) in selected {
            let gap = prev_smallest.checked_sub(r_end).and_then(|d| d.checked_sub(2));
            let (Some(gap), Some(len)) = (gap, r_end.checked_sub(r_start)) else {
                self.truncate(start);
                return Err(invalid.into());
            };
            if let Err(error) = append_frame(self, &[gap, len], &[]) {
                self.truncate(start);
                return Err(error);
            }
            prev_smallest = r_start;
        }
        Ok(())
    }

    pub fn put_crypto(&mut self, offset: u64, data: &[u8]) -> Result<(), TransportFailure> {
        let len = frame_data_len(offset, data)?;
        append_frame(self, &[FRAME_CRYPTO, offset, len], data)
    }

    pub fn put_stream(&mut self, id: StreamId, offset: u64, fin: bool, data: &[u8]) -> Result<(), TransportFailure> {
        let len = frame_data_len(offset, data)?;
        // Always include OFF (when > 0) and LEN bit so multiple frames can share one packet.
        let ty = FRAME_STREAM_BASE | 0x02 | u64::from(fin);
        if offset > 0 {
            append_frame(self, &[ty | 0x04, u64::from(id), offset, len], data)
        } else {
            append_frame(self, &[ty, u64::from(id), len], data)
        }
    }

    pub fn put_reset_stream(&mut self, id: StreamId, error_code: VarInt, final_size: u64) -> Result<(), TransportFailure> {
        append_frame(self, &[FRAME_RESET_STREAM, u64::from(id), error_code.into_inner(), final_size], &[])
    }

    pub fn put_stop_sending(&mut self, id: StreamId, error_code: VarInt) -> Result<(), TransportFailure> {
        append_frame(self, &[FRAME_STOP_SENDING, u64::from(id), error_code.into_inner()], &[])
    }

    pub fn put_max_data(&mut self, limit: u64) -> Result<(), TransportFailure> {
        append_frame(self, &[FRAME_MAX_DATA, limit], &[])
    }

    pub fn put_max_stream_data(&mut self, id: StreamId, limit: u64) -> Result<(), TransportFailure> {
        append_frame(self, &[FRAME_MAX_STREAM_DATA, u64::from(id), limit], &[])
    }

    pub fn put_max_streams(&mut self, dir: Dir, limit: u64) -> Result<(), TransportFailure> {
        if limit > MAX_STREAM_COUNT {
            return Err(TransportErrorCode::FRAME_ENCODING_ERROR.into());
        }
        let ty = match dir {
            Dir::Bi => FRAME_MAX_STREAMS_BIDI,
            Dir::Uni => FRAME_MAX_STREAMS_UNI,
        };
        append_frame(self, &[ty, limit], &[])
    }

    pub fn put_connection_close_transport(&mut self, code: TransportErrorCode, reason: &[u8]) -> Result<(), TransportFailure> {
        let len = u64::try_from(reason.len()).map_err(TransportFailure::FrameLength)?;
        append_frame(self, &[FRAME_CONNECTION_CLOSE_TRANSPORT, code.into_inner(), 0, len], reason)
    }

    pub fn put_connection_close_app(&mut self, code: VarInt, reason: &[u8]) -> Result<(), TransportFailure> {
        let len = u64::try_from(reason.len()).map_err(TransportFailure::FrameLength)?;
        append_frame(self, &[FRAME_CONNECTION_CLOSE_APP, code.into_inner(), len], reason)
    }

    pub fn put_datagram(&mut self, data: &[u8]) -> Result<(), TransportFailure> {
        let len = u64::try_from(data.len()).map_err(TransportFailure::FrameLength)?;
        append_frame(self, &[FRAME_DATAGRAM_LEN, len], data)
    }
}

fn append_varint(out: &mut Buffer<'_, u8>, vi: VarInt) -> Result<(), TransportFailure> {
    let mut buf = [0u8; 8];
    let n = vi.encode(&mut buf).ok_or(TransportErrorCode::INTERNAL_ERROR)?;
    out.try_extend_from_slice(buf.get(..n).ok_or(TransportErrorCode::INTERNAL_ERROR)?)?;
    Ok(())
}

/// Append a QUIC integer. Out-of-domain inputs leave the output unchanged.
pub fn put_varint(out: &mut Buffer<'_, u8>, v: u64) -> Result<(), TransportFailure> {
    append_frame(out, &[v], &[])
}

// Roll back a partial frame if an integer is out of range or storage is unavailable.
fn append_frame(out: &mut Buffer<'_, u8>, fields: &[u64], data: &[u8]) -> Result<(), TransportFailure> {
    let invalid = TransportErrorCode::FRAME_ENCODING_ERROR;
    // Reject invalid fields and oversized frames before allocating any output.
    let mut total = data.len();
    for &field in fields {
        let Ok(vi) = VarInt::from_u64(field) else {
            return Err(invalid.into());
        };
        total = total.saturating_add(vi.encoded_len());
    }
    if total > MAX_UDP_PAYLOAD {
        return Err(invalid.into());
    }
    out.try_reserve(total)?;
    let start = out.len();
    for &field in fields {
        let Ok(vi) = VarInt::from_u64(field) else {
            out.truncate(start);
            return Err(invalid.into());
        };
        if let Err(error) = append_varint(out, vi) {
            out.truncate(start);
            return Err(error);
        }
    }
    if let Err(error) = out.try_extend_from_slice(data) {
        out.truncate(start);
        return Err(error.into());
    }
    Ok(())
}
