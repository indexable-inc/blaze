//! RFC 9000 §17–19, RFC 9001 §5.4, and RFC 9221 QUIC packet header, transport parameter, and frame codecs.

#![blaze::sans_io]

use blaze_own::{SharedAlloc, Vec};
use blaze_tls::{AEAD_TAG_LEN, MAX_QUIC_TRANSPORT_PARAMS_LEN, QuicPacketKeys};

use crate::config::TransportConfig;
use crate::types::{ConnectionId, Dir, MAX_CID_LEN, Side, StreamId, TransportErrorCode};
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

/// Inspect the leading packet header inside `datagram` (`local_cid_len` is used only for Short headers).
///
/// Enforces the RFC 9000 §17.2/§17.3 Fixed Bit (`0x40`) for QUIC v1 Long and Short headers.
pub fn inspect_packet(datagram: &[u8], local_cid_len: usize) -> Result<PacketHeader, ()> {
    let &first = datagram.first().ok_or(())?;
    if first & 0x80 != 0 {
        // Long header (RFC 9000 §17.2)
        if datagram.len() < 7 {
            return Err(());
        }
        let version = u32::from_be_bytes([datagram[1], datagram[2], datagram[3], datagram[4]]);
        // Only interpret version-specific bits for QUIC v1.
        if version == QUIC_VERSION_1 && (first & 0x40) == 0 {
            return Err(());
        }
        let ty = LongPacketType::from_bits((first >> 4) & 0x03);
        let mut pos = 5usize;

        let dcid_len = usize::from(*datagram.get(pos).ok_or(())?);
        pos += 1;
        let dcid_slice = datagram.get(pos..pos + dcid_len).ok_or(())?;
        let dcid = ConnectionId::from_slice(dcid_slice).ok_or(())?;
        pos += dcid_len;

        let scid_len = usize::from(*datagram.get(pos).ok_or(())?);
        pos += 1;
        let scid_slice = datagram.get(pos..pos + scid_len).ok_or(())?;
        let scid = ConnectionId::from_slice(scid_slice).ok_or(())?;
        pos += scid_len;

        if version != QUIC_VERSION_1 || ty == LongPacketType::Retry {
            let remaining = datagram.len() - pos;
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
        let payload_len = usize::try_from(pkt_len.into_inner()).map_err(|_| ())?;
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
        let dcid = ConnectionId::from_slice(&datagram[1..pn_offset]).ok_or(())?;
        Ok(PacketHeader::Short { dcid, pn_offset, packet_end: datagram.len() })
    }
}

fn read_token(packet: &[u8], pos: usize) -> Result<(&[u8], usize), ()> {
    let (len, n) = VarInt::decode(packet.get(pos..).ok_or(())?).ok_or(())?;
    let start = pos.checked_add(n).ok_or(())?;
    let end = start.checked_add(usize::try_from(len.into_inner()).map_err(|_| ())?).ok_or(())?;
    Ok((packet.get(start..end).ok_or(())?, end))
}

/// Read the token from a v1 Initial identified by `inspect_packet`.
pub(crate) fn initial_token(packet: &[u8]) -> Result<&[u8], ()> {
    let scid_pos = 6 + usize::from(*packet.get(5).ok_or(())?);
    let pos = scid_pos + 1 + usize::from(*packet.get(scid_pos).ok_or(())?);
    let (token, _) = read_token(packet, pos)?;
    Ok(token)
}

/// RFC 9000 Appendix A.3 packet number reconstruction from truncated wire packet number.
/// Invalid inputs or an out-of-space candidate return the first invalid number (2^62).
#[must_use]
pub fn decode_packet_number(largest_pn: Option<u64>, truncated_pn: u64, pn_nbits: u32) -> u64 {
    if !matches!(pn_nbits, 8 | 16 | 24 | 32) {
        return MAX_PACKET_NUMBER + 1;
    }
    let expected_pn = match largest_pn {
        Some(largest) if largest > MAX_PACKET_NUMBER => return MAX_PACKET_NUMBER + 1,
        Some(largest) => largest + 1,
        None => 0,
    };
    let pn_win = 1u64 << pn_nbits;
    if truncated_pn >= pn_win {
        return MAX_PACKET_NUMBER + 1;
    }
    let pn_hwin = pn_win / 2;
    let pn_mask = pn_win - 1;
    let candidate = (expected_pn & !pn_mask) | truncated_pn;
    if candidate + pn_hwin <= expected_pn && candidate < (1u64 << 62) - pn_win {
        candidate + pn_win
    } else if candidate > expected_pn + pn_hwin && candidate >= pn_win {
        candidate - pn_win
    } else {
        candidate.min(MAX_PACKET_NUMBER + 1)
    }
}

/// Failure cause when unprotecting and decrypting a QUIC packet.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OpenPacketError {
    /// AEAD tag or truncation failure (packet is silently ignored per RFC 9001 §5.5).
    DecryptFailed,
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
    let sample_start = pn_offset.checked_add(4).ok_or(OpenPacketError::DecryptFailed)?;
    let sample_end = sample_start.checked_add(16).ok_or(OpenPacketError::DecryptFailed)?;
    if pn_offset == 0 || sample_end > packet.len() {
        return Err(OpenPacketError::DecryptFailed);
    }
    let mut sample = [0u8; 16];
    sample.copy_from_slice(&packet[sample_start..sample_end]);
    let mask = keys.header_protection_mask(sample);

    // Unmask first byte.
    if is_long {
        packet[0] ^= mask[0] & 0x0f;
    } else {
        packet[0] ^= mask[0] & 0x1f;
    }
    let pn_bytes = (packet[0] & 0x03) + 1;
    let pn_len = usize::from(pn_bytes);
    let payload_start = pn_offset.checked_add(pn_len).ok_or(OpenPacketError::DecryptFailed)?;
    if payload_start > packet.len() - AEAD_TAG_LEN {
        return Err(OpenPacketError::DecryptFailed);
    }

    // Unmask packet number bytes.
    let mut trunc_pn = 0u64;
    for i in 0..pn_len {
        packet[pn_offset + i] ^= mask[1 + i];
        trunc_pn = (trunc_pn << 8) | u64::from(packet[pn_offset + i]);
    }
    let pn = decode_packet_number(largest_pn, trunc_pn, u32::from(pn_bytes) * 8);
    if pn > MAX_PACKET_NUMBER {
        // No valid AEAD nonce exists. Unauthenticated input must not close the connection.
        return Err(OpenPacketError::DecryptFailed);
    }

    // Split header (AAD) and ciphertext + tag.
    let ct_end = packet.len() - AEAD_TAG_LEN;
    let mut tag = [0u8; AEAD_TAG_LEN];
    tag.copy_from_slice(&packet[ct_end..]);
    let (aad, rest) = packet.split_at_mut(payload_start);
    let plain_len = ct_end - payload_start;
    keys.open_in_place(pn, aad, &mut rest[..plain_len], &tag)
        .map_err(|_| OpenPacketError::DecryptFailed)?;

    if plain_len == 0 {
        return Err(OpenPacketError::ProtocolViolation);
    }

    // RFC 9000 §17.2 / §17.3: Reserved bits MUST be zero (checked AFTER AEAD succeeds!).
    let reserved_mask = if is_long { 0x0c } else { 0x18 };
    if (aad[0] & reserved_mask) != 0 {
        return Err(OpenPacketError::ProtocolViolation);
    }
    let key_phase = !is_long && (aad[0] & 0x04) != 0;
    Ok(OpenedPacket { pn, key_phase, payload_start, payload_end: ct_end })
}

/// Seal a Long Header QUIC packet (Initial / 0-RTT / Handshake) with 4-byte packet number,
/// AEAD encryption, and RFC 9001 §5.4 header protection, appending it to `out`.
/// An empty payload gets one PADDING frame to satisfy RFC 9000 §12.4.
/// Invalid packet numbers, Retry, and lengths beyond the UDP limit leave `out` unchanged.
pub fn write_long_packet<A: core::alloc::Allocator>(
    ty: LongPacketType,
    dcid: &ConnectionId,
    scid: &ConnectionId,
    pn: u64,
    payload: &[u8],
    pad_to_min_total: usize,
    keys: &QuicPacketKeys,
    out: &mut Vec<u8, A>,
) {
    write_long_packet_with_token(ty, dcid, scid, &[], pn, payload, pad_to_min_total, keys, out);
}

/// Include the Retry token in both the Initial header and the authenticated data.
pub(crate) fn write_long_packet_with_token<A: core::alloc::Allocator>(
    ty: LongPacketType,
    dcid: &ConnectionId,
    scid: &ConnectionId,
    token: &[u8],
    pn: u64,
    payload: &[u8],
    pad_to_min_total: usize,
    keys: &QuicPacketKeys,
    out: &mut Vec<u8, A>,
) {
    if ty == LongPacketType::Retry || pn > MAX_PACKET_NUMBER || pad_to_min_total > 65_527
        || token.len() > 65_527 || (ty != LongPacketType::Initial && !token.is_empty())
    {
        return;
    }
    let Ok(token_len) = u32::try_from(token.len()) else { return };
    let token_len = VarInt::from_u32(token_len);
    let mut header_so_far = 7 + dcid.len() + scid.len();
    if ty == LongPacketType::Initial {
        header_so_far += token_len.encoded_len() + token.len();
    }
    let unpadded = 4 + payload.len() + AEAD_TAG_LEN;
    // Find the smallest legal length including padding. At a varint width
    // transition reducing padding by the full width delta can undershoot.
    if unpadded > 65_527 {
        return;
    }
    let mut field_val = unpadded + usize::from(payload.is_empty());
    let length = loop {
        let Ok(field) = u32::try_from(field_val) else { return };
        let vi = VarInt::from_u32(field);
        let total = header_so_far + vi.encoded_len() + field_val;
        if total >= pad_to_min_total {
            if total > 65_527 {
                return;
            }
            break vi;
        }
        let target = field_val + (pad_to_min_total - total);
        let Ok(target_len) = u32::try_from(target) else { return };
        let wider = VarInt::from_u32(target_len).encoded_len() - vi.encoded_len();
        field_val = target.saturating_sub(wider).max(field_val + 1);
    };
    let pad_len = field_val - unpadded;
    let start = out.len();
    // Byte 0: Form(1) | Fixed(1) | Type(2) | Reserved(00) | PNLen(11 = 4 bytes)
    let first = 0xC0 | ((ty as u8) << 4) | 0x03;
    out.push(first);
    out.extend_from_slice(&QUIC_VERSION_1.to_be_bytes());
    out.push(dcid.wire_len());
    out.extend_from_slice(dcid.as_bytes());
    out.push(scid.wire_len());
    out.extend_from_slice(scid.as_bytes());
    let mut len_buf = [0u8; 8];
    if ty == LongPacketType::Initial {
        let n = token_len.encode(&mut len_buf).expect("8 bytes hold VarInt");
        out.extend_from_slice(&len_buf[..n]);
        out.extend_from_slice(token);
    }
    let lb_n = length.encode(&mut len_buf).expect("8 bytes hold VarInt");
    out.extend_from_slice(&len_buf[..lb_n]);

    let pn_offset = out.len() - start;
    let pn32 = (pn as u32).to_be_bytes();
    out.extend_from_slice(&pn32);
    let payload_offset = out.len() - start;
    out.extend_from_slice(payload);
    for _ in 0..pad_len {
        out.push(0x00); // PADDING frame
    }
    let tag_offset = out.len() - start;
    out.extend_from_slice(&[0u8; AEAD_TAG_LEN]);

    let pkt = &mut out[start..];
    let (aad, rest) = pkt.split_at_mut(payload_offset);
    let body_len = tag_offset - payload_offset;
    let tag = keys.seal_in_place(pn, aad, &mut rest[..body_len]);
    rest[body_len..body_len + AEAD_TAG_LEN].copy_from_slice(&tag);

    // Apply RFC 9001 §5.4 header protection.
    let mut sample = [0u8; 16];
    sample.copy_from_slice(&pkt[pn_offset + 4..pn_offset + 20]);
    let mask = keys.header_protection_mask(sample);
    pkt[0] ^= mask[0] & 0x0f;
    for i in 0..4 {
        pkt[pn_offset + i] ^= mask[1 + i];
    }
}

/// Seal a Short Header (1-RTT) QUIC packet with 4-byte packet number, AEAD encryption,
/// and RFC 9001 §5.4 header protection, appending it to `out`.
/// An empty payload gets one PADDING frame to satisfy RFC 9000 §12.4.
/// Invalid packet numbers and lengths beyond the UDP limit leave `out` unchanged.
pub fn write_short_packet<A: core::alloc::Allocator>(
    dcid: &ConnectionId,
    pn: u64,
    key_phase: bool,
    payload: &[u8],
    keys: &QuicPacketKeys,
    out: &mut Vec<u8, A>,
) {
    let payload: &[u8] = if payload.is_empty() { &[0] } else { payload };
    if pn > MAX_PACKET_NUMBER || 1 + dcid.len() + 4 + payload.len() + AEAD_TAG_LEN > 65_527 {
        return;
    }
    let start = out.len();
    // Byte 0: Form(0) | Fixed(1) | Spin(0) | Reserved(00) | KeyPhase | PNLen(11 = 4 bytes)
    let first = 0x43 | if key_phase { 0x04 } else { 0x00 };
    out.push(first);
    out.extend_from_slice(dcid.as_bytes());
    let pn_offset = out.len() - start;
    let pn32 = (pn as u32).to_be_bytes();
    out.extend_from_slice(&pn32);
    let payload_offset = out.len() - start;
    out.extend_from_slice(payload);
    let tag_offset = out.len() - start;
    out.extend_from_slice(&[0u8; AEAD_TAG_LEN]);

    let pkt = &mut out[start..];
    let (aad, rest) = pkt.split_at_mut(payload_offset);
    let body_len = tag_offset - payload_offset;
    let tag = keys.seal_in_place(pn, aad, &mut rest[..body_len]);
    rest[body_len..body_len + AEAD_TAG_LEN].copy_from_slice(&tag);

    let mut sample = [0u8; 16];
    sample.copy_from_slice(&pkt[pn_offset + 4..pn_offset + 20]);
    let mask = keys.header_protection_mask(sample);
    pkt[0] ^= mask[0] & 0x1f;
    for i in 0..4 {
        pkt[pn_offset + i] ^= mask[1 + i];
    }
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

/// Decoded QUIC transport parameters (RFC 9000 §18.2).
#[derive(Clone, Copy, Debug)]
pub struct TransportParams {
    pub orig_dcid: Option<ConnectionId>,
    pub initial_scid: Option<ConnectionId>,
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
                d.as_millis().min(u128::from(VARINT_MAX + 1)) as u64
            }),
            max_udp_payload_size: max_udp_payload as u64,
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
            *pos += n;
            Some(())
        };
        let put_param_varint = |out: &mut [u8], pos: &mut usize, id: u64, val: u64| -> Option<()> {
            let Ok(vi) = VarInt::from_u64(val) else { return None };
            put_varint(out, pos, id)?;
            put_varint(out, pos, vi.encoded_len() as u64)?;
            put_varint(out, pos, val)
        };
        let put_param_bytes = |out: &mut [u8], pos: &mut usize, id: u64, data: &[u8]| -> Option<()> {
            put_varint(out, pos, id)?;
            put_varint(out, pos, data.len() as u64)?;
            let end = pos.checked_add(data.len())?;
            let dst = out.get_mut(*pos..end)?;
            dst.copy_from_slice(data);
            *pos = end;
            Some(())
        };

        if let Some(orig) = self.orig_dcid {
            put_param_bytes(out, &mut pos, TP_ORIG_DCID, orig.as_bytes())?;
        }
        if self.max_idle_timeout_ms > 0 {
            put_param_varint(out, &mut pos, TP_MAX_IDLE_TIMEOUT, self.max_idle_timeout_ms)?;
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
            bytes = &bytes[n1..];
            let id_val = id.into_inner();
            if local_side == Some(Side::Server)
                && matches!(id_val,
                    TP_ORIG_DCID | TP_STATELESS_RESET_TOKEN | TP_PREFERRED_ADDRESS | TP_RETRY_SCID)
            {
                return Err(TransportErrorCode::TRANSPORT_PARAMETER_ERROR);
            }
            let (len, n2) = VarInt::decode(bytes).ok_or(TransportErrorCode::TRANSPORT_PARAMETER_ERROR)?;
            bytes = &bytes[n2..];
            // Both varints have been consumed, so the two-byte minimum holds.
            seen_ids[seen_count] = id_val;
            seen_count += 1;
            let len_u = usize::try_from(len.into_inner())
                .map_err(|_| TransportErrorCode::TRANSPORT_PARAMETER_ERROR)?;
            if bytes.len() < len_u {
                return Err(TransportErrorCode::TRANSPORT_PARAMETER_ERROR);
            }
            let val = &bytes[..len_u];
            bytes = &bytes[len_u..];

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
                    if val.len() != 16 {
                        return Err(TransportErrorCode::TRANSPORT_PARAMETER_ERROR);
                    }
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
                    if !(1..=MAX_CID_LEN).contains(&cid_len) || val.len() != 25 + cid_len + 16 {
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
        let ids = &mut seen_ids[..seen_count];
        ids.sort_unstable();
        // RFC 9000 §7.3 requires presence exactly when a Retry was accepted.
        // A zero-length CID remains distinct from an absent parameter.
        if (local_side.is_some() && retry_scid != expected_retry_scid)
            || (tp.initial_scid == Some(ConnectionId::empty()) && ids.contains(&TP_PREFERRED_ADDRESS))
            || ids.windows(2).any(|pair| pair[0] == pair[1])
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
                if self.orig_dcid != Some(expected_orig_dcid) {
                    return Err(TransportErrorCode::TRANSPORT_PARAMETER_ERROR);
                }
            }
            Side::Server => {
                // Client MUST NOT send original_destination_connection_id.
                if self.orig_dcid.is_some() {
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
        assert_eq!(TransportParams::decode_remembered(&[]).unwrap().active_connection_id_limit, 2);
        let mut tp = TransportParams::decode_remembered(&[0x0e, 1, 7]).unwrap();
        assert_eq!(tp.active_connection_id_limit, 7);
        let mut buf = [0u8; 128];
        let len = tp.encode(&mut buf).unwrap();
        assert_eq!(TransportParams::decode(&buf[..len]).unwrap().active_connection_id_limit, 7);
        tp.active_connection_id_limit = 1;
        assert!(tp.encode(&mut buf).is_none());
    }

    #[test]
    fn zero_rtt_remembers_flow_control_without_cids_or_ack_settings() {
        let tp = TransportParams::decode_remembered(&[
            0, 1, 42, 0x0f, 1, 43, 0x10, 1, 44, 0x0a, 1, 2, 0x0b, 1, 13, 4, 1, 47,
        ]).unwrap();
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
    pub ranges: Vec<(u64, u64), SharedAlloc<'a>>,
}

/// Decoded QUIC frame (RFC 9000 §19 + RFC 9221).
#[derive(Debug)]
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

/// Decode one QUIC frame from `bytes`, returning `(frame, bytes_consumed)`.
pub fn decode_frame<'a, 'alloc>(
    bytes: &'a [u8],
    alloc: SharedAlloc<'alloc>,
) -> Result<(Frame<'a, 'alloc>, usize), TransportErrorCode> {
    let mut pos = 0usize;
    let take_vi = |pos: &mut usize| -> Result<VarInt, TransportErrorCode> {
        let slice = bytes.get(*pos..).ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?;
        let (v, n) = VarInt::decode(slice).ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?;
        *pos += n;
        Ok(v)
    };
    let take_bytes = |pos: &mut usize, len: usize| -> Result<&'a [u8], TransportErrorCode> {
        let end = pos.checked_add(len).ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?;
        let slice = bytes.get(*pos..end).ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?;
        *pos = end;
        Ok(slice)
    };

    // RFC 9000 §12.4 requires the shortest encoding only for the frame type.
    let frame_type = take_vi(&mut pos)?;
    if pos != frame_type.encoded_len() {
        return Err(TransportErrorCode::FRAME_ENCODING_ERROR);
    }
    let ty = frame_type.into_inner();
    match ty {
        FRAME_PADDING => {
            while bytes.get(pos) == Some(&0x00) {
                pos += 1;
            }
            Ok((Frame::Padding, pos))
        }
        FRAME_PING => Ok((Frame::Ping, pos)),
        FRAME_ACK | FRAME_ACK_ECN => {
            let largest = take_vi(&mut pos)?.into_inner();
            let delay = take_vi(&mut pos)?.into_inner();
            let range_count = take_vi(&mut pos)?.into_inner();
            let first_range = take_vi(&mut pos)?.into_inner();
            // Each additional range consumes a gap and length, and starts at
            // least two packet numbers below the preceding range's start.
            if first_range > largest
                || range_count > (largest - first_range) / 2
                || range_count > ((bytes.len() - pos) / 2) as u64
            {
                return Err(TransportErrorCode::FRAME_ENCODING_ERROR);
            }
            let mut ranges = Vec::new_in(alloc);
            let mut smallest = largest - first_range;
            ranges.push((smallest, largest));
            for _ in 0..range_count {
                let gap = take_vi(&mut pos)?.into_inner();
                let ack_len = take_vi(&mut pos)?.into_inner();
                let gap_plus = gap.checked_add(2).ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?;
                let range_end =
                    smallest.checked_sub(gap_plus).ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?;
                let range_start =
                    range_end.checked_sub(ack_len).ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?;
                ranges.push((range_start, range_end));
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
            let len = usize::try_from(take_vi(&mut pos)?.into_inner())
                .map_err(|_| TransportErrorCode::FRAME_ENCODING_ERROR)?;
            let data = take_bytes(&mut pos, len)?;
            if data.len() as u64 > VARINT_MAX - offset {
                return Err(TransportErrorCode::FRAME_ENCODING_ERROR);
            }
            Ok((Frame::Crypto { offset, data }, pos))
        }
        FRAME_NEW_TOKEN => {
            let len = usize::try_from(take_vi(&mut pos)?.into_inner())
                .map_err(|_| TransportErrorCode::FRAME_ENCODING_ERROR)?;
            if len == 0 {
                return Err(TransportErrorCode::FRAME_ENCODING_ERROR);
            }
            let tok = take_bytes(&mut pos, len)?;
            Ok((Frame::NewToken(tok), pos))
        }
        0x08..=0x0f => {
            let has_off = (ty & 0x04) != 0;
            let has_len = (ty & 0x02) != 0;
            let fin = (ty & 0x01) != 0;
            let id = StreamId::from(take_vi(&mut pos)?);
            let offset = if has_off { take_vi(&mut pos)?.into_inner() } else { 0 };
            let data = if has_len {
                let len = usize::try_from(take_vi(&mut pos)?.into_inner())
                    .map_err(|_| TransportErrorCode::FRAME_ENCODING_ERROR)?;
                take_bytes(&mut pos, len)?
            } else {
                let rem = bytes.len() - pos;
                take_bytes(&mut pos, rem)?
            };
            if data.len() as u64 > VARINT_MAX - offset {
                return Err(TransportErrorCode::FRAME_ENCODING_ERROR);
            }
            Ok((Frame::Stream { id, offset, fin, data }, pos))
        }
        FRAME_MAX_DATA => Ok((Frame::MaxData(take_vi(&mut pos)?.into_inner()), pos)),
        FRAME_MAX_STREAM_DATA => {
            let id = StreamId::from(take_vi(&mut pos)?);
            let limit = take_vi(&mut pos)?.into_inner();
            Ok((Frame::MaxStreamData { id, limit }, pos))
        }
        FRAME_MAX_STREAMS_BIDI => {
            let limit = take_vi(&mut pos)?.into_inner();
            if limit > MAX_STREAM_COUNT {
                return Err(TransportErrorCode::FRAME_ENCODING_ERROR);
            }
            Ok((Frame::MaxStreams { dir: Dir::Bi, limit }, pos))
        }
        FRAME_MAX_STREAMS_UNI => {
            let limit = take_vi(&mut pos)?.into_inner();
            if limit > MAX_STREAM_COUNT {
                return Err(TransportErrorCode::FRAME_ENCODING_ERROR);
            }
            Ok((Frame::MaxStreams { dir: Dir::Uni, limit }, pos))
        }
        FRAME_DATA_BLOCKED => Ok((Frame::DataBlocked(take_vi(&mut pos)?.into_inner()), pos)),
        FRAME_STREAM_DATA_BLOCKED => {
            let id = StreamId::from(take_vi(&mut pos)?);
            let limit = take_vi(&mut pos)?.into_inner();
            Ok((Frame::StreamDataBlocked { id, limit }, pos))
        }
        FRAME_STREAMS_BLOCKED_BIDI => {
            let limit = take_vi(&mut pos)?.into_inner();
            if limit > MAX_STREAM_COUNT {
                return Err(TransportErrorCode::FRAME_ENCODING_ERROR);
            }
            Ok((Frame::StreamsBlocked { dir: Dir::Bi, limit }, pos))
        }
        FRAME_STREAMS_BLOCKED_UNI => {
            let limit = take_vi(&mut pos)?.into_inner();
            if limit > MAX_STREAM_COUNT {
                return Err(TransportErrorCode::FRAME_ENCODING_ERROR);
            }
            Ok((Frame::StreamsBlocked { dir: Dir::Uni, limit }, pos))
        }
        FRAME_NEW_CONNECTION_ID => {
            let seq = take_vi(&mut pos)?.into_inner();
            let retire_prior_to = take_vi(&mut pos)?.into_inner();
            if retire_prior_to > seq {
                return Err(TransportErrorCode::FRAME_ENCODING_ERROR);
            }
            let cid_len = usize::from(take_bytes(&mut pos, 1)?[0]);
            if !(1..=MAX_CID_LEN).contains(&cid_len) {
                return Err(TransportErrorCode::FRAME_ENCODING_ERROR);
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
        FRAME_PATH_CHALLENGE => {
            let raw = take_bytes(&mut pos, 8)?;
            let arr: [u8; 8] = raw.try_into().map_err(|_| TransportErrorCode::FRAME_ENCODING_ERROR)?;
            Ok((Frame::PathChallenge(arr), pos))
        }
        FRAME_PATH_RESPONSE => {
            let raw = take_bytes(&mut pos, 8)?;
            let arr: [u8; 8] = raw.try_into().map_err(|_| TransportErrorCode::FRAME_ENCODING_ERROR)?;
            Ok((Frame::PathResponse(arr), pos))
        }
        FRAME_CONNECTION_CLOSE_TRANSPORT => {
            let error_code = TransportErrorCode(take_vi(&mut pos)?.into_inner());
            let frame_type = take_vi(&mut pos)?.into_inner();
            let reason_len = usize::try_from(take_vi(&mut pos)?.into_inner())
                .map_err(|_| TransportErrorCode::FRAME_ENCODING_ERROR)?;
            let reason = take_bytes(&mut pos, reason_len)?;
            Ok((Frame::ConnectionCloseTransport { error_code, frame_type, reason }, pos))
        }
        FRAME_CONNECTION_CLOSE_APP => {
            let error_code = take_vi(&mut pos)?;
            let reason_len = usize::try_from(take_vi(&mut pos)?.into_inner())
                .map_err(|_| TransportErrorCode::FRAME_ENCODING_ERROR)?;
            let reason = take_bytes(&mut pos, reason_len)?;
            Ok((Frame::ConnectionCloseApp { error_code, reason }, pos))
        }
        FRAME_HANDSHAKE_DONE => Ok((Frame::HandshakeDone, pos)),
        FRAME_DATAGRAM_NO_LEN => {
            let rem = bytes.len() - pos;
            let data = take_bytes(&mut pos, rem)?;
            Ok((Frame::Datagram { data, encoded_len: pos }, pos))
        }
        FRAME_DATAGRAM_LEN => {
            let len = usize::try_from(take_vi(&mut pos)?.into_inner())
                .map_err(|_| TransportErrorCode::FRAME_ENCODING_ERROR)?;
            let data = take_bytes(&mut pos, len)?;
            Ok((Frame::Datagram { data, encoded_len: pos }, pos))
        }
        _ => Err(TransportErrorCode::FRAME_ENCODING_ERROR),
    }
}

// ---------------------------------------------------------------------------
// Frame Encoders
// ---------------------------------------------------------------------------

/// Append a QUIC integer. Out-of-domain inputs leave the output unchanged.
pub fn put_varint<A: core::alloc::Allocator>(out: &mut Vec<u8, A>, v: u64) {
    let mut buf = [0u8; 8];
    let Ok(vi) = VarInt::from_u64(v) else { return };
    let n = vi.encode(&mut buf).expect("8 bytes hold VarInt");
    out.extend_from_slice(&buf[..n]);
}

/// Append an ACK for sorted, disjoint, nonadjacent ranges. An invalid range
/// in the emitted subset leaves the output unchanged.
pub fn put_ack<A: core::alloc::Allocator>(
    out: &mut Vec<u8, A>,
    ranges_asc: &[(u64, u64)],
    delay: u64,
) {
    if ranges_asc.is_empty() || delay > VARINT_MAX {
        return;
    }
    // Emit up to 32 highest ACK ranges in descending order (RFC 9000 §19.3).
    let count = ranges_asc.len().min(32);
    let selected = &ranges_asc[ranges_asc.len() - count..];
    if selected.iter().any(|&(start, end)| start > end || end > MAX_PACKET_NUMBER)
        || selected.windows(2).any(|pair| pair[0].1 + 1 >= pair[1].0)
    {
        return;
    }
    let top_idx = ranges_asc.len() - 1;
    let (first_start, largest) = ranges_asc[top_idx];
    let first_range = largest - first_start;
    let extra = count - 1;

    put_varint(out, FRAME_ACK);
    put_varint(out, largest);
    put_varint(out, delay);
    put_varint(out, extra as u64);
    put_varint(out, first_range);

    let mut prev_smallest = first_start;
    for i in 1..count {
        let (r_start, r_end) = ranges_asc[top_idx - i];
        let gap = prev_smallest - r_end - 2;
        let r_len = r_end - r_start;
        put_varint(out, gap);
        put_varint(out, r_len);
        prev_smallest = r_start;
    }
}

pub fn put_crypto<A: core::alloc::Allocator>(out: &mut Vec<u8, A>, offset: u64, data: &[u8]) {
    if offset > VARINT_MAX || data.len() as u64 > VARINT_MAX - offset {
        return;
    }
    put_varint(out, FRAME_CRYPTO);
    put_varint(out, offset);
    put_varint(out, data.len() as u64);
    out.extend_from_slice(data);
}

pub fn put_stream<A: core::alloc::Allocator>(
    out: &mut Vec<u8, A>,
    id: StreamId,
    offset: u64,
    fin: bool,
    data: &[u8],
) {
    if offset > VARINT_MAX || data.len() as u64 > VARINT_MAX - offset {
        return;
    }
    // Always include OFF (when > 0) and LEN bit so multiple frames can share one packet.
    let mut ty = FRAME_STREAM_BASE | 0x02;
    if offset > 0 {
        ty |= 0x04;
    }
    if fin {
        ty |= 0x01;
    }
    put_varint(out, ty);
    put_varint(out, u64::from(id));
    if offset > 0 {
        put_varint(out, offset);
    }
    put_varint(out, data.len() as u64);
    out.extend_from_slice(data);
}

pub fn put_reset_stream<A: core::alloc::Allocator>(
    out: &mut Vec<u8, A>,
    id: StreamId,
    error_code: VarInt,
    final_size: u64,
) {
    if final_size > VARINT_MAX {
        return;
    }
    put_varint(out, FRAME_RESET_STREAM);
    put_varint(out, u64::from(id));
    put_varint(out, error_code.into_inner());
    put_varint(out, final_size);
}

pub fn put_stop_sending<A: core::alloc::Allocator>(
    out: &mut Vec<u8, A>,
    id: StreamId,
    error_code: VarInt,
) {
    put_varint(out, FRAME_STOP_SENDING);
    put_varint(out, u64::from(id));
    put_varint(out, error_code.into_inner());
}

pub fn put_max_data<A: core::alloc::Allocator>(out: &mut Vec<u8, A>, limit: u64) {
    if limit > VARINT_MAX {
        return;
    }
    put_varint(out, FRAME_MAX_DATA);
    put_varint(out, limit);
}

pub fn put_max_stream_data<A: core::alloc::Allocator>(
    out: &mut Vec<u8, A>,
    id: StreamId,
    limit: u64,
) {
    if limit > VARINT_MAX {
        return;
    }
    put_varint(out, FRAME_MAX_STREAM_DATA);
    put_varint(out, u64::from(id));
    put_varint(out, limit);
}

pub fn put_max_streams<A: core::alloc::Allocator>(out: &mut Vec<u8, A>, dir: Dir, limit: u64) {
    if limit > MAX_STREAM_COUNT {
        return;
    }
    let ty = match dir {
        Dir::Bi => FRAME_MAX_STREAMS_BIDI,
        Dir::Uni => FRAME_MAX_STREAMS_UNI,
    };
    put_varint(out, ty);
    put_varint(out, limit);
}

pub fn put_connection_close_transport<A: core::alloc::Allocator>(
    out: &mut Vec<u8, A>,
    code: TransportErrorCode,
    reason: &[u8],
) {
    if code.into_inner() > VARINT_MAX || reason.len() as u64 > VARINT_MAX {
        return;
    }
    put_varint(out, FRAME_CONNECTION_CLOSE_TRANSPORT);
    put_varint(out, code.into_inner());
    put_varint(out, 0); // frame type = unknown
    put_varint(out, reason.len() as u64);
    out.extend_from_slice(reason);
}

pub fn put_connection_close_app<A: core::alloc::Allocator>(
    out: &mut Vec<u8, A>,
    code: VarInt,
    reason: &[u8],
) {
    if reason.len() as u64 > VARINT_MAX {
        return;
    }
    put_varint(out, FRAME_CONNECTION_CLOSE_APP);
    put_varint(out, code.into_inner());
    put_varint(out, reason.len() as u64);
    out.extend_from_slice(reason);
}

pub fn put_datagram<A: core::alloc::Allocator>(out: &mut Vec<u8, A>, data: &[u8]) {
    if data.len() as u64 > VARINT_MAX {
        return;
    }
    put_varint(out, FRAME_DATAGRAM_LEN);
    put_varint(out, data.len() as u64);
    out.extend_from_slice(data);
}
