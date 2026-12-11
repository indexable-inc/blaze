//! RFC 9000 §17–19, RFC 9001 §5.4, and RFC 9221 QUIC packet header, transport parameter, and frame codecs.

#![blaze::sans_io]

use blaze_own::{SharedAlloc, Vec};
use blaze_tls::{AEAD_TAG_LEN, QuicPacketKeys};

use crate::config::TransportConfig;
use crate::types::{ConnectionId, Dir, Side, StreamId, TransportErrorCode};
use crate::varint::VarInt;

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
        /// Start of packet number field inside the packet slice.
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
pub const MAX_PACKET_NUMBER: u64 = (1u64 << 62) - 1;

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
        // RFC 9000 §17.2: Fixed bit (0x40) MUST be 1 for QUIC v1 Long headers (version != 0).
        if version != 0 && (first & 0x40) == 0 {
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

        if version == 0 || ty == LongPacketType::Retry {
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
            let (tok_len, n) = VarInt::decode(datagram.get(pos..).ok_or(())?).ok_or(())?;
            pos = pos.checked_add(n).ok_or(())?;
            let tok_usize = usize::try_from(tok_len.into_inner()).map_err(|_| ())?;
            pos = pos.checked_add(tok_usize).ok_or(())?;
            if pos > datagram.len() {
                return Err(());
            }
        }

        let (pkt_len, n) = VarInt::decode(datagram.get(pos..).ok_or(())?).ok_or(())?;
        pos = pos.checked_add(n).ok_or(())?;
        let payload_len = usize::try_from(pkt_len.into_inner()).map_err(|_| ())?;
        let packet_end = pos.checked_add(payload_len).ok_or(())?;
        if packet_end > datagram.len() {
            return Err(());
        }
        Ok(PacketHeader::Long { ty, version, dcid, scid, pn_offset: pos, packet_end })
    } else {
        // Short header (1-RTT, RFC 9000 §17.3): Fixed bit (0x40) MUST be 1.
        if (first & 0x40) == 0 {
            return Err(());
        }
        let pn_offset = 1usize.checked_add(local_cid_len).ok_or(())?;
        if datagram.len() < pn_offset + 4 + AEAD_TAG_LEN {
            return Err(());
        }
        let dcid = ConnectionId::from_slice(&datagram[1..pn_offset]).ok_or(())?;
        Ok(PacketHeader::Short { dcid, pn_offset, packet_end: datagram.len() })
    }
}

/// RFC 9000 Appendix A.3 packet number reconstruction from truncated wire packet number.
#[must_use]
pub fn decode_packet_number(largest_pn: Option<u64>, truncated_pn: u64, pn_nbits: u32) -> u64 {
    let expected_pn = match largest_pn {
        Some(largest) => largest.saturating_add(1),
        None => 0,
    };
    let pn_win = 1u64 << pn_nbits;
    let pn_hwin = pn_win / 2;
    let pn_mask = pn_win - 1;
    let candidate = (expected_pn & !pn_mask) | truncated_pn;
    if candidate + pn_hwin <= expected_pn && candidate < (1u64 << 62) - pn_win {
        candidate + pn_win
    } else if candidate > expected_pn + pn_hwin && candidate >= pn_win {
        candidate - pn_win
    } else {
        candidate
    }
}

/// Failure cause when unprotecting and decrypting a QUIC packet.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OpenPacketError {
    /// AEAD tag or truncation failure (packet is silently ignored per RFC 9001 §5.5).
    DecryptFailed,
    /// Authenticated header violated RFC 9000 §17.2/§17.3 (non-zero reserved bits or PN overflow).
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
    if sample_end > packet.len() {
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
    let pn_len = usize::from(packet[0] & 0x03) + 1;
    let payload_start = pn_offset.checked_add(pn_len).ok_or(OpenPacketError::DecryptFailed)?;
    if payload_start + AEAD_TAG_LEN > packet.len() {
        return Err(OpenPacketError::DecryptFailed);
    }

    // Unmask packet number bytes.
    let mut trunc_pn = 0u64;
    for i in 0..pn_len {
        packet[pn_offset + i] ^= mask[1 + i];
        trunc_pn = (trunc_pn << 8) | u64::from(packet[pn_offset + i]);
    }
    let pn = decode_packet_number(largest_pn, trunc_pn, (pn_len * 8) as u32);
    if pn > MAX_PACKET_NUMBER {
        return Err(OpenPacketError::ProtocolViolation);
    }

    // Split header (AAD) and ciphertext + tag.
    let ct_end = packet.len() - AEAD_TAG_LEN;
    let mut tag = [0u8; AEAD_TAG_LEN];
    tag.copy_from_slice(&packet[ct_end..]);
    let (aad, rest) = packet.split_at_mut(payload_start);
    let plain_len = ct_end - payload_start;
    keys.open_in_place(pn, aad, &mut rest[..plain_len], &tag)
        .map_err(|_| OpenPacketError::DecryptFailed)?;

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
    let start = out.len();
    // Byte 0: Form(1) | Fixed(1) | Type(2) | Reserved(00) | PNLen(11 = 4 bytes)
    let first = 0xC0 | ((ty as u8) << 4) | 0x03;
    out.push(first);
    out.extend_from_slice(&QUIC_VERSION_1.to_be_bytes());
    out.push(dcid.len() as u8);
    out.extend_from_slice(dcid.as_bytes());
    out.push(scid.len() as u8);
    out.extend_from_slice(scid.as_bytes());
    if ty == LongPacketType::Initial {
        out.push(0); // token length = 0
    }

    // Determine padding needed to meet `pad_to_min_total` (e.g. 1200B for client Initial).
    let header_so_far = out.len() - start;
    let unpadded_len_field = 4 + payload.len() + AEAD_TAG_LEN;
    let len_varint_bytes = VarInt::from_u64(unpadded_len_field as u64)
        .map_or(2, VarInt::encoded_len);
    let unpadded_total = header_so_far + len_varint_bytes + unpadded_len_field;
    let mut pad_len = pad_to_min_total.saturating_sub(unpadded_total);
    // Re-check if adding `pad_len` bumped length varint size from 1->2 bytes.
    let mut field_val = 4 + payload.len() + pad_len + AEAD_TAG_LEN;
    let actual_len_bytes = VarInt::from_u64(field_val as u64).map_or(2, VarInt::encoded_len);
    if actual_len_bytes > len_varint_bytes && pad_len >= actual_len_bytes - len_varint_bytes {
        pad_len -= actual_len_bytes - len_varint_bytes;
        field_val = 4 + payload.len() + pad_len + AEAD_TAG_LEN;
    }

    let mut len_buf = [0u8; 8];
    let lb_n = VarInt::from_u64(field_val as u64)
        .expect("packet length fits VarInt")
        .encode(&mut len_buf)
        .expect("8 bytes hold VarInt");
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
pub fn write_short_packet<A: core::alloc::Allocator>(
    dcid: &ConnectionId,
    pn: u64,
    key_phase: bool,
    payload: &[u8],
    keys: &QuicPacketKeys,
    out: &mut Vec<u8, A>,
) {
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
const TP_MAX_UDP_PAYLOAD: u64 = 0x03;
const TP_INITIAL_MAX_DATA: u64 = 0x04;
const TP_INITIAL_MAX_STREAM_DATA_BIDI_LOCAL: u64 = 0x05;
const TP_INITIAL_MAX_STREAM_DATA_BIDI_REMOTE: u64 = 0x06;
const TP_INITIAL_MAX_STREAM_DATA_UNI: u64 = 0x07;
const TP_INITIAL_MAX_STREAMS_BIDI: u64 = 0x08;
const TP_INITIAL_MAX_STREAMS_UNI: u64 = 0x09;
const TP_ACK_DELAY_EXPONENT: u64 = 0x0a;
const TP_MAX_ACK_DELAY: u64 = 0x0b;
const TP_INITIAL_SCID: u64 = 0x0f;
const TP_MAX_DATAGRAM_FRAME_SIZE: u64 = 0x20;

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
            max_idle_timeout_ms: cfg.max_idle_timeout.map_or(0, |d| d.as_millis() as u64),
            max_udp_payload_size: max_udp_payload as u64,
            initial_max_data: cfg.initial_max_data,
            initial_max_stream_data_bidi_local: cfg.initial_max_stream_data,
            initial_max_stream_data_bidi_remote: cfg.initial_max_stream_data,
            initial_max_stream_data_uni: cfg.initial_max_stream_data,
            initial_max_streams_bidi: cfg.initial_max_streams_bidi,
            initial_max_streams_uni: cfg.initial_max_streams_uni,
            ack_delay_exponent: 3,
            max_ack_delay_ms: 25,
            max_datagram_frame_size: cfg.max_datagram_frame_size,
        }
    }

    /// Encode into `out`, returning bytes written.
    #[must_use]
    pub fn encode(&self, out: &mut [u8]) -> Option<usize> {
        let mut pos = 0usize;
        let put_varint = |out: &mut [u8], pos: &mut usize, v: u64| -> Option<()> {
            let vi = VarInt::from_u64(v).ok()?;
            let n = vi.encode(out.get_mut(*pos..)?)?;
            *pos += n;
            Some(())
        };
        let put_param_varint = |out: &mut [u8], pos: &mut usize, id: u64, val: u64| -> Option<()> {
            let vi = VarInt::from_u64(val).ok()?;
            put_varint(out, pos, id)?;
            put_varint(out, pos, vi.encoded_len() as u64)?;
            put_varint(out, pos, val)
        };
        let put_param_bytes = |out: &mut [u8], pos: &mut usize, id: u64, data: &[u8]| -> Option<()> {
            put_varint(out, pos, id)?;
            put_varint(out, pos, data.len() as u64)?;
            let dst = out.get_mut(*pos..*pos + data.len())?;
            dst.copy_from_slice(data);
            *pos += data.len();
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
    pub fn decode(mut bytes: &[u8]) -> Result<Self, TransportErrorCode> {
        let mut tp = Self::default();
        // Bounded 256-byte TP payload holds at most 128 distinct parameter entries (min 2B each).
        let mut seen_ids = [0u64; 128];
        let mut seen_count = 0usize;
        while !bytes.is_empty() {
            let (id, n1) = VarInt::decode(bytes).ok_or(TransportErrorCode::TRANSPORT_PARAMETER_ERROR)?;
            bytes = &bytes[n1..];
            let id_val = id.into_inner();
            if seen_ids[..seen_count].contains(&id_val) {
                return Err(TransportErrorCode::TRANSPORT_PARAMETER_ERROR);
            }
            if seen_count < seen_ids.len() {
                seen_ids[seen_count] = id_val;
                seen_count += 1;
            }
            let (len, n2) = VarInt::decode(bytes).ok_or(TransportErrorCode::TRANSPORT_PARAMETER_ERROR)?;
            bytes = &bytes[n2..];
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

    let ty = take_vi(&mut pos)?.into_inner();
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
            if first_range > largest {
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
            let cid_len = usize::from(*take_bytes(&mut pos, 1)?.first().unwrap_or(&0));
            if !(1..=20).contains(&cid_len) {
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

pub fn put_varint<A: core::alloc::Allocator>(out: &mut Vec<u8, A>, v: u64) {
    let mut buf = [0u8; 8];
    let vi = VarInt::from_u64(v).unwrap_or(VarInt::MAX);
    let n = vi.encode(&mut buf).expect("8 bytes hold VarInt");
    out.extend_from_slice(&buf[..n]);
}

pub fn put_ack<A: core::alloc::Allocator>(
    out: &mut Vec<u8, A>,
    ranges_asc: &[(u64, u64)],
    delay: u64,
) {
    if ranges_asc.is_empty() {
        return;
    }
    // Emit up to 32 highest ACK ranges in descending order (RFC 9000 §19.3).
    let count = ranges_asc.len().min(32);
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
        let gap = prev_smallest.saturating_sub(r_end).saturating_sub(2);
        let r_len = r_end - r_start;
        put_varint(out, gap);
        put_varint(out, r_len);
        prev_smallest = r_start;
    }
}

pub fn put_crypto<A: core::alloc::Allocator>(out: &mut Vec<u8, A>, offset: u64, data: &[u8]) {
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
    put_varint(out, FRAME_MAX_DATA);
    put_varint(out, limit);
}

pub fn put_max_stream_data<A: core::alloc::Allocator>(
    out: &mut Vec<u8, A>,
    id: StreamId,
    limit: u64,
) {
    put_varint(out, FRAME_MAX_STREAM_DATA);
    put_varint(out, u64::from(id));
    put_varint(out, limit);
}

pub fn put_max_streams<A: core::alloc::Allocator>(out: &mut Vec<u8, A>, dir: Dir, limit: u64) {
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
    put_varint(out, FRAME_CONNECTION_CLOSE_APP);
    put_varint(out, code.into_inner());
    put_varint(out, reason.len() as u64);
    out.extend_from_slice(reason);
}

pub fn put_datagram<A: core::alloc::Allocator>(out: &mut Vec<u8, A>, data: &[u8]) {
    put_varint(out, FRAME_DATAGRAM_LEN);
    put_varint(out, data.len() as u64);
    out.extend_from_slice(data);
}
