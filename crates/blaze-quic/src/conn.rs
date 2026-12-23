//! Sans-IO RFC 9000 / 9001 / 9002 / 9221 QUIC connection state machine.

#![blaze::sans_io]

use core::net::SocketAddr;
use core::time::Duration;

use blaze_own::{Arc, BTreeMap, BTreeSet, DropWith, LinearGuard, SharedAlloc, cap, replace_linear};
use blaze_own::cap::VecDeque;
use blaze_tls::{
    AlertDescription, CertVerifier, ClientEntropy, MAX_QUIC_TRANSPORT_PARAMS_LEN,
    QuicEncryptionLevel, QuicKeyPair, QuicPacketKeys, QuicTicketData, QuicTlsClient, QuicTlsOutput,
    QuicTlsServer, ServerEntropy, ServerName, TlsError, derive_initial_keys,
};

use crate::Buffer;
use crate::config::{ClientConfig, ServerConfig, TransportConfig};
use crate::types::{
    ApplicationClose, CloseReason, ClosedStream, ConnectError, ConnectionClose, ConnectionError,
    ConnectionEvent, ConnectionId, Dir, EndpointEvent, Event, FinishError, MAX_CLOSE_REASON_LEN,
    ReadError, SendDatagramError, SessionTicket, Side, StreamEvent, StreamId, TlsBox, Transmit, TransportError,
    TransportErrorCode, TransportFailure, WriteError,
};
use crate::varint::VarInt;
use crate::wire::{
    AckFrame, FRAME_HANDSHAKE_DONE, FRAME_PATH_RESPONSE, FRAME_PING, Frame, LongPacketType,
    MAX_PACKET_NUMBER, OpenPacketError, PacketHeader, QUIC_VERSION_1, TransportParams,
    decode_frame_detailed, inspect_packet, unprotect_and_open,
    write_long_packet, write_long_packet_with_token, write_short_packet,
};

const INITIAL_RTT: Duration = Duration::from_millis(333);
const INITIAL_RTTVAR: Duration = Duration::from_micros(166_500);
const GRANULARITY: Duration = Duration::from_millis(1);
const MAX_ACK_DELAY: Duration = Duration::from_millis(25);
const PACKET_THRESHOLD: u64 = 3;
const MIN_CWND: usize = 2_400;
const SEND_STREAM_BUF_CAP: usize = 512 << 10;
pub(crate) const MAX_RECEIVE_WINDOW: u64 = 16 << 20;
const MAX_BUFFERED_0RTT: usize = 16;
const MAX_FRAME_PAYLOAD: usize = 1_100;
const MAX_CRYPTO_BUFFER_BYTES: usize = 64 << 10;
const MAX_REASSEMBLY_CHUNKS: usize = 65_536;
const MAX_RETRANSMIT_RANGES: usize = 1024;
const MAX_SEND_DATAGRAMS: usize = 64;
const MAX_SENT_PACKETS: usize = 16_384;
// Closed streams retain final-size and reset state. Bound each map independently
// of peer-advertised credit, including streams opened implicitly by a high ID.
const MAX_STREAM_STATES: usize = 16_384;
const MAX_PENDING_CONTROLS: usize = 16_384;
const MAX_PENDING_EVENTS: usize = 16_384;
const DATAGRAM_ENTRY_OVERHEAD: usize = 16;

/// Packet number space index (RFC 9000 §12.3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum PnSpaceId {
    Initial,
    Handshake,
    AppData,
}

impl PnSpaceId {
    #[blaze::pure]
    const fn index(self) -> usize {
        match self {
            Self::Initial => 0,
            Self::Handshake => 1,
            Self::AppData => 2,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum RetransmitControl {
    HandshakeDone,
    ResetStream { id: StreamId, code: VarInt, final_size: u64 },
    StopSending { id: StreamId, code: VarInt },
    MaxData(u64),
    MaxStreamData { id: StreamId, limit: u64 },
    MaxStreams { dir: Dir, limit: u64 },
}

/// Only packets charged to bytes_in_flight enter the sent map, including padded Initials.
struct SentPacket<'a> {
    time_sent: Duration,
    size: usize,
    stream_chunks: Buffer<'a, (StreamId, u64, usize, bool)>,
    controls: Buffer<'a, RetransmitControl>,
    // Nonempty chunks start below 64 KiB and carry at most MAX_FRAME_PAYLOAD bytes.
    crypto_range: Option<(QuicEncryptionLevel, u16, u16)>,
    ack_eliciting: bool,
    is_zero_rtt: bool,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<SentPacket<'static>>() == 96);

struct PnSpace<'a> {
    next_pn: u64,
    largest_acked: Option<u64>,
    recv_floor: u64,
    largest_recv_time: Duration,
    /// Sorted, merged inclusive ranges `[start, end]` of received packet numbers.
    recv_ranges: Buffer<'a, (u64, u64)>,
    ack_due: Option<Duration>,
    sent: BTreeMap<u64, SentPacket<'a>, SharedAlloc<'a>>,
    loss_time: Option<Duration>,
    ack_eliciting_since_ack: u32,
    last_recv_reordered: bool,
    ack_needed: bool,
    ping_needed: bool,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<PnSpace<'static>>() == 152);

impl<'a> PnSpace<'a> {
    fn new(alloc: SharedAlloc<'a>) -> Self {
        Self {
            next_pn: 0,
            largest_acked: None,
            recv_floor: 0,
            largest_recv_time: Duration::ZERO,
            recv_ranges: Buffer::new(alloc),
            ack_due: None,
            sent: BTreeMap::new_in(alloc),
            loss_time: None,
            ack_eliciting_since_ack: 0,
            last_recv_reordered: false,
            ack_needed: false,
            ping_needed: false,
        }
    }

    fn largest_recv_pn(&self) -> Option<u64> {
        self.recv_ranges.as_slice().last().map(|&(_, end)| end)
    }

    /// Process only packets we can record. Drop duplicates and packets we cannot track.
    fn record_recv(&mut self, pn: u64, now: Duration) -> bool {
        if pn < self.recv_floor || pn > MAX_PACKET_NUMBER {
            return false;
        }
        let idx = self.recv_ranges.as_slice().partition_point(|&(_, end)| end < pn);
        if self.recv_ranges.as_slice().get(idx).is_some_and(|&(start, _)| start <= pn) {
            return false;
        }
        let previous_largest = self.largest_recv_pn();
        let next = self.recv_ranges.as_slice().get(idx).copied()
            .filter(|&(start, _)| pn.checked_add(1) == Some(start));
        let prev = idx.checked_sub(1).and_then(|i| self.recv_ranges.as_mut_slice().get_mut(i))
            .filter(|range| range.1.checked_add(1) == Some(pn));
        if let Some(left) = prev {
            left.1 = next.map_or(pn, |(_, end)| end);
            if next.is_some() {
                self.recv_ranges.remove_shift(idx);
            }
        } else if let Some(right) = self.recv_ranges.as_mut_slice().get_mut(idx).filter(|_| next.is_some()) {
            right.0 = pn;
        } else {
            // partition_point always returns an insertion position in 0..=len.
            if self.recv_ranges.try_insert_shift(idx, (pn, pn)).is_err() {
                return false;
            }
        }
        // Forget old gaps together with old ACK ranges. Never process a replay
        // just because we stopped advertising its range (RFC 9000 §13.2.3).
        if self.recv_ranges.len() > 256 {
            let (_, end) = self.recv_ranges.remove_shift(0);
            self.recv_floor = end.saturating_add(1);
        }
        self.last_recv_reordered = previous_largest.is_some_and(|prev| Some(pn) != prev.checked_add(1));
        if previous_largest.map_or(true, |prev| pn > prev) {
            self.largest_recv_time = now;
        }
        true
    }

    fn last_ack_eliciting_sent(&self) -> Option<Duration> {
        self.sent.values().rev().find(|p| p.ack_eliciting).map(|p| p.time_sent)
    }
}

/// At the range limit or on allocation refusal, retransmit all retained sent
/// bytes in one existing slot. Both CRYPTO and STREAM permit duplicate data.
fn queue_retransmit_range<T>(
    queue: &mut VecDeque<(T, T)>,
    requested: (T, T),
    retained: (T, T),
) -> Result<(), TransportFailure> using alloc: blaze_own::Alloc<'_> {
    if queue.len() < MAX_RETRANSMIT_RANGES {
        match queue.try_push_back(requested) {
            Ok(()) => return Ok(()),
            Err(error) if queue.is_empty() => return Err(error.into()),
            Err(_) => {} // Merge into the first retained slot below.
        }
    }
    *queue.front_mut().ok_or(TransportErrorCode::INTERNAL_ERROR)? = retained;
    queue.truncate(1);
    Ok(())
}

struct CryptoSend<'a> {
    buf: Buffer<'a, u8>,
    next_send: usize,
    retransmit: VecDeque<(usize, usize)>,
}

impl Drop for CryptoSend<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.retransmit, VecDeque::new()).drop_with(self.buf.grant());
    }
}

impl<'a> CryptoSend<'a> {
    fn new(alloc: SharedAlloc<'a>) -> Self {
        Self {
            buf: Buffer::new(alloc),
            next_send: 0,
            retransmit: VecDeque::new(),
        }
    }

    fn push(&mut self, bytes: &[u8]) -> Result<(), TransportFailure> {
        if bytes.len() > MAX_CRYPTO_BUFFER_BYTES.saturating_sub(self.buf.len()) {
            return Err(TransportErrorCode::CRYPTO_BUFFER_EXCEEDED.into());
        }
        self.buf.try_extend_from_slice(bytes).map_err(TransportFailure::Allocation)
    }

    fn has_pending(&self) -> bool {
        !self.retransmit.is_empty() || self.next_send < self.buf.len()
    }

    fn take_chunk(&mut self, max_len: usize) -> Option<(usize, usize)> {
        if max_len == 0 {
            return None;
        }
        while let Some((start, end)) = self.retransmit.front().copied() {
            let clamped_end = end.min(self.buf.len());
            if start >= clamped_end {
                self.retransmit.pop_front()?;
                continue;
            }
            let take_end = start.saturating_add(max_len).min(clamped_end);
            if take_end < clamped_end {
                *self.retransmit.front_mut()? = (take_end, clamped_end);
            } else {
                self.retransmit.pop_front()?;
            }
            return Some((start, take_end.checked_sub(start)?));
        }
        if self.next_send < self.buf.len() {
            let start = self.next_send;
            let take = self.buf.len().checked_sub(start)?.min(max_len);
            self.next_send = start.checked_add(take)?;
            return Some((start, take));
        }
        None
    }

    fn queue_retransmit(&mut self, offset: usize, len: usize) -> Result<(), TransportFailure> {
        let end = offset.checked_add(len).filter(|&n| n <= self.next_send)
            .ok_or(TransportErrorCode::INTERNAL_ERROR)?;
        if offset < end {
            with alloc = self.buf.grant() {
                queue_retransmit_range(&mut self.retransmit, (offset, end), (0, self.next_send))?;
            }
        }
        Ok(())
    }
}

struct CryptoRecv<'a> {
    next_offset: u64,
    buffered_bytes: usize,
    chunks: BTreeMap<u64, Buffer<'a, u8>, SharedAlloc<'a>>,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<CryptoRecv<'static>>() == 48);

impl<'a> CryptoRecv<'a> {
    fn new(alloc: SharedAlloc<'a>) -> Self {
        Self { next_offset: 0, buffered_bytes: 0, chunks: BTreeMap::new_in(alloc) }
    }

    fn insert(&mut self, offset: u64, data: &[u8], past_level: bool) -> Result<(), TransportFailure> {
        let len = u64::try_from(data.len()).map_err(TransportFailure::FrameLength)?;
        let end = offset
            .checked_add(len)
            .filter(|&end| end <= crate::varint::VARINT_MAX)
            .ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?;
        if data.is_empty() || end <= self.next_offset {
            return Ok(());
        }
        // RFC 9001 §4.1.3 permits retransmissions, but no extension of a
        // completed CRYPTO stream, even if there is a gap before these bytes.
        if past_level {
            return Err(TransportErrorCode::PROTOCOL_VIOLATION.into());
        }
        // Reject far-future gaps beyond the bounded CRYPTO buffer window.
        let window = u64::try_from(MAX_CRYPTO_BUFFER_BYTES)?;
        if end.saturating_sub(self.next_offset) > window {
            return Err(TransportErrorCode::CRYPTO_BUFFER_EXCEEDED.into());
        }
        let (eff_off, eff_data) = if offset < self.next_offset {
            let skip = usize::try_from(self.next_offset.saturating_sub(offset)).map_err(TransportFailure::FrameLength)?;
            (self.next_offset, data.get(skip..).ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?)
        } else {
            (offset, data)
        };
        let mut available = MAX_REASSEMBLY_CHUNKS.saturating_sub(self.chunks.len());
        insert_disjoint_chunk(
            &mut self.chunks,
            &mut available,
            &mut self.buffered_bytes,
            MAX_CRYPTO_BUFFER_BYTES,
            TransportErrorCode::CRYPTO_BUFFER_EXCEEDED,
            eff_off,
            eff_data,
        )
    }

    fn drain_contiguous(&mut self, out: &mut Buffer<'_, u8>) -> Result<(), TransportFailure> {
        while let Some((&off, chunk)) = self.chunks.first_key_value() {
            if off > self.next_offset {
                break;
            }
            // Insert clips consumed bytes and keeps the remaining intervals disjoint.
            if off != self.next_offset {
                return Err(TransportErrorCode::INTERNAL_ERROR.into());
            }
            if chunk.len() > MAX_CRYPTO_BUFFER_BYTES.saturating_sub(out.len()) {
                return Err(TransportErrorCode::CRYPTO_BUFFER_EXCEEDED.into());
            }
            let remaining = self.buffered_bytes.checked_sub(chunk.len())
                .ok_or(TransportErrorCode::INTERNAL_ERROR)?;
            let len = u64::try_from(chunk.len())?;
            let end = off.checked_add(len).ok_or(TransportErrorCode::INTERNAL_ERROR)?;
            out.try_extend_from_slice(chunk.as_slice())?;
            self.chunks.pop_first().ok_or(TransportErrorCode::INTERNAL_ERROR)?;
            self.buffered_bytes = remaining;
            self.next_offset = end;
        }
        Ok(())
    }
}

/// Insert `[offset, offset + data.len())` into `chunks` as strictly disjoint non-overlapping slices,
/// preventing overlapping retransmits from duplicating buffered memory.
fn insert_disjoint_chunk<'a>(
    chunks: &mut BTreeMap<u64, Buffer<'a, u8>, SharedAlloc<'a>>,
    available: &mut usize,
    buffered_bytes: &mut usize,
    max_bytes: usize,
    limit_error: TransportErrorCode,
    offset: u64,
    data: &[u8],
) -> Result<(), TransportFailure> {
    let shared = *chunks.allocator();
    let mut cur = offset;
    let len = u64::try_from(data.len()).map_err(TransportFailure::FrameLength)?;
    let total_end = offset.checked_add(len)
        .ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?;
    let grant = shared.local();
    with alloc = grant {
        let mut to_add = LinearGuard::new(cap::Vec::<(u64, &[u8])>::new(), |v| v.drop_with(grant));
        let relative = |pos: u64, base: u64| {
            let delta = pos.checked_sub(base).ok_or(TransportErrorCode::INTERNAL_ERROR)?;
            usize::try_from(delta).map_err(TransportFailure::from)
        };
        let mut retained = *buffered_bytes;
        let mut stage = |start: u64, end: u64| {
            let bytes = data.get(relative(start, offset)?..relative(end, offset)?)
                .ok_or(TransportErrorCode::INTERNAL_ERROR)?;
            if to_add.len() >= *available {
                return Err(limit_error.into());
            }
            retained = retained.checked_add(bytes.len()).filter(|&n| n <= max_bytes)
                .ok_or(limit_error)?;
            with alloc = grant { to_add.try_push((start, bytes)).map_err(TransportFailure::from) }
        };

        // Only the immediate predecessor can extend into the new interval.
        let first = chunks.range(..offset).next_back().map_or(offset, |(&off, _)| off);
        for (&ex_off, ex_buf) in chunks.range(first..total_end) {
            let ex_len = u64::try_from(ex_buf.len())?;
            let ex_end = ex_off.checked_add(ex_len)
                .ok_or(TransportErrorCode::INTERNAL_ERROR)?;
            if ex_end <= cur {
                continue;
            }
            let overlap = ex_off.max(cur);
            let overlap_end = ex_end.min(total_end);
            let old = ex_buf.as_slice().get(relative(overlap, ex_off)?..relative(overlap_end, ex_off)?)
                .ok_or(TransportErrorCode::INTERNAL_ERROR)?;
            let new = data.get(relative(overlap, offset)?..relative(overlap_end, offset)?)
                .ok_or(TransportErrorCode::INTERNAL_ERROR)?;
            if old != new {
                return Err(TransportErrorCode::PROTOCOL_VIOLATION.into());
            }
            if ex_off > cur {
                stage(cur, ex_off)?;
            }
            cur = ex_end.max(cur);
            if cur >= total_end {
                break;
            }
        }
        if cur < total_end {
            stage(cur, total_end)?;
        }

        let remaining = available.checked_sub(to_add.len()).ok_or(limit_error)?;
        for (committed, &(seg_off, bytes)) in to_add.iter().enumerate() {
            let mut segment = Buffer::new(shared);
            if let Err(error) = segment.try_extend_from_slice(bytes)
                .and_then(|()| chunks.try_insert(seg_off, segment).map_err(|e| e.why))
            {
                for &(off, _) in to_add.iter().take(committed) {
                    chunks.remove(&off).ok_or(TransportErrorCode::INTERNAL_ERROR)?;
                }
                return Err(error.into());
            }
        }
        *available = remaining;
        *buffered_bytes = retained;
        Ok(())
    }
}

struct SendStreamState<'a> {
    buf: Buffer<'a, u8>,
    /// Index and stream offset of the first byte still awaiting acknowledgment.
    buf_head: usize,
    buf_base: u64,
    /// Total bytes written by the application.
    write_end: u64,
    /// Next unsent byte offset.
    next_send: u64,
    /// Lost byte ranges `[start, end)` to retransmit ahead of fresh data.
    retransmit: VecDeque<(u64, u64)>,
    /// Sorted merged acknowledged intervals `[start, end)`.
    acked: BTreeMap<u64, u64, SharedAlloc<'a>>,
    fin_queued: bool,
    fin_sent: bool,
    fin_retransmit: bool,
    fin_acked: bool,
    finished_emitted: bool,
    max_stream_data: u64,
    reset_code: Option<VarInt>,
    stopped_code: Option<VarInt>,
    was_blocked: bool,
}

impl Drop for SendStreamState<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.retransmit, VecDeque::new()).drop_with(self.buf.grant());
    }
}

impl<'a> SendStreamState<'a> {
    fn new(max_stream_data: u64, alloc: SharedAlloc<'a>) -> Self {
        Self {
            buf: Buffer::new(alloc),
            buf_head: 0,
            buf_base: 0,
            write_end: 0,
            next_send: 0,
            retransmit: VecDeque::new(),
            acked: BTreeMap::new_in(alloc),
            fin_queued: false,
            fin_sent: false,
            fin_retransmit: false,
            fin_acked: false,
            finished_emitted: false,
            max_stream_data,
            reset_code: None,
            stopped_code: None,
            was_blocked: false,
        }
    }

    fn has_sendable(&self, conn_credit: u64) -> bool {
        if self.reset_code.is_some() || self.stopped_code.is_some() {
            return false;
        }
        if !self.retransmit.is_empty() || self.fin_retransmit {
            return true;
        }
        let fresh_avail = self.write_end.saturating_sub(self.next_send);
        let stream_credit = self.max_stream_data.saturating_sub(self.next_send);
        if fresh_avail > 0 && stream_credit > 0 && conn_credit > 0 {
            return true;
        }
        self.fin_queued && !self.fin_sent && self.next_send == self.write_end
    }

    fn buf_index(&self, offset: u64) -> Option<usize> {
        let Ok(delta) = usize::try_from(offset.checked_sub(self.buf_base)?) else {
            return None;
        };
        self.buf_head.checked_add(delta).filter(|&idx| idx <= self.buf.len())
    }

    /// Take up to `max_len` bytes to send. Returns `(offset, slice_start_in_buf, len, fin, fresh_bytes_consumed)`.
    fn take_send(&mut self, max_len: usize, conn_credit: u64) -> Option<(u64, usize, usize, bool, u64)> {
        if self.reset_code.is_some() || self.stopped_code.is_some() {
            return None;
        }
        // 1. Retransmissions first (do not consume fresh flow control credit).
        while let Some((start, end)) = self.retransmit.front().copied() {
            let eff_start = start.max(self.buf_base);
            let eff_end = end.min(self.write_end);
            if eff_start >= eff_end {
                self.retransmit.pop_front()?;
                continue;
            }
            let buf_idx = self.buf_index(eff_start)?;
            let take = self.buf_index(eff_end)?.checked_sub(buf_idx)?.min(max_len);
            if take == 0 {
                return None;
            }
            let Ok(taken) = u64::try_from(take) else { return None };
            let new_start = eff_start.checked_add(taken)?;
            if new_start < eff_end {
                *self.retransmit.front_mut()? = (new_start, eff_end);
            } else {
                self.retransmit.pop_front()?;
            }
            let fin = self.fin_retransmit && new_start == self.write_end;
            if fin {
                self.fin_retransmit = false;
            }
            return Some((eff_start, buf_idx, take, fin, 0));
        }

        // 2. Retransmit bare FIN if its packet was lost.
        if self.fin_retransmit && self.next_send == self.write_end {
            self.fin_retransmit = false;
            return Some((self.write_end, self.buf.len(), 0, true, 0));
        }

        // 3. Fresh unsent bytes within stream and connection flow control.
        let fresh_avail = self.write_end.saturating_sub(self.next_send);
        if fresh_avail > 0 {
            let stream_credit = self.max_stream_data.saturating_sub(self.next_send);
            let Ok(budget) = u64::try_from(max_len) else { return None };
            let allowed = fresh_avail.min(stream_credit).min(conn_credit).min(budget);
            if allowed == 0 {
                return None;
            }
            let offset = self.next_send;
            let buf_idx = self.buf_index(offset)?;
            let next = offset.checked_add(allowed)?;
            let len = self.buf_index(next)?.checked_sub(buf_idx)?;
            self.next_send = next;
            let fin = self.fin_queued && !self.fin_sent && self.next_send == self.write_end;
            if fin {
                self.fin_sent = true;
            }
            return Some((offset, buf_idx, len, fin, allowed));
        }

        // 4. Bare FIN once all bytes have been sent.
        if self.fin_queued && !self.fin_sent && self.next_send == self.write_end {
            self.fin_sent = true;
            return Some((self.write_end, self.buf.len(), 0, true, 0));
        }

        None
    }

    fn queue_lost(&mut self, offset: u64, len: usize, fin: bool) -> Result<(), TransportFailure> {
        if self.reset_code.is_some() || self.stopped_code.is_some() {
            return Ok(());
        }
        if len > 0 {
            let start = offset.max(self.buf_base);
            let len = u64::try_from(len)?;
            let end = offset.checked_add(len).filter(|&n| n <= self.next_send)
                .ok_or(TransportErrorCode::INTERNAL_ERROR)?;
            if end > start {
                with alloc = self.buf.grant() {
                    queue_retransmit_range(&mut self.retransmit, (start, end), (self.buf_base, self.next_send))?;
                }
            }
        }
        if fin && !self.fin_acked {
            self.fin_retransmit = true;
        }
        Ok(())
    }

    /// Mark `(offset, len, fin)` acknowledged. Returns `(emit_finished, became_writable)`.
    fn on_acked(&mut self, offset: u64, len: usize, fin: bool) -> Result<(bool, bool), TransportFailure> {
        if self.reset_code.is_some() || self.stopped_code.is_some() {
            return Ok((false, false));
        }
        let prev_base = self.buf_base;
        if len > 0 {
            let mut start = offset;
            let len = u64::try_from(len)?;
            let Some(mut end) = offset.checked_add(len).filter(|&n| n <= self.write_end) else {
                return Err(TransportErrorCode::INTERNAL_ERROR.into());
            };
            if let Some((&left, &right)) = self.acked.range(..start).next_back() {
                if right >= start {
                    start = left;
                }
            }
            while let Some((&left, &right)) = self.acked.range(start..=end).next() {
                end = end.max(right);
                self.acked.remove(&left).ok_or(TransportErrorCode::INTERNAL_ERROR)?;
            }
            self.acked.try_insert(start, end)?;
            if start == 0 && end > self.buf_base {
                self.buf_head = self.buf_index(end).ok_or(TransportErrorCode::INTERNAL_ERROR)?;
                self.buf_base = end;
                // Compact only when each copied byte can be charged to one ACKed byte.
                let remaining = self.buf.len().checked_sub(self.buf_head)
                    .ok_or(TransportErrorCode::INTERNAL_ERROR)?;
                if self.buf_head >= remaining {
                    self.buf.as_mut_slice().copy_within(self.buf_head.., 0);
                    self.buf.truncate(remaining);
                    self.buf_head = 0;
                }
            }
        }
        if fin {
            self.fin_acked = true;
            self.fin_retransmit = false;
        }
        let all_bytes_acked = self.buf_base == self.write_end;
        let emit_finished = self.fin_acked
            && all_bytes_acked
            && !self.finished_emitted
            && self.reset_code.is_none()
            && self.stopped_code.is_none();
        if emit_finished {
            self.finished_emitted = true;
        }
        let became_writable = self.was_blocked && self.buf_base > prev_base
            && self.reset_code.is_none() && self.stopped_code.is_none() && !self.fin_queued;
        if became_writable {
            self.was_blocked = false;
        }
        Ok((emit_finished, became_writable))
    }
}

struct RecvStreamState<'a> {
    read_offset: u64,
    highest_recv: u64,
    buffered_bytes: usize,
    chunks: BTreeMap<u64, Buffer<'a, u8>, SharedAlloc<'a>>,
    final_size: Option<u64>,
    reset_code: Option<VarInt>,
    stopped_code: Option<VarInt>,
    max_stream_data: u64,
    window: u64,
    fin_delivered: bool,
    stream_credit_granted: bool,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<RecvStreamState<'static>>() == 128);

impl<'a> RecvStreamState<'a> {
    fn new(window: u64, alloc: SharedAlloc<'a>) -> Self {
        Self {
            read_offset: 0,
            highest_recv: 0,
            buffered_bytes: 0,
            chunks: BTreeMap::new_in(alloc),
            final_size: None,
            reset_code: None,
            stopped_code: None,
            max_stream_data: window,
            window,
            fin_delivered: false,
            stream_credit_granted: false,
        }
    }

    fn has_readable(&self) -> bool {
        if self.stopped_code.is_some() {
            return false;
        }
        if self.reset_code.is_some() {
            return true;
        }
        if self.final_size == Some(self.read_offset) && !self.fin_delivered {
            return true;
        }
        self.chunks.first_key_value().is_some_and(|(&off, _)| off <= self.read_offset)
    }

    /// Insert received stream bytes. Returns `(new_conn_bytes, became_readable)`.
    fn insert(
        &mut self,
        offset: u64,
        data: &[u8],
        fin: bool,
        conn_credit: u64,
        available_chunks: &mut usize,
    ) -> Result<(u64, bool), TransportFailure> {
        let len = u64::try_from(data.len()).map_err(TransportFailure::FrameLength)?;
        let end = offset.checked_add(len)
            .filter(|&end| end <= crate::varint::VARINT_MAX)
            .ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?;
        let delta = end.saturating_sub(self.highest_recv);
        if end > self.max_stream_data || delta > conn_credit {
            return Err(TransportErrorCode::FLOW_CONTROL_ERROR.into());
        }
        if let Some(fs) = self.final_size {
            if end > fs || (fin && end != fs) {
                return Err(TransportErrorCode::FINAL_SIZE_ERROR.into());
            }
        } else if fin && end < self.highest_recv {
            return Err(TransportErrorCode::FINAL_SIZE_ERROR.into());
        }
        let was_readable = self.has_readable();
        if self.stopped_code.is_none()
            && self.reset_code.is_none()
            && !data.is_empty()
            && end > self.read_offset
        {
            let (eff_off, eff_data) = if offset < self.read_offset {
                let skip = usize::try_from(self.read_offset.saturating_sub(offset)).map_err(TransportFailure::FrameLength)?;
                (self.read_offset, data.get(skip..).ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?)
            } else {
                (offset, data)
            };
            // Store strictly disjoint intervals bounded by this stream's flow-control window.
            let window = self.max_stream_data.saturating_sub(self.read_offset);
            let cap = usize::try_from(window.min(MAX_RECEIVE_WINDOW))?;
            insert_disjoint_chunk(
                &mut self.chunks,
                available_chunks,
                &mut self.buffered_bytes,
                cap,
                TransportErrorCode::INTERNAL_ERROR,
                eff_off,
                eff_data,
            )?;
        }
        if fin {
            self.final_size = Some(end);
        }
        self.highest_recv = self.highest_recv.max(end);
        Ok((delta, !was_readable && self.has_readable()))
    }

    fn discard_chunks(&mut self, available: &mut usize) -> Result<(), TransportErrorCode> {
        *available = available.checked_add(self.chunks.len())
            .filter(|&n| n <= MAX_REASSEMBLY_CHUNKS)
            .ok_or(TransportErrorCode::INTERNAL_ERROR)?;
        self.chunks.clear();
        self.buffered_bytes = 0;
        Ok(())
    }

    fn take_readable(&mut self, max_len: usize, slots: &mut usize) -> Result<Chunk<'a>, TransportFailure> {
        let invalid = TransportErrorCode::INTERNAL_ERROR;
        let (&off, first) = self.chunks.first_key_value().ok_or(invalid)?;
        let skip = usize::try_from(self.read_offset.checked_sub(off).ok_or(invalid)?)?;
        let available = first.as_slice().get(skip..).ok_or(invalid)?;
        let take = max_len.min(available.len());
        let remaining = self.buffered_bytes.checked_sub(take).ok_or(invalid)?;
        let next = self.read_offset.checked_add(u64::try_from(take)?).ok_or(invalid)?;
        // Keep a partial chunk in place. Small reads copy only the bytes returned.
        let bytes = if take < available.len() {
            let mut chunk = Buffer::new(*self.chunks.allocator());
            chunk.try_extend_from_slice(available.get(..take).ok_or(invalid)?)?;
            chunk
        } else {
            let released = slots.checked_add(1).filter(|&n| n <= MAX_REASSEMBLY_CHUNKS).ok_or(invalid)?;
            let (_, mut chunk) = self.chunks.pop_first().ok_or(invalid)?;
            *slots = released;
            if skip > 0 {
                chunk.as_slice().get(skip..).ok_or(invalid)?;
                chunk.as_mut_slice().copy_within(skip.., 0);
                chunk.truncate(take);
            }
            chunk
        };
        self.buffered_bytes = remaining;
        self.read_offset = next;
        Ok(Chunk { bytes })
    }

    /// If receive window is half-consumed, compute a new `MAX_STREAM_DATA` limit.
    fn maybe_replenish_window(&mut self) -> Option<u64> {
        if self.final_size.is_some() || self.reset_code.is_some() || self.stopped_code.is_some() {
            return None;
        }
        let target = self.read_offset.checked_add(self.window)?.min(crate::varint::VARINT_MAX);
        let increase = target.checked_sub(self.max_stream_data)?;
        if increase > 0 && (target == crate::varint::VARINT_MAX || increase >= self.window.checked_div(2)?) {
            self.max_stream_data = target;
            Some(target)
        } else {
            None
        }
    }
}

enum TlsRole<'a> {
    Client {
        tls: TlsBox<'a, QuicTlsClient>,
        verifier: Arc<dyn CertVerifier + Send + Sync, SharedAlloc<'a>>,
    },
    Server {
        tls: TlsBox<'a, QuicTlsServer>,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum CloseCode {
    Application(VarInt),
    Transport(TransportErrorCode),
}

impl CloseCode {
    fn encode(
        self,
        space: PnSpaceId,
        reason: &[u8],
        frame_limit: usize,
        out: &mut Buffer<'_, u8>,
    ) -> Result<(), TransportFailure> {
        match self {
            Self::Application(code) if space == PnSpaceId::AppData => {
                out.put_connection_close_app(code, reason)
            }
            // RFC 9000 §10.2.3: never expose application details at lower levels.
            Self::Application(_) => {
                out.put_connection_close_transport(TransportErrorCode::APPLICATION_ERROR, &[])
            }
            Self::Transport(code) => {
                // A large Retry token may leave little room for an Initial.
                // Drop the entire reason to avoid splitting a UTF-8 code point.
                let reason: &[u8] = if reason.len().saturating_add(12) > frame_limit { &[] } else { reason };
                out.put_connection_close_transport(code, reason)
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum CloseState {
    Open,
    Closing { code: CloseCode, deadline: Duration, next: Option<PnSpaceId>, rx_count: u32 },
    Draining { deadline: Duration },
    Drained,
}

struct AcceptedRetry<'a> {
    source_connection_id: ConnectionId,
    token: Buffer<'a, u8>,
}

// RFC 9001 §6.5. Reordering can lower the smallest current PN and raise
// the largest previous PN, but the two ranges must never overlap.
#[derive(Default)]
struct PhaseBounds {
    previous_floor: u64,
    current_floor: u64,
    current_min: Option<u64>,
}

impl PhaseBounds {
    fn advance(&mut self, largest: Option<u64>, pn: u64) {
        self.previous_floor = self.current_floor;
        self.current_floor = largest.map_or(0, |n| n.saturating_add(1));
        self.current_min = Some(pn);
    }

    fn record_current(&mut self, pn: u64) -> bool {
        if pn < self.current_floor {
            return false;
        }
        self.current_min = Some(self.current_min.map_or(pn, |n| n.min(pn)));
        true
    }

    fn record_previous(&mut self, pn: u64) -> bool {
        if pn < self.previous_floor || self.current_min.map_or(true, |n| pn >= n) {
            return false;
        }
        self.current_floor = self.current_floor.max(pn.saturating_add(1));
        true
    }
}

#[cfg(test)]
mod epoch_tests {
    use super::{Buffer, CloseCode, CryptoRecv, Duration, PhaseBounds, PnSpace, PnSpaceId, TransportErrorCode, VarInt};

    #[test]
    fn largest_received_survives_range_merge_and_eviction() {
        let mut space = PnSpace::new(blaze_own::testing::heap().shared());
        assert_eq!(space.largest_recv_pn(), None);
        for pn in (0..=512).step_by(2) {
            assert!(space.record_recv(pn, Duration::from_millis(pn)));
        }
        assert_eq!(space.recv_floor, 1);
        assert!(!space.record_recv(0, Duration::from_millis(513)));
        assert!(space.record_recv(511, Duration::from_millis(514)));
        assert!(space.last_recv_reordered);
        assert_eq!(space.largest_recv_pn(), Some(512));
        assert_eq!(space.largest_recv_time, Duration::from_millis(512));
        assert!(space.record_recv(513, Duration::from_millis(515)));
        assert!(!space.last_recv_reordered);
        assert_eq!(space.largest_recv_pn(), Some(513));
        assert_eq!(space.largest_recv_time, Duration::from_millis(515));
    }

    #[test]
    fn application_close_details_only_appear_in_one_rtt() {
        let mut payload = Buffer::new(blaze_own::testing::heap().shared());
        let code = CloseCode::Application(VarInt::from_u32(42));
        for space in [PnSpaceId::Initial, PnSpaceId::Handshake] {
            assert_eq!(code.encode(space, b"bye", 20, &mut payload), Ok(()));
            assert_eq!(payload.as_slice(), &[0x1c, 0x0c, 0, 0]);
            payload.clear();
        }
        assert_eq!(code.encode(PnSpaceId::AppData, b"bye", 20, &mut payload), Ok(()));
        assert_eq!(payload.as_slice(), b"\x1d\x2a\x03bye");
    }

    #[test]
    fn past_crypto_level_only_permits_retransmission() {
        let alloc = blaze_own::testing::heap().shared();
        let mut recv = CryptoRecv::new(alloc);
        crate::must_ok(recv.insert(0, b"hello", false), "receive stream operation");
        let mut bytes = Buffer::new(alloc);
        assert_eq!(recv.drain_contiguous(&mut bytes), Ok(()));
        crate::must_ok(recv.insert(2, b"llo", true), "receive stream operation");
        assert_eq!(recv.insert(4, b"o!", true), Err(TransportErrorCode::PROTOCOL_VIOLATION.into()));
        assert_eq!(recv.insert(77, b"x", true), Err(TransportErrorCode::PROTOCOL_VIOLATION.into()));
        assert_eq!(recv.buffered_bytes, 0);
    }

    #[test]
    fn reordered_phase_ranges_can_shrink_the_gap_but_never_overlap() {
        let mut bounds = PhaseBounds::default();
        bounds.advance(Some(8), 20);
        assert!(bounds.record_current(16));
        assert!(!bounds.record_previous(17));
        assert!(bounds.record_previous(13));
        assert!(!bounds.record_current(12));
        assert!(bounds.record_current(14));
        bounds.advance(Some(20), 25);
        assert!(!bounds.record_previous(13));
        assert!(bounds.record_previous(22));
        assert!(!bounds.record_current(22));
    }
}

/// A single sans-IO QUIC connection (RFC 9000 / 9001 / 9002 / 9221).
pub struct Connection<'a> {
    alloc: SharedAlloc<'a>,
    side: Side,
    remote: SocketAddr,
    local_cid: ConnectionId,
    orig_dcid: ConnectionId,
    remote_cid: ConnectionId,
    retry: Option<AcceptedRetry<'a>>,
    peer_scid_locked: bool,
    has_authenticated_pkt: bool,
    addr_validated: bool,
    bytes_received_before_validation: usize,
    bytes_sent_before_validation: usize,
    max_udp_payload: usize,
    local_transport: TransportConfig,
    peer_params: TransportParams,
    remembered_0rtt_params: Option<TransportParams>,
    tls: TlsRole<'a>,

    // Encryption keys per level.
    initial_keys: Option<QuicKeyPair>,
    zero_rtt_keys: Option<QuicPacketKeys>,
    handshake_keys: Option<QuicKeyPair>,
    one_rtt_keys: Option<QuicKeyPair>,
    one_rtt_key_phase: bool,
    previous_remote_keys: Option<(QuicPacketKeys, Duration)>,
    phase_bounds: PhaseBounds,
    next_one_rtt_keys: Option<QuicKeyPair>,

    // CRYPTO buffers per level.
    crypto_send: [CryptoSend<'a>; 3], // Initial=0, Handshake=1, OneRtt=2
    crypto_recv: [CryptoRecv<'a>; 3],

    // Packet number spaces & RFC 9002 recovery.
    spaces: [PnSpace<'a>; 3],
    smoothed_rtt: Duration,
    rttvar: Duration,
    min_rtt: Duration,
    latest_rtt: Duration,
    has_rtt_sample: bool,
    pto_count: u32,
    pto_probes_remaining: u8,
    bytes_in_flight: usize,
    cwnd: usize,
    ssthresh: usize,
    congestion_recovery_start: Option<Duration>,

    // Connection lifecycle & timers.
    connected: bool,
    handshake_confirmed: bool,
    has_0rtt: bool,
    accepted_0rtt: bool,
    pending_replay_check: bool,
    last_activity: Duration,
    sent_since_last_recv: bool,
    last_send: Duration,
    close_state: CloseState,
    close_reason: CloseReason,
    lost_emitted: bool,

    // Stream multiplexing & flow control.
    next_local_bidi: u64,
    next_local_uni: u64,
    max_local_bidi: u64,
    max_local_uni: u64,
    next_peer_bidi: u64,
    next_peer_uni: u64,
    max_peer_bidi: u64,
    max_peer_uni: u64,
    closed_peer_bidi: u64,
    closed_peer_uni: u64,
    peer_max_data: u64,
    total_sent_data: u64,
    local_max_data: u64,
    total_recv_data: u64,
    total_consumed_data: u64,
    pending_streams: BTreeSet<StreamId, SharedAlloc<'a>>,
    send_streams: BTreeMap<StreamId, SendStreamState<'a>, SharedAlloc<'a>>,
    recv_streams: BTreeMap<StreamId, RecvStreamState<'a>, SharedAlloc<'a>>,
    // Flow control bounds payload bytes. Bound metadata across all streams too.
    available_stream_chunks: usize,
    next_accept_bidi: u64,
    next_accept_uni: u64,
    pending_controls: VecDeque<RetransmitControl>,
    pending_path_responses: VecDeque<[u8; 8]>,

    // RFC 9221 unreliable datagrams.
    send_datagrams: VecDeque<Buffer<'a, u8>>,
    recv_datagrams: VecDeque<Buffer<'a, u8>>,
    recv_datagram_bytes: usize,

    // Buffered 0-RTT packets received by server before ClientHello / replay check completed.
    buffered_0rtt: Buffer<'a, Buffer<'a, u8>>,

    // Outbound events.
    events: VecDeque<Event<'a>>,
    endpoint_events: VecDeque<EndpointEvent>,
}

impl Drop for Connection<'_> {
    fn drop(&mut self) {
        let grant = self.alloc.local();
        let control = (
            replace_linear(&mut self.pending_controls, VecDeque::new()),
            replace_linear(&mut self.pending_path_responses, VecDeque::new()),
        );
        let datagrams = (
            replace_linear(&mut self.send_datagrams, VecDeque::new()),
            replace_linear(&mut self.recv_datagrams, VecDeque::new()),
        );
        let events = (
            replace_linear(&mut self.events, VecDeque::new()),
            replace_linear(&mut self.endpoint_events, VecDeque::new()),
        );
        (control, (datagrams, events)).drop_with(grant);
    }
}

pub(crate) struct ClientOpen<'a> {
    pub(crate) now: Duration,
    pub(crate) remote: SocketAddr,
    pub(crate) local_cid: ConnectionId,
    pub(crate) remote_cid: ConnectionId,
    pub(crate) max_udp_payload: usize,
    pub(crate) config: ClientConfig<'a>,
    pub(crate) seed: [u8; 64],
    pub(crate) now_unix_secs: u64,
}

pub(crate) struct ServerOpen {
    pub(crate) now: Duration,
    pub(crate) remote: SocketAddr,
    pub(crate) local_cid: ConnectionId,
    pub(crate) orig_dcid: ConnectionId,
    pub(crate) remote_cid: ConnectionId,
    pub(crate) max_udp_payload: usize,
    pub(crate) seed: [u8; 64],
    pub(crate) now_unix_secs: u64,
}

struct CommonOpen<'a> {
    side: Side,
    now: Duration,
    remote: SocketAddr,
    local_cid: ConnectionId,
    orig_dcid: ConnectionId,
    remote_cid: ConnectionId,
    max_udp_payload: usize,
    local_transport: TransportConfig,
    peer_params: TransportParams,
    remembered_0rtt_params: Option<TransportParams>,
    tls: TlsRole<'a>,
    initial_keys: QuicKeyPair,
    has_0rtt: bool,
}

impl<'a> Connection<'a> {
    pub(crate) fn new_client(
        open: ClientOpen<'a>,
        server_name: &str,
        ticket: Option<&QuicTicketData>,
        alloc: SharedAlloc<'a>,
    ) -> Result<Self, ConnectError> {
        let sni = ServerName::try_from_str(server_name)?;
        let local_transport = open.config.transport.bounded_receive();
        let local_tp = TransportParams::from_config(
            &local_transport,
            open.local_cid,
            None,
            open.max_udp_payload,
        );
        let mut tp_buf = [0u8; MAX_QUIC_TRANSPORT_PARAMS_LEN];
        let tp_len = local_tp
            .encode(&mut tp_buf)
            .ok_or(ConnectError::Tls(TlsError::BufferFull))?;

        let (tls, mut init_out) = QuicTlsClient::new(
            &open.config.tls,
            sni,
            tp_buf.get(..tp_len).ok_or(ConnectError::Tls(TlsError::BufferFull))?,
            ticket,
            ClientEntropy::from_seed(open.seed),
            open.now_unix_secs,
        )?;

        let has_0rtt = tls.has_0rtt();
        let remembered_tp = tls
            .peer_transport_params()
            .map(TransportParams::decode_remembered)
            .transpose()
            .map_err(ConnectError::CachedParameters)?;
        let peer_params = remembered_tp.unwrap_or_default();

        let initial_keys = derive_initial_keys(open.remote_cid.as_bytes(), true);
        let mut conn = Self::new_common(
            CommonOpen {
                side: Side::Client,
                now: open.now,
                remote: open.remote,
                local_cid: open.local_cid,
                orig_dcid: open.remote_cid,
                remote_cid: open.remote_cid,
                max_udp_payload: open.max_udp_payload,
                local_transport,
                peer_params,
                remembered_0rtt_params: if has_0rtt { remembered_tp } else { None },
                tls: TlsRole::Client {
                    tls: TlsBox::try_new(tls, alloc).map_err(ConnectError::Allocation)?,
                    verifier: open.config.verifier,
                },
                initial_keys,
                has_0rtt,
            },
            alloc,
        )?;
        conn.apply_tls_output(&mut init_out, open.now);
        Ok(conn)
    }

    pub(crate) fn new_server(
        open: ServerOpen,
        config: &ServerConfig,
        alloc: SharedAlloc<'a>,
    ) -> Result<Self, ConnectError> {
        let local_transport = config.transport.bounded_receive();
        let local_tp = TransportParams::from_config(
            &local_transport,
            open.local_cid,
            Some(open.orig_dcid),
            open.max_udp_payload,
        );
        let mut tp_buf = [0u8; MAX_QUIC_TRANSPORT_PARAMS_LEN];
        let tp_len = local_tp.encode(&mut tp_buf).ok_or(TlsError::BufferFull)?;

        let tls = QuicTlsServer::new(
            &config.tls,
            tp_buf.get(..tp_len).ok_or(TlsError::BufferFull)?,
            ServerEntropy::from_seed(open.seed),
            open.now_unix_secs,
        )?;
        let initial_keys = derive_initial_keys(open.orig_dcid.as_bytes(), false);
        Self::new_common(
            CommonOpen {
                side: Side::Server,
                now: open.now,
                remote: open.remote,
                local_cid: open.local_cid,
                orig_dcid: open.orig_dcid,
                remote_cid: open.remote_cid,
                max_udp_payload: open.max_udp_payload,
                local_transport,
                peer_params: TransportParams::default(),
                remembered_0rtt_params: None,
                tls: TlsRole::Server {
                    tls: TlsBox::try_new(tls, alloc).map_err(ConnectError::Allocation)?,
                },
                initial_keys,
                has_0rtt: false,
            },
            alloc,
        )
    }

    fn new_common(open: CommonOpen<'a>, alloc: SharedAlloc<'a>) -> Result<Self, ConnectError> {
        let max_local_bidi = open.peer_params.initial_max_streams_bidi;
        let max_local_uni = open.peer_params.initial_max_streams_uni;
        let peer_max_data = open.peer_params.initial_max_data;
        let mut conn = Self {
            alloc,
            side: open.side,
            remote: open.remote,
            local_cid: open.local_cid,
            orig_dcid: open.orig_dcid,
            remote_cid: open.remote_cid,
            retry: None,
            peer_scid_locked: open.side == Side::Server,
            has_authenticated_pkt: false,
            addr_validated: open.side == Side::Client,
            bytes_received_before_validation: 0,
            bytes_sent_before_validation: 0,
            max_udp_payload: open.max_udp_payload,
            local_transport: open.local_transport,
            peer_params: open.peer_params,
            remembered_0rtt_params: open.remembered_0rtt_params,
            tls: open.tls,
            initial_keys: Some(open.initial_keys),
            zero_rtt_keys: None,
            handshake_keys: None,
            one_rtt_keys: None,
            one_rtt_key_phase: false,
            previous_remote_keys: None,
            phase_bounds: PhaseBounds::default(),
            next_one_rtt_keys: None,
            crypto_send: [CryptoSend::new(alloc), CryptoSend::new(alloc), CryptoSend::new(alloc)],
            crypto_recv: [CryptoRecv::new(alloc), CryptoRecv::new(alloc), CryptoRecv::new(alloc)],
            spaces: [PnSpace::new(alloc), PnSpace::new(alloc), PnSpace::new(alloc)],
            smoothed_rtt: INITIAL_RTT,
            rttvar: INITIAL_RTTVAR,
            min_rtt: INITIAL_RTT,
            latest_rtt: INITIAL_RTT,
            has_rtt_sample: false,
            pto_count: 0,
            pto_probes_remaining: 0,
            bytes_in_flight: 0,
            cwnd: open.max_udp_payload.saturating_mul(10).min(14_720),
            ssthresh: usize::MAX,
            congestion_recovery_start: None,
            connected: false,
            handshake_confirmed: false,
            has_0rtt: open.has_0rtt,
            accepted_0rtt: false,
            pending_replay_check: false,
            last_activity: open.now,
            sent_since_last_recv: false,
            last_send: open.now,
            close_state: CloseState::Open,
            close_reason: CloseReason::empty(),
            lost_emitted: false,
            next_local_bidi: 0,
            next_local_uni: 0,
            max_local_bidi,
            max_local_uni,
            next_peer_bidi: 0,
            next_peer_uni: 0,
            max_peer_bidi: open.local_transport.initial_max_streams_bidi,
            max_peer_uni: open.local_transport.initial_max_streams_uni,
            closed_peer_bidi: 0,
            closed_peer_uni: 0,
            peer_max_data,
            total_sent_data: 0,
            local_max_data: open.local_transport.initial_max_data,
            total_recv_data: 0,
            total_consumed_data: 0,
            pending_streams: BTreeSet::new_in(alloc),
            send_streams: BTreeMap::new_in(alloc),
            recv_streams: BTreeMap::new_in(alloc),
            available_stream_chunks: MAX_REASSEMBLY_CHUNKS,
            next_accept_bidi: 0,
            next_accept_uni: 0,
            pending_controls: VecDeque::new(),
            pending_path_responses: VecDeque::new(),
            send_datagrams: VecDeque::new(),
            recv_datagrams: VecDeque::new(),
            recv_datagram_bytes: 0,
            buffered_0rtt: Buffer::new(alloc),
            events: VecDeque::new(),
            endpoint_events: VecDeque::new(),
        };
        // Establish teardown before either allocation. Keep a terminal event slot
        // and space for a replay check, a reset route and Drained.
        with alloc = conn.alloc.local() {
            conn.events.try_reserve(1).map_err(ConnectError::Allocation)?;
            conn.endpoint_events.try_reserve(3).map_err(ConnectError::Allocation)?;
        }
        Ok(conn)
    }

    pub(crate) const fn has_received_authenticated_packet(&self) -> bool {
        self.has_authenticated_pkt
    }

    // -----------------------------------------------------------------------
    // Public Status & Event Polling
    // -----------------------------------------------------------------------

    #[inline]
    #[must_use]
    pub const fn side(&self) -> Side {
        self.side
    }

    #[inline]
    #[must_use]
    pub const fn is_handshaking(&self) -> bool {
        !self.connected
    }

    #[inline]
    #[must_use]
    pub const fn is_closed(&self) -> bool {
        !matches!(self.close_state, CloseState::Open)
    }

    #[inline]
    #[must_use]
    pub const fn is_drained(&self) -> bool {
        matches!(self.close_state, CloseState::Drained)
    }

    #[inline]
    #[must_use]
    pub const fn has_0rtt(&self) -> bool {
        self.has_0rtt
    }

    #[inline]
    #[must_use]
    pub const fn accepted_0rtt(&self) -> bool {
        self.accepted_0rtt
    }

    #[inline]
    #[must_use]
    pub fn remote_address(&self) -> SocketAddr {
        self.remote
    }

    pub fn poll(&mut self) -> Option<Event<'a>> {
        self.events.pop_front()
    }

    pub fn poll_endpoint_events(&mut self) -> Option<EndpointEvent> {
        self.endpoint_events.pop_front()
    }

    // -----------------------------------------------------------------------
    // Streams & Datagrams Handles
    // -----------------------------------------------------------------------

    pub fn streams(&mut self) -> Streams<'_, 'a> {
        Streams { conn: self }
    }

    pub fn send_stream(&mut self, id: StreamId) -> SendStream<'_, 'a> {
        if let Err(code) = self.materialize_peer_stream(id) {
            self.close_transport(self.last_activity, code, b"stream state limit");
        }
        SendStream { conn: self, id }
    }

    pub fn recv_stream(&mut self, id: StreamId) -> RecvStream<'_, 'a> {
        if let Err(code) = self.materialize_peer_stream(id) {
            self.close_transport(self.last_activity, code, b"stream state limit");
        }
        RecvStream { conn: self, id }
    }

    pub fn datagrams(&mut self) -> Datagrams<'_, 'a> {
        Datagrams { conn: self }
    }

    // -----------------------------------------------------------------------
    // Close & Timers
    // -----------------------------------------------------------------------

    /// Close this connection with an application error code (`CONNECTION_CLOSE` `0x1D`).
    pub fn close(&mut self, now: Duration, error_code: VarInt, reason: &[u8]) {
        if !matches!(self.close_state, CloseState::Open) {
            return;
        }
        let drain_dur = self.pto_duration(true).saturating_mul(3);
        self.close_reason = CloseReason::from_bytes(reason);
        self.close_state = CloseState::Closing {
            code: CloseCode::Application(error_code),
            deadline: now.saturating_add(drain_dur),
            next: Some(PnSpaceId::Initial),
            rx_count: 0,
        };
        self.emit_lost(ConnectionError::LocallyClosed);
    }

    fn close_transport(&mut self, now: Duration, failure: impl Into<TransportFailure>, reason: &[u8]) {
        if !matches!(self.close_state, CloseState::Open) {
            return;
        }
        let drain_dur = self.pto_duration(true).saturating_mul(3);
        // Never expose allocator layouts or type names to the peer.
        let failure = failure.into();
        let code = failure.code();
        let (reason, local): (&[u8], Option<&dyn core::fmt::Display>) = match &failure {
            TransportFailure::Code(_) => (reason, None),
            TransportFailure::Seal(error) => (b"packet sealing failed", Some(error)),
            TransportFailure::FrameLength(error) => (b"frame length or offset out of range", Some(error)),
            TransportFailure::Integer(error) => (b"transport integer out of range", Some(error)),
            TransportFailure::Allocation(error) => {
                let public: &[u8] = match error {
                    blaze_own::AllocFailure::CapacityOverflow { .. } => b"capacity overflow",
                    blaze_own::AllocFailure::Refused { .. } => b"allocation refused",
                };
                (public, Some(error))
            }
        };
        self.close_reason = CloseReason::from_bytes(reason);
        self.close_state = CloseState::Closing {
            code: CloseCode::Transport(code),
            deadline: now.saturating_add(drain_dur),
            next: Some(PnSpaceId::Initial),
            rx_count: 0,
        };
        self.emit_lost(ConnectionError::TransportError(TransportError {
            code,
            reason: match local {
                Some(error) => CloseReason::from_display(error),
                None => self.close_reason.clone(),
            },
        }));
    }

    fn queue_event(&mut self, event: Event<'a>) {
        // Keep one slot for the terminal ConnectionLost notification.
        if self.events.len() >= MAX_PENDING_EVENTS.saturating_sub(1) {
            self.close_transport(self.last_activity, TransportErrorCode::INTERNAL_ERROR, b"event queue full");
            return;
        }
        let queued = with alloc = self.alloc.local() {
            self.events.try_reserve(2)
                .and_then(|()| self.events.try_push_back(event).map_err(|error| error.why))
        };
        if let Err(error) = queued {
            self.close_transport(self.last_activity, error, b"event queue allocation");
        }
    }

    fn queue_endpoint_event(&mut self, event: EndpointEvent) {
        // Each event has a dedicated slot reserved at construction.
        with alloc = self.alloc.local() { self.endpoint_events.push_back(event) }
    }

    fn queue_control(&mut self, control: RetransmitControl) {
        if self.pending_controls.len() >= MAX_PENDING_CONTROLS {
            self.close_transport(self.last_activity, TransportErrorCode::INTERNAL_ERROR, b"control queue full");
            return;
        }
        let queued = with alloc = self.alloc.local() { self.pending_controls.try_push_back(control) };
        if let Err(error) = queued {
            self.close_transport(self.last_activity, error, b"control queue allocation");
        }
    }

    fn emit_lost(&mut self, reason: ConnectionError) {
        if !self.lost_emitted {
            self.lost_emitted = true;
            with alloc = self.alloc.local() { self.events.push_back(Event::ConnectionLost { reason }) }
        }
    }

    /// Discard encryption keys and atomically clear all recovery state & in-flight bytes for `space_idx`.
    fn discard_space(&mut self, space_idx: usize) {
        let (Some(sp), Some(crypto)) = (self.spaces.get_mut(space_idx), self.crypto_send.get_mut(space_idx)) else {
            self.close_transport(self.last_activity, TransportErrorCode::INTERNAL_ERROR, b"invalid discard space");
            return;
        };
        match space_idx {
            0 => self.initial_keys = None,
            1 => self.handshake_keys = None,
            2.. => {}
        }
        for pkt in sp.sent.values() {
            self.bytes_in_flight = self.bytes_in_flight.saturating_sub(pkt.size);
        }
        sp.sent.clear();
        sp.loss_time = None;
        sp.ack_due = None;
        sp.ack_needed = false;
        sp.ping_needed = false;
        self.pto_count = 0;
        self.pto_probes_remaining = 0;
        crypto.retransmit.clear();
        crypto.next_send = crypto.buf.len();
    }

    fn peer_max_ack_delay(&self) -> Duration {
        Duration::from_millis(self.peer_params.max_ack_delay_ms)
    }

    fn effective_idle_timeout(&self) -> Option<Duration> {
        let local = self.local_transport.max_idle_timeout.filter(|t| !t.is_zero());
        let peer = (self.peer_params.max_idle_timeout_ms > 0)
            .then(|| Duration::from_millis(self.peer_params.max_idle_timeout_ms));
        let negotiated = match (local, peer) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (Some(a), None) => Some(a),
            (None, Some(b)) => Some(b),
            (None, None) => None,
        }?;
        // RFC 9000 §10.1: idle timeout is max(negotiated_idle_timeout, 3 * current_PTO).
        Some(negotiated.max(self.pto_duration(self.handshake_confirmed).saturating_mul(3)))
    }

    fn pto_duration(&self, include_max_ack_delay: bool) -> Duration {
        let mut base = self.smoothed_rtt.saturating_add(self.rttvar.saturating_mul(4).max(GRANULARITY));
        if include_max_ack_delay {
            base = base.saturating_add(self.peer_max_ack_delay());
        }
        base
    }

    /// RFC 9002 §6.2.1: earliest PTO across active packet number spaces with ack-eliciting packets in flight.
    fn pto_deadline(&self) -> Option<(usize, Duration)> {
        if !matches!(self.close_state, CloseState::Open)
            || self.pto_probes_remaining != 0
            || self.spaces.iter().any(|space| space.loss_time.is_some())
        {
            return None;
        }
        // Apply exponential backoff only to probes. Applying it to the idle
        // timeout would move that deadline forward on every unanswered probe.
        let probe_delay = |include_delay: bool| {
            let mut base = self.pto_duration(include_delay);
            let mut shift = self.pto_count;
            while shift > 0 && base != Duration::MAX {
                let step = shift.min(31);
                base = base.saturating_mul(2u32.saturating_pow(step));
                shift = shift.saturating_sub(step);
            }
            base
        };
        // RFC 9002 §6.2.2: a client may need to open the server's
        // amplification window even after all Initial packets were ACKed.
        let [initial, handshake, _] = &self.spaces;
        if self.side == Side::Client && !self.handshake_confirmed
            && handshake.largest_acked.is_none()
            && initial.last_ack_eliciting_sent().is_none()
            && handshake.last_ack_eliciting_sent().is_none()
        {
            let idx = if self.handshake_keys.is_some() { 1 } else { 0 };
            return self.last_activity.max(self.last_send).checked_add(probe_delay(false))
                .map(|due| (idx, due));
        }
        let mut best: Option<(usize, Duration)> = None;
        for (space_idx, space) in self.spaces.iter().enumerate() {
            let active = match space_idx {
                0 => self.initial_keys.is_some(),
                1 => self.handshake_keys.is_some(),
                2.. => self.handshake_confirmed,
            };
            if !active {
                continue;
            }
            if let Some(t) = space.last_ack_eliciting_sent() {
                let include_delay = space_idx == PnSpaceId::AppData.index() && self.handshake_confirmed;
                if let Some(due) = t.checked_add(probe_delay(include_delay)) {
                    if best.map_or(true, |(_, cur)| due < cur) {
                        best = Some((space_idx, due));
                    }
                }
            }
        }
        best
    }

    /// Next deadline at which [`Self::handle_timeout`] must be called.
    #[must_use]
    pub fn poll_timeout(&self) -> Option<Duration> {
        match self.close_state {
            CloseState::Drained => return None,
            CloseState::Closing { deadline, .. } | CloseState::Draining { deadline } => {
                return Some(deadline);
            }
            CloseState::Open => {}
        }
        let mut next: Option<Duration> = None;
        let mut consider = |d: Option<Duration>| {
            if let Some(t) = d {
                next = Some(next.map_or(t, |cur| cur.min(t)));
            }
        };
        if let Some(idle) = self.effective_idle_timeout() {
            consider(self.last_activity.checked_add(idle));
        }
        for space in &self.spaces {
            consider(space.loss_time);
            consider(space.ack_due);
        }
        if let Some((_, expiry)) = &self.previous_remote_keys {
            consider(Some(*expiry));
        }
        consider(self.pto_deadline().map(|(_, due)| due));
        let [_, _, app] = &self.spaces;
        if self.connected && !app.ping_needed {
            consider(self.local_transport.keep_alive_interval.and_then(|ka| self.last_send.checked_add(ka)));
        }
        next
    }

    /// Advance connection timers to `now`.
    pub fn handle_timeout(&mut self, now: Duration) {
        match self.close_state {
            CloseState::Drained => return,
            CloseState::Closing { deadline, .. } | CloseState::Draining { deadline } => {
                if now >= deadline {
                    self.close_state = CloseState::Drained;
                    self.queue_endpoint_event(EndpointEvent::Drained);
                }
                return;
            }
            CloseState::Open => {}
        }

        if self.previous_remote_keys.as_ref().is_some_and(|(_, expiry)| now >= *expiry) {
            self.previous_remote_keys = None;
        }

        // 1. Idle timeout.
        if self.effective_idle_timeout().is_some_and(|idle| now.saturating_sub(self.last_activity) >= idle) {
            self.close_state = CloseState::Drained;
            self.emit_lost(ConnectionError::TimedOut);
            self.queue_endpoint_event(EndpointEvent::Drained);
            return;
        }

        // 2. Time-based loss detection per space.
        for space_idx in 0..self.spaces.len() {
            if self.spaces.get(space_idx).and_then(|sp| sp.loss_time).is_some_and(|t| now >= t) {
                with alloc = self.alloc.local() {
                    self.detect_losses(space_idx, now);
                }
            }
        }

        // 3. Delayed ACK timers.
        for space in &mut self.spaces {
            if space.ack_due.is_some_and(|due| now >= due) {
                space.ack_due = None;
                space.ack_needed = true;
            }
        }

        // 4. Probe Timeout (PTO — RFC 9002 §6.2.4: keep sent packets tracked, send ack-eliciting probes).
        if let Some((pto_space, _)) = self.pto_deadline().filter(|&(_, due)| now >= due) {
            let Some(space) = self.spaces.get_mut(pto_space) else {
                self.close_transport(now, TransportErrorCode::INTERNAL_ERROR, b"invalid probe space");
                return;
            };
            space.ping_needed = true;
            self.pto_count = self.pto_count.saturating_add(1);
            self.pto_probes_remaining = 1;
            self.queue_pto_probe_data(pto_space);
        }

        // 5. Keep-alive PING.
        if self.connected
            && self.local_transport.keep_alive_interval.is_some_and(|ka| now.saturating_sub(self.last_send) >= ka)
        {
            let [_, _, app] = &mut self.spaces;
            app.ping_needed = true;
        }
    }

    // -----------------------------------------------------------------------
    // Inbound Datagram Processing
    // -----------------------------------------------------------------------

    /// Feed an inbound event routed by [`crate::Endpoint`].
    pub fn handle_event(&mut self, event: ConnectionEvent<'a>) {
        match event {
            ConnectionEvent::Datagram { now, remote, bytes } => {
                let consumed = self.handle_datagram_inner(now, remote, bytes.as_slice(), None);
                if let Some(nonce) = consumed {
                    // Only one nonce can be outstanding. Reserve the remaining slot for Drained.
                    if !self.endpoint_events.is_empty() {
                        self.close_transport(now, TransportErrorCode::INTERNAL_ERROR,
                            b"duplicate replay check");
                        return;
                    }
                    self.queue_endpoint_event(EndpointEvent::CheckTicketNonce(nonce));
                }
            }
            ConnectionEvent::ResetRouteFailed => {
                self.close_transport(self.last_activity, TransportErrorCode::INTERNAL_ERROR,
                    b"stateless reset route registration failed");
            }
            ConnectionEvent::TicketNonceResult { accepted } => {
                if !self.pending_replay_check {
                    return;
                }
                self.pending_replay_check = false;
                if !matches!(self.close_state, CloseState::Open) {
                    self.zero_rtt_keys = None;
                    self.buffered_0rtt.clear();
                    return;
                }
                if !accepted {
                    self.zero_rtt_keys = None;
                    self.accepted_0rtt = false;
                    self.buffered_0rtt.clear();
                    // TLS committed acceptance to its transcript. We cannot
                    // change that decision and continue this handshake.
                    self.close_transport(self.last_activity, TransportErrorCode::CONNECTION_REFUSED,
                        b"early data replay rejected");
                } else {
                    self.replay_buffered_0rtt(self.last_activity);
                }
            }
        }
    }

    pub(crate) fn handle_datagram_with_replay_check(
        &mut self,
        now: Duration,
        remote: SocketAddr,
        datagram: &[u8],
        is_ticket_replayed: &impl Fn(&[u8; 8]) -> bool,
    ) -> Option<[u8; 8]> {
        self.handle_datagram_inner(now, remote, datagram, Some(is_ticket_replayed))
    }

    fn cid_matches_local(&self, dcid: &ConnectionId, header: &PacketHeader) -> bool {
        // Reordered early data still addresses the client's original DCID.
        *dcid == self.local_cid
            || (self.side == Side::Server
                && *dcid == self.orig_dcid
                && (!self.handshake_confirmed
                    || (self.zero_rtt_keys.is_some()
                        && matches!(header, PacketHeader::Long { ty: LongPacketType::ZeroRtt, .. }))))
    }

    fn initial_token(&self) -> &[u8] {
        match &self.retry {
            Some(retry) => retry.token.as_slice(),
            None => &[],
        }
    }

    fn initial_frame_limit(&self, token_len: usize) -> usize {
        // The server can replace the Retry SCID with a full-length Initial SCID.
        // Each length fits in two bytes at the guaranteed 1200-byte path MTU.
        let fixed = 7 + crate::MAX_CID_LEN + 2 + 2 + 4 + blaze_tls::AEAD_TAG_LEN;
        let overhead = fixed.saturating_add(self.local_cid.len()).saturating_add(token_len);
        crate::DEFAULT_MAX_UDP_PAYLOAD.saturating_sub(overhead).min(MAX_FRAME_PAYLOAD)
    }

    // RFC 9000 §17.2.5. The envelope parser already checked version, destination
    // CID length, and the presence of a nonempty token followed by a full tag.
    fn handle_retry(&mut self, now: Duration, scid: ConnectionId, packet: &[u8], token_start: usize) {
        if self.side != Side::Client || self.retry.is_some() || self.has_authenticated_pkt
            || !self.spaces.first().is_some_and(|sp| sp.next_pn != 0) || scid == self.orig_dcid
        {
            return;
        }
        let Some(end) = packet.len().checked_sub(blaze_tls::AEAD_TAG_LEN) else { return };
        let Some(body) = packet.get(..end) else { return };
        let Some(tag) = packet.get(end..) else { return };
        let Some(token) = body.get(token_start..).filter(|t| !t.is_empty()) else { return };
        // One ACK range needs at most 19 bytes, plus a possible probe PING.
        if self.initial_frame_limit(token.len()) < 20
            || !blaze_tls::verify_quic_retry_integrity_tag(self.orig_dcid.as_bytes(), body, tag)
        {
            return;
        }

        let mut saved_token = Buffer::new(self.alloc);
        if saved_token.try_extend_from_slice(token).is_err() {
            self.close_transport(now, TransportErrorCode::INTERNAL_ERROR, b"Retry token allocation failed");
            return;
        }
        self.retry = Some(AcceptedRetry { source_connection_id: scid, token: saved_token });
        // Only the server's first Initial locks its SCID, which can differ from Retry.
        self.remote_cid = scid;
        self.discard_space(PnSpaceId::Initial.index());
        self.initial_keys = Some(derive_initial_keys(scid.as_bytes(), true));
        let Some(initial) = self.crypto_send.first_mut() else { return };
        initial.next_send = 0;

        // RFC 9002 §6.3. Forget outstanding sends without congestion loss.
        // Reuse the exact ClientHello and 0-RTT keys, never packet numbers.
        let Some(app) = self.spaces.get_mut(PnSpaceId::AppData.index()) else { return };
        app.ping_needed = false;
        app.loss_time = None;
        let sent = core::mem::replace(&mut app.sent, BTreeMap::new_in(self.alloc));
        for (_, packet) in sent {
            self.requeue_packet_contents(packet);
        }
        self.bytes_in_flight = 0;
        self.last_activity = now;
        self.sent_since_last_recv = false;
    }

    fn handle_datagram_inner(
        &mut self,
        now: Duration,
        remote: SocketAddr,
        datagram: &[u8],
        is_ticket_replayed: Option<&dyn Fn(&[u8; 8]) -> bool>,
    ) -> Option<[u8; 8]> {
        if matches!(self.close_state, CloseState::Drained | CloseState::Draining { .. }) {
            return None;
        }
        if remote != self.remote || datagram.len() > crate::wire::MAX_UDP_PAYLOAD {
            // Ignore packets from unexpected peer addresses (migration not active).
            return None;
        }
        if let CloseState::Closing { ref mut next, ref mut rx_count, .. } = self.close_state {
            if matches!(inspect_packet(datagram, self.local_cid.len()),
                Ok(PacketHeader::Long { version: 0, .. }
                    | PacketHeader::Long { version: QUIC_VERSION_1, ty: LongPacketType::Retry, .. }))
            {
                return None;
            }
            // Rate-limit CONNECTION_CLOSE replies exponentially (RFC 9000 §10.2.1).
            *rx_count = rx_count.saturating_add(1);
            if rx_count.is_power_of_two() && next.is_none() {
                *next = Some(PnSpaceId::Initial);
            }
            return None;
        }

        let mut datagram_cid = None;
        let mut authenticated_short = false;
        let mut consumed_nonce: Option<[u8; 8]> = None;
        let mut slice = datagram;
        while !slice.is_empty() {
            let Ok(hdr) = inspect_packet(slice, self.local_cid.len()) else {
                break;
            };
            let (dcid, pkt_end) = match hdr {
                PacketHeader::Long { dcid, packet_end, .. }
                | PacketHeader::Short { dcid, packet_end, .. } => (dcid, packet_end),
            };
            // Every coalesced packet in the datagram MUST address this connection's CID.
            if !self.cid_matches_local(&dcid, &hdr) {
                break;
            }
            if let PacketHeader::Long { version: 0, scid, pn_offset, .. } = hdr {
                // RFC 9000 §§6.2, 12.2. Only a standalone response to our
                // first flight can negotiate a version. inspect_packet has
                // already checked the list is nonempty and a multiple of four.
                if self.side == Side::Client
                    && slice.len() == datagram.len()
                    && self.spaces.first().is_some_and(|space| space.next_pn != 0)
                    && !self.has_authenticated_pkt
                    && self.retry.is_none()
                    && scid == self.orig_dcid
                    && slice.get(pn_offset..).is_some_and(|versions| {
                        !versions.chunks_exact(4).any(|v| v == QUIC_VERSION_1.to_be_bytes())
                    })
                {
                    self.close_state = CloseState::Drained;
                    self.emit_lost(ConnectionError::VersionMismatch);
                    self.queue_endpoint_event(EndpointEvent::Drained);
                }
                break;
            }
            if let PacketHeader::Long {
                version: QUIC_VERSION_1, ty: LongPacketType::Retry, scid, pn_offset, ..
            } = hdr {
                // Retry has no length field and occupies a datagram by itself.
                if slice.len() == datagram.len() {
                    self.handle_retry(now, scid, slice, pn_offset);
                }
                break;
            }
            if let Some(first) = datagram_cid {
                if dcid != first {
                    break;
                }
            } else {
                datagram_cid = Some(dcid);
                // RFC 9000 §8.1 counts the entire routed datagram once, even
                // when a packet cannot be decrypted. This grants no validation.
                if self.side == Side::Server && !self.addr_validated {
                    self.bytes_received_before_validation =
                        self.bytes_received_before_validation.checked_add(datagram.len())?;
                }
            }
            let Some(packet) = slice.get(..pkt_end).filter(|p| !p.is_empty()) else { break };
            let Some(rest) = slice.get(pkt_end..) else { break };
            slice = rest;
            let mut pkt_buf = Buffer::new(self.alloc);
            if pkt_buf.try_extend_from_slice(packet).is_err() {
                self.close_transport(now, TransportErrorCode::INTERNAL_ERROR, b"packet allocation failed");
                break;
            }

            match hdr {
                PacketHeader::Long { ty, version, scid, pn_offset, .. } => {
                    if version != QUIC_VERSION_1 {
                        // Ignore unknown versions without terminating an established/unvalidated connection.
                        continue;
                    }
                    if self.peer_scid_locked && scid != self.remote_cid {
                        continue;
                    }
                    match ty {
                        LongPacketType::Initial => {
                            if self.side == Side::Server && datagram.len() < 1200 {
                                continue;
                            }
                            // We issue neither Retry nor NEW_TOKEN. An unrecognized
                            // client token never grants address validation.
                            if self.side == Side::Client
                                && !matches!(crate::wire::initial_token(pkt_buf.as_slice()), Ok([]))
                            {
                                continue;
                            }
                            let Some(keys) = self.initial_keys.as_ref() else { continue };
                            let Some(sp) = self.spaces.get(PnSpaceId::Initial.index()) else { break };
                            let largest = sp.largest_recv_pn();
                            let opened = match unprotect_and_open(
                                pkt_buf.as_mut_slice(),
                                pn_offset,
                                true,
                                largest,
                                &keys.remote,
                            ) {
                                Ok(o) => o,
                                Err(OpenPacketError::ProtocolViolation) => {
                                    self.close_transport(
                                        now,
                                        TransportErrorCode::PROTOCOL_VIOLATION,
                                        b"invalid Initial header",
                                    );
                                    break;
                                }
                                Err(OpenPacketError::DecryptFailed | OpenPacketError::Record(_)) => continue,
                            };
                            let Some(payload) = pkt_buf.as_slice().get(opened.payload_start..opened.payload_end) else {
                                self.close_transport(now, TransportErrorCode::INTERNAL_ERROR, b"invalid packet payload range");
                                break;
                            };
                            let Some(sp) = self.spaces.get_mut(PnSpaceId::Initial.index()) else { break };
                            if !sp.record_recv(opened.pn, now) {
                                continue;
                            }
                            self.has_authenticated_pkt = true;
                            // Client locks remote_cid to the first authenticated server Initial SCID (RFC 9000 §7.2).
                            if self.side == Side::Client && !self.peer_scid_locked {
                                self.remote_cid = scid;
                                self.peer_scid_locked = true;
                            }
                            self.last_activity = now;
                            self.sent_since_last_recv = false;
                            let n = self.process_frames(
                                PnSpaceId::Initial,
                                QuicEncryptionLevel::Initial,
                                now,
                                payload,
                                is_ticket_replayed,
                            );
                            if n.is_some() {
                                consumed_nonce = n;
                            }
                        }
                        LongPacketType::ZeroRtt => {
                            if self.side != Side::Server {
                                continue;
                            }
                            if self.zero_rtt_keys.is_none() || self.pending_replay_check {
                                // Buffer 0-RTT packets while ClientHello is incomplete or replay check is pending.
                                let ch_still_pending = match &self.tls {
                                    TlsRole::Server { tls } => !tls.get().is_client_hello_processed(),
                                    TlsRole::Client { .. } => false,
                                };
                                if (ch_still_pending || self.pending_replay_check)
                                    && self.buffered_0rtt.len() < MAX_BUFFERED_0RTT
                                    && self.buffered_0rtt.try_push(pkt_buf).is_err()
                                {
                                    self.close_transport(now, TransportErrorCode::INTERNAL_ERROR,
                                        b"0-RTT packet queue allocation failed");
                                    break;
                                }
                                continue;
                            }
                            self.process_one_0rtt_packet(now, pn_offset, pkt_buf.as_mut_slice());
                        }
                        LongPacketType::Handshake => {
                            let Some(keys) = self.handshake_keys.as_ref() else { continue };
                            let Some(sp) = self.spaces.get(PnSpaceId::Handshake.index()) else { break };
                            let largest = sp.largest_recv_pn();
                            let opened = match unprotect_and_open(
                                pkt_buf.as_mut_slice(),
                                pn_offset,
                                true,
                                largest,
                                &keys.remote,
                            ) {
                                Ok(o) => o,
                                Err(OpenPacketError::ProtocolViolation) => {
                                    self.close_transport(
                                        now,
                                        TransportErrorCode::PROTOCOL_VIOLATION,
                                        b"invalid Handshake header",
                                    );
                                    break;
                                }
                                Err(OpenPacketError::DecryptFailed | OpenPacketError::Record(_)) => continue,
                            };
                            let Some(payload) = pkt_buf.as_slice().get(opened.payload_start..opened.payload_end) else {
                                self.close_transport(now, TransportErrorCode::INTERNAL_ERROR, b"invalid packet payload range");
                                break;
                            };
                            let Some(sp) = self.spaces.get_mut(PnSpaceId::Handshake.index()) else { break };
                            if !sp.record_recv(opened.pn, now) {
                                continue;
                            }
                            self.has_authenticated_pkt = true;
                            // RFC 9001 §4.9.1 & RFC 9000 §8.1: processing a Handshake packet validates address & drops Initial keys.
                            if self.side == Side::Server {
                                self.addr_validated = true;
                                if self.initial_keys.is_some() {
                                    self.discard_space(PnSpaceId::Initial.index());
                                }
                            }
                            self.last_activity = now;
                            self.sent_since_last_recv = false;
                            self.process_frames(
                                PnSpaceId::Handshake,
                                QuicEncryptionLevel::Handshake,
                                now,
                                payload,
                                is_ticket_replayed,
                            );
                        }
                        LongPacketType::Retry => break, // Handled before packet allocation.
                    }
                }
                PacketHeader::Short { pn_offset, .. } => {
                    if !self.connected {
                        // RFC 9001 §4.1.3 forbids processing 1-RTT before TLS completion.
                        continue;
                    }
                    let Some(keys) = self.one_rtt_keys.as_ref() else { continue };
                    let Some(sp) = self.spaces.get(PnSpaceId::AppData.index()) else { break };
                    let largest = sp.largest_recv_pn();
                    let opened = match unprotect_and_open(
                        pkt_buf.as_mut_slice(),
                        pn_offset,
                        false,
                        largest,
                        &keys.remote,
                    ) {
                        Ok(o) => {
                            if o.key_phase != self.one_rtt_key_phase || !self.phase_bounds.record_current(o.pn) {
                                self.close_transport(now, TransportErrorCode(0x0e),
                                    b"invalid current key phase");
                                break;
                            }
                            o
                        }
                        Err(OpenPacketError::ProtocolViolation) => {
                            self.close_transport(now, TransportErrorCode::PROTOCOL_VIOLATION,
                                b"invalid Short header");
                            break;
                        }
                        Err(OpenPacketError::DecryptFailed | OpenPacketError::Record(_)) => {
                            // Reordering across a key update is legal for three PTOs.
                            let mut previous = None;
                            if let Some((old, expiry)) = self.previous_remote_keys.as_ref() {
                                if now < *expiry {
                                    if pkt_buf.len() != packet.len() { break }
                                    pkt_buf.as_mut_slice().copy_from_slice(packet);
                                    match unprotect_and_open(pkt_buf.as_mut_slice(), pn_offset, false, largest, old) {
                                        Ok(o) => {
                                            if o.key_phase == self.one_rtt_key_phase
                                                || !self.phase_bounds.record_previous(o.pn)
                                            {
                                                self.close_transport(now, TransportErrorCode(0x0e),
                                                    b"invalid previous key phase");
                                                break;
                                            }
                                            previous = Some(o);
                                        }
                                        Err(OpenPacketError::ProtocolViolation) => {
                                            self.close_transport(now, TransportErrorCode::PROTOCOL_VIOLATION,
                                                b"invalid previous-phase header");
                                            break;
                                        }
                                        Err(OpenPacketError::DecryptFailed | OpenPacketError::Record(_)) => {}
                                    }
                                }
                            }
                            if let Some(o) = previous {
                                o
                            } else {
                                let Some(next) = self.next_one_rtt_keys.as_ref() else { continue };
                                if pkt_buf.len() != packet.len() { break }
                                pkt_buf.as_mut_slice().copy_from_slice(packet);
                                let o = match unprotect_and_open(
                                    pkt_buf.as_mut_slice(), pn_offset, false, largest, &next.remote,
                                ) {
                                    Ok(o) => o,
                                    Err(OpenPacketError::DecryptFailed | OpenPacketError::Record(_)) => continue,
                                    Err(OpenPacketError::ProtocolViolation) => {
                                        self.close_transport(now, TransportErrorCode::PROTOCOL_VIOLATION,
                                            b"invalid next-phase header");
                                        break;
                                    }
                                };
                                if !self.handshake_confirmed || o.key_phase == self.one_rtt_key_phase
                                    || largest.is_some_and(|pn| o.pn <= pn)
                                {
                                    self.close_transport(now, TransportErrorCode(0x0e),
                                        b"invalid key update");
                                    break;
                                }
                                let expiry = now.saturating_add(self.pto_duration(true).saturating_mul(3));
                                match &mut self.tls {
                                    TlsRole::Client { tls, .. } => tls.get_mut().commit_one_rtt_key_update(),
                                    TlsRole::Server { tls } => tls.get_mut().commit_one_rtt_key_update(),
                                }
                                self.phase_bounds.advance(largest, o.pn);
                                self.previous_remote_keys = self.one_rtt_keys.take()
                                    .map(|old| (old.remote, expiry));
                                self.one_rtt_keys = self.next_one_rtt_keys.take();
                                self.one_rtt_key_phase = o.key_phase;
                                o
                            }
                        }
                    };
                    authenticated_short = true;
                    // RFC 9001 §4.9.3: client Finished can overtake early data.
                    // Retire the server's read keys only after authenticating 1-RTT.
                    if self.side == Side::Server {
                        self.zero_rtt_keys = None;
                    }
                    let Some(payload) = pkt_buf.as_slice().get(opened.payload_start..opened.payload_end) else {
                        self.close_transport(now, TransportErrorCode::INTERNAL_ERROR, b"invalid packet payload range");
                        break;
                    };
                    let Some(sp) = self.spaces.get_mut(PnSpaceId::AppData.index()) else { break };
                    if !sp.record_recv(opened.pn, now) {
                        continue;
                    }
                    self.has_authenticated_pkt = true;
                    self.last_activity = now;
                    self.sent_since_last_recv = false;
                    self.process_frames(
                        PnSpaceId::AppData,
                        QuicEncryptionLevel::OneRtt,
                        now,
                        payload,
                        is_ticket_replayed,
                    );
                }
            }
            if !matches!(self.close_state, CloseState::Open) {
                break;
            }
        }
        // RFC 9000 §10.3.1. A reset can carry a random destination CID.
        // Never interpret authenticated ciphertext or ticket parameters as a reset.
        if !authenticated_short && self.connected && matches!(self.close_state, CloseState::Open)
            && self.peer_params.stateless_reset_token.is_some_and(|token| token.matches(datagram))
        {
            let deadline = now.saturating_add(self.pto_duration(true).saturating_mul(3));
            self.close_state = CloseState::Draining { deadline };
            self.emit_lost(ConnectionError::Reset);
        }
        consumed_nonce
    }

    fn replay_buffered_0rtt(&mut self, now: Duration) {
        if self.side != Side::Server || self.buffered_0rtt.is_empty() {
            return;
        }
        let mut buffered = core::mem::replace(&mut self.buffered_0rtt, Buffer::new(self.alloc));
        if self.zero_rtt_keys.is_some() && !self.pending_replay_check {
            for slot in buffered.as_mut_slice() {
                if !matches!(self.close_state, CloseState::Open) {
                    break;
                }
                // Release each packet before replaying the next one.
                let mut pkt = core::mem::replace(slot, Buffer::new(self.alloc));
                if let Ok(PacketHeader::Long { pn_offset, .. }) =
                    inspect_packet(pkt.as_slice(), self.local_cid.len())
                {
                    self.process_one_0rtt_packet(now, pn_offset, pkt.as_mut_slice());
                }
            }
        }
    }

    fn process_one_0rtt_packet(&mut self, now: Duration, pn_offset: usize, pkt_buf: &mut [u8]) {
        let Some(keys) = self.zero_rtt_keys.as_ref() else { return };
        let Some(sp) = self.spaces.get(PnSpaceId::AppData.index()) else { return };
        let largest = sp.largest_recv_pn();
        let opened = match unprotect_and_open(pkt_buf, pn_offset, true, largest, keys) {
            Ok(o) => o,
            Err(OpenPacketError::ProtocolViolation) => {
                self.close_transport(
                    now,
                    TransportErrorCode::PROTOCOL_VIOLATION,
                    b"invalid 0-RTT header",
                );
                return;
            }
            Err(OpenPacketError::DecryptFailed | OpenPacketError::Record(_)) => return,
        };
        let Some(payload) = pkt_buf.get(opened.payload_start..opened.payload_end) else {
            self.close_transport(now, TransportErrorCode::INTERNAL_ERROR, b"invalid packet payload range");
            return;
        };
        let Some(sp) = self.spaces.get_mut(PnSpaceId::AppData.index()) else { return };
        if !sp.record_recv(opened.pn, now) {
            return;
        }
        // 0-RTT and 1-RTT share packet numbers, even across client Finished.
        self.phase_bounds.current_floor = self.phase_bounds.current_floor.max(opened.pn.saturating_add(1));
        self.has_authenticated_pkt = true;
        self.last_activity = now;
        self.sent_since_last_recv = false;
        self.process_frames(
            PnSpaceId::AppData,
            QuicEncryptionLevel::ZeroRtt,
            now,
            payload,
            None,
        );
    }

    fn is_frame_allowed(&self, level: QuicEncryptionLevel, frame: &Frame<'_, '_>) -> bool {
        match level {
            QuicEncryptionLevel::Initial | QuicEncryptionLevel::Handshake => matches!(
                frame,
                Frame::Padding
                    | Frame::Ping
                    | Frame::Ack(_)
                    | Frame::Crypto { .. }
                    | Frame::ConnectionCloseTransport { .. }
            ),
            QuicEncryptionLevel::ZeroRtt => !matches!(
                frame,
                Frame::Ack(_)
                    | Frame::Crypto { .. }
                    | Frame::NewToken(_)
                    | Frame::PathResponse(_)
                    | Frame::HandshakeDone
            ),
            QuicEncryptionLevel::OneRtt => self.side == Side::Client
                || !matches!(frame, Frame::HandshakeDone | Frame::NewToken(_)),
        }
    }

    fn process_frames(
        &mut self,
        space: PnSpaceId,
        level: QuicEncryptionLevel,
        now: Duration,
        payload: &[u8],
        is_ticket_replayed: Option<&dyn Fn(&[u8; 8]) -> bool>,
    ) -> Option<[u8; 8]> {
        if payload.is_empty() {
            // RFC 9000 §12.4: packets MUST contain at least one frame.
            self.close_transport(now, TransportErrorCode::PROTOCOL_VIOLATION, b"empty QUIC packet");
            return None;
        }
        let mut remaining = payload;
        let mut ack_eliciting = false;
        let mut crypto_touched = false;
        let mut consumed_nonce = None;

        while !remaining.is_empty() {
            let (frame, used) = match decode_frame_detailed(remaining, self.alloc) {
                Ok(v) => v,
                Err(code) => {
                    self.close_transport(now, code, b"malformed QUIC frame");
                    return consumed_nonce;
                }
            };
            let Some(rest) = remaining.get(used..).filter(|_| used != 0) else {
                self.close_transport(now, TransportErrorCode::FRAME_ENCODING_ERROR, b"invalid QUIC frame length");
                return consumed_nonce;
            };
            remaining = rest;
            if !self.is_frame_allowed(level, &frame) {
                self.close_transport(
                    now,
                    TransportErrorCode::PROTOCOL_VIOLATION,
                    b"frame disallowed at encryption level or role",
                );
                return consumed_nonce;
            }
            if frame.is_ack_eliciting() {
                ack_eliciting = true;
            }

            match frame {
                Frame::Padding
                | Frame::Ping
                | Frame::NewToken(_)
                | Frame::NewConnectionId { .. }
                | Frame::DataBlocked(_)
                | Frame::StreamsBlocked { .. }
                | Frame::PathResponse(_) => {}
                Frame::RetireConnectionId(_) => {
                    // We have issued only sequence zero, which is in use by
                    // the packet carrying this frame (RFC 9000 §19.16).
                    self.close_transport(now, TransportErrorCode::PROTOCOL_VIOLATION,
                        b"retiring current or unissued connection ID");
                    return consumed_nonce;
                }
                Frame::Ack(ack) => {
                    let result = with alloc = self.alloc.local() { self.on_ack(space.index(), now, &ack) };
                    if let Err(code) = result {
                        self.close_transport(now, code, b"invalid ACK frame");
                        return consumed_nonce;
                    }
                }
                Frame::Crypto { offset, data } => {
                    let (level_idx, past_level) = match level {
                        QuicEncryptionLevel::Initial => (0, self.handshake_keys.is_some() || self.connected),
                        QuicEncryptionLevel::Handshake => (1, self.connected),
                        QuicEncryptionLevel::OneRtt => (2, false),
                        QuicEncryptionLevel::ZeroRtt => {
                            self.close_transport(
                                now,
                                TransportErrorCode::PROTOCOL_VIOLATION,
                                b"CRYPTO frame in 0-RTT",
                            );
                            return consumed_nonce;
                        }
                    };
                    let Some(recv) = self.crypto_recv.get_mut(level_idx) else {
                        self.close_transport(now, TransportErrorCode::INTERNAL_ERROR, b"missing CRYPTO level");
                        return consumed_nonce;
                    };
                    if let Err(code) = recv.insert(offset, data, past_level) {
                        self.close_transport(now, code, b"invalid CRYPTO range or encryption level");
                        return consumed_nonce;
                    }
                    crypto_touched = true;
                }
                Frame::Stream { id, offset, fin, data } => {
                    if let Err(code) = self.on_stream_frame(id, offset, fin, data) {
                        self.close_transport(now, code, b"stream frame error");
                        return consumed_nonce;
                    }
                }
                Frame::ResetStream { id, error_code, final_size } => {
                    if let Err(code) = self.on_reset_stream(id, error_code, final_size) {
                        self.close_transport(now, code, b"RESET_STREAM error");
                        return consumed_nonce;
                    }
                }
                Frame::StopSending { id, error_code } => {
                    if let Err(code) = self.on_stop_sending(id, error_code) {
                        self.close_transport(now, code, b"STOP_SENDING error");
                        return consumed_nonce;
                    }
                }
                Frame::StreamDataBlocked { id, .. } => {
                    if let Err(code) = self.ensure_peer_stream(id) {
                        self.close_transport(now, code, b"invalid STREAM_DATA_BLOCKED stream");
                        return consumed_nonce;
                    }
                }
                Frame::MaxData(limit) => {
                    if limit > self.peer_max_data {
                        self.peer_max_data = limit;
                    }
                }
                Frame::MaxStreamData { id, limit } => {
                    if id.initiator() != self.side && id.dir() == Dir::Bi {
                        if let Err(code) = self.ensure_peer_stream(id) {
                            self.close_transport(now, code, b"MAX_STREAM_DATA stream limit");
                            return consumed_nonce;
                        }
                    }
                    let Some(st) = self.send_streams.get_mut(&id) else {
                        self.close_transport(now, TransportErrorCode::STREAM_STATE_ERROR,
                            b"MAX_STREAM_DATA on receive-only or unopened stream");
                        return consumed_nonce;
                    };
                    if limit > st.max_stream_data {
                        st.max_stream_data = limit;
                        if st.has_sendable(u64::MAX) && self.pending_streams.try_insert(id).is_err() {
                            self.close_transport(now, TransportErrorCode::INTERNAL_ERROR, b"stream queue allocation failed");
                            return consumed_nonce;
                        }
                    }
                }
                Frame::MaxStreams { dir, limit } => {
                    let slot = match dir {
                        Dir::Bi => &mut self.max_local_bidi,
                        Dir::Uni => &mut self.max_local_uni,
                    };
                    if limit > *slot {
                        *slot = limit;
                        self.queue_event(Event::Stream(StreamEvent::Available { dir }));
                    }
                }
                Frame::PathChallenge(token) => {
                    if self.pending_path_responses.len() < 16 {
                        let queued = with alloc = self.alloc.local() { self.pending_path_responses.try_push_back(token) };
                        if let Err(error) = queued {
                            self.close_transport(now, error, b"path response allocation failed");
                            return consumed_nonce;
                        }
                    }
                }
                Frame::HandshakeDone => {
                    if !self.handshake_confirmed {
                        self.handshake_confirmed = true;
                        self.prepare_next_phase();
                        self.discard_space(PnSpaceId::Handshake.index());
                    }
                }
                Frame::Datagram { data, encoded_len } => {
                    let Some(local_max) = self.local_transport.max_datagram_frame_size else {
                        self.close_transport(
                            now,
                            TransportErrorCode::PROTOCOL_VIOLATION,
                            b"DATAGRAM frame received when disabled",
                        );
                        return consumed_nonce;
                    };
                    if !u64::try_from(encoded_len).is_ok_and(|len| len <= local_max) {
                        self.close_transport(
                            now,
                            TransportErrorCode::PROTOCOL_VIOLATION,
                            b"DATAGRAM frame exceeds max_datagram_frame_size",
                        );
                        return consumed_nonce;
                    }
                    let total = self.recv_datagram_bytes.checked_add(DATAGRAM_ENTRY_OVERHEAD)
                        .and_then(|n| n.checked_add(data.len()));
                    const MAX_RECV_DATAGRAM_BYTES: usize = 16 << 20;
                    let limit = self.local_transport.datagram_receive_buffer_size.min(MAX_RECV_DATAGRAM_BYTES);
                    if let Some(total) = total.filter(|&n| n <= limit) {
                        let mut bytes = Buffer::new(self.alloc);
                        let queued = bytes.try_extend_from_slice(data).and_then(|()| {
                            with alloc = self.alloc.local() {
                                self.recv_datagrams.try_push_back(bytes).map_err(|e| e.why)
                            }
                        });
                        if let Err(error) = queued {
                            self.close_transport(now, error, b"datagram allocation failed");
                            return consumed_nonce;
                        }
                        self.recv_datagram_bytes = total;
                        self.queue_event(Event::DatagramReceived);
                    }
                }
                Frame::ConnectionCloseTransport { error_code, reason, .. } => {
                    let drain_dur = self.pto_duration(true).saturating_mul(3);
                    self.close_state = CloseState::Draining { deadline: now.saturating_add(drain_dur) };
                    self.emit_lost(ConnectionError::ConnectionClosed(ConnectionClose {
                        error_code,
                        reason: CloseReason::from_bytes(reason),
                    }));
                    return consumed_nonce;
                }
                Frame::ConnectionCloseApp { error_code, reason } => {
                    let drain_dur = self.pto_duration(true).saturating_mul(3);
                    self.close_state = CloseState::Draining { deadline: now.saturating_add(drain_dur) };
                    self.emit_lost(ConnectionError::ApplicationClosed(ApplicationClose {
                        error_code,
                        reason: CloseReason::from_bytes(reason),
                    }));
                    return consumed_nonce;
                }
            }
            if self.is_closed() {
                return consumed_nonce;
            }
        }

        if ack_eliciting {
            let Some(sp) = self.spaces.get_mut(space.index()) else {
                self.close_transport(now, TransportErrorCode::INTERNAL_ERROR, b"missing ACK space");
                return consumed_nonce;
            };
            sp.ack_eliciting_since_ack = sp.ack_eliciting_since_ack.saturating_add(1);
            // Report a newly observed gap or a gap fill immediately (§13.2.1).
            if space != PnSpaceId::AppData || sp.last_recv_reordered
                || sp.ack_eliciting_since_ack >= 2
            {
                sp.ack_needed = true;
                sp.ack_due = None;
            } else if !sp.ack_needed && sp.ack_due.is_none() {
                sp.ack_due = Some(now.saturating_add(MAX_ACK_DELAY));
            }
        }

        if crypto_touched {
            consumed_nonce = self.drive_tls(level, now, is_ticket_replayed);
        }
        consumed_nonce
    }

    fn drive_tls(
        &mut self,
        level: QuicEncryptionLevel,
        now: Duration,
        is_ticket_replayed: Option<&dyn Fn(&[u8; 8]) -> bool>,
    ) -> Option<[u8; 8]> {
        let level_idx = match level {
            QuicEncryptionLevel::Initial => 0,
            QuicEncryptionLevel::Handshake => 1,
            QuicEncryptionLevel::OneRtt => 2,
            QuicEncryptionLevel::ZeroRtt => return None,
        };
        let mut bytes = Buffer::new(self.alloc);
        let Some(recv) = self.crypto_recv.get_mut(level_idx) else {
            self.close_transport(now, TransportErrorCode::INTERNAL_ERROR, b"missing CRYPTO level");
            return None;
        };
        if let Err(code) = recv.drain_contiguous(&mut bytes) {
            self.close_transport(now, code, b"invalid contiguous CRYPTO range");
            return None;
        }
        if bytes.is_empty() {
            return None;
        }

        let mut output = match TlsBox::try_new(QuicTlsOutput::empty(), self.alloc) {
            Ok(out) => out,
            Err(why) => {
                self.close_transport(now, why, b"TLS output allocation failed");
                return None;
            }
        };
        let out = output.get_mut();
        let res = match &mut self.tls {
            TlsRole::Client { tls, verifier } => {
                tls.get_mut().handle_crypto_into(level, bytes.as_slice(), verifier.as_ref(), out)
            }
            TlsRole::Server { tls } => {
                let check = |nonce: &[u8; 8]| is_ticket_replayed.is_some_and(|f| f(nonce));
                tls.get_mut().handle_crypto_into(level, bytes.as_slice(), check, out)
            }
        };

        match res {
            Ok(()) => {
                let consumed = out.consumed_ticket_nonce;
                // TLS sees only contiguous bytes. Reject any undelivered tail
                // before publishing keys, tickets, early data or Connected.
                if (out.handshake_keys.is_some() || out.handshake_complete)
                    && recv.buffered_bytes != 0
                {
                    self.close_transport(now, TransportErrorCode::PROTOCOL_VIOLATION,
                        b"unconsumed CRYPTO at encryption level change");
                    return None;
                }
                // If ClientHello completed outside `accept()` (multi-packet PQ ClientHello),
                // defer exposing early data until Endpoint confirms the ticket nonce!
                if consumed.is_some() && is_ticket_replayed.is_none() {
                    self.pending_replay_check = true;
                }
                self.apply_tls_output(out, now);
                if self.is_closed() {
                    return None;
                }
                // Only replay or discard buffered 0-RTT packets AFTER ClientHello has been processed
                // and any async replay check has finished!
                let ch_done = match &self.tls {
                    TlsRole::Server { tls } => tls.get().is_client_hello_processed(),
                    TlsRole::Client { .. } => false,
                };
                if self.side == Side::Server && ch_done && !self.pending_replay_check {
                    self.replay_buffered_0rtt(now);
                }
                consumed
            }
            Err(err) => {
                let code = tls_error_code(err, self.side, level);
                self.close_transport(now, code, CloseReason::from_display(&err).as_bytes());
                None
            }
        }
    }

    // Derive once per generation, never on a failed decryption. After a
    // rotation, defer the next generation until we ACK this one (§6.2).
    fn prepare_next_phase(&mut self) {
        let Some(keys) = self.one_rtt_keys.as_ref() else { return };
        self.next_one_rtt_keys = match &self.tls {
            TlsRole::Client { tls, .. } => tls.get().peek_next_one_rtt_keys(keys),
            TlsRole::Server { tls } => tls.get().peek_next_one_rtt_keys(keys),
        };
    }

    fn apply_tls_output(&mut self, out: &mut QuicTlsOutput, now: Duration) {
        // Validate before publishing a flight or installing its keys. A peer
        // that has not received ServerHello can only read an Initial close.
        let peer_tp_raw = match &self.tls {
            TlsRole::Client { tls, .. } => {
                // Until EncryptedExtensions arrives this accessor still exposes
                // the ticket's parameters, including the previous connection IDs.
                if out.handshake_complete {
                    tls.get().peer_transport_params()
                } else {
                    None
                }
            }
            TlsRole::Server { tls } => tls.get().peer_transport_params(),
        };
        if peer_tp_raw.is_none() && (out.handshake_complete
            || matches!(&self.tls, TlsRole::Server { tls } if tls.get().is_client_hello_processed()))
        {
            self.close_transport(now, TransportErrorCode::TRANSPORT_PARAMETER_ERROR,
                b"missing connection ID parameters");
            return;
        }
        if let Some(raw) = peer_tp_raw {
            let retry_scid = self.retry.as_ref().map(|retry| retry.source_connection_id);
            match TransportParams::decode_for_peer(raw, self.side, retry_scid).and_then(|tp| {
                tp.validate_for_peer(self.side, self.remote_cid, self.orig_dcid)?;
                Ok(tp)
            }) {
                Ok(tp) => {
                    // RFC 9000 §7.4.1: if client 0-RTT was accepted, peer limits MUST NOT shrink below remembered values.
                    if self.side == Side::Client
                        && out.handshake_complete
                        && self.has_0rtt
                        && out.early_data_accepted
                        && self.remembered_0rtt_params.is_some_and(|rem| {
                            tp.initial_max_data < rem.initial_max_data
                            || tp.active_connection_id_limit < rem.active_connection_id_limit
                            || tp.initial_max_streams_bidi < rem.initial_max_streams_bidi
                            || tp.initial_max_streams_uni < rem.initial_max_streams_uni
                            || tp.initial_max_stream_data_bidi_remote
                                < rem.initial_max_stream_data_bidi_remote
                            || tp.initial_max_stream_data_bidi_local
                                < rem.initial_max_stream_data_bidi_local
                            || tp.initial_max_stream_data_uni < rem.initial_max_stream_data_uni
                            || tp.max_datagram_frame_size.unwrap_or(0)
                                < rem.max_datagram_frame_size.unwrap_or(0)
                        })
                    {
                        self.close_transport(
                            now,
                            TransportErrorCode::PROTOCOL_VIOLATION,
                            b"server reduced 0-RTT transport limits",
                        );
                        return;
                    }
                    if self.side == Side::Client && out.early_data_accepted {
                        for (&id, stream) in &mut self.send_streams {
                            let limit = match id.dir() {
                                Dir::Bi => tp.initial_max_stream_data_bidi_remote,
                                Dir::Uni => tp.initial_max_stream_data_uni,
                            };
                            stream.max_stream_data = stream.max_stream_data.max(limit);
                            if stream.has_sendable(u64::MAX) && self.pending_streams.try_insert(id).is_err() {
                                self.close_transport(now, TransportErrorCode::INTERNAL_ERROR,
                                    b"early stream queue allocation failed");
                                return;
                            }
                        }
                    }
                    self.peer_params = tp;
                    self.max_local_bidi = self.max_local_bidi.max(tp.initial_max_streams_bidi);
                    self.max_local_uni = self.max_local_uni.max(tp.initial_max_streams_uni);
                    self.peer_max_data = self.peer_max_data.max(tp.initial_max_data);
                }
                Err(code) => {
                    self.close_transport(now, code, b"invalid peer transport parameters");
                    return;
                }
            }
        }

        let [initial, handshake, app] = &mut self.crypto_send;
        let queued = initial.push(out.crypto_initial())
            .and_then(|()| handshake.push(out.crypto_handshake()))
            .and_then(|()| app.push(out.crypto_one_rtt()));
        if let Err(code) = queued {
            self.close_transport(now, code, b"could not buffer TLS flight");
            return;
        }
        if let Some(zrtt) = out.zero_rtt_keys.take() {
            self.zero_rtt_keys = Some(zrtt);
        }
        if let Some(hs) = out.handshake_keys.take() {
            self.handshake_keys = Some(hs);
        }
        if let Some(app) = out.one_rtt_keys.take() {
            self.one_rtt_keys = Some(app);
        }
        if let Some(ticket) = out.new_ticket.take() {
            let ticket = match SessionTicket::try_new(ticket, self.alloc) {
                Ok(ticket) => ticket,
                Err(why) => {
                    self.close_transport(now, why, b"ticket allocation failed");
                    return;
                }
            };
            self.queue_event(Event::Ticket(ticket));
            if self.is_closed() {
                return;
            }
        }

        if out.handshake_complete && !self.connected {
            self.connected = true;
            if let Some(token) = self.peer_params.stateless_reset_token {
                self.queue_endpoint_event(EndpointEvent::StatelessResetToken(token));
            }
            self.accepted_0rtt = out.early_data_accepted;

            // RFC 9001 §4.6.2: if client offered 0-RTT and server refused it, roll back ALL 0-RTT state as a unit!
            if self.side == Side::Client && self.has_0rtt && !self.accepted_0rtt {
                let side = self.side;
                self.pending_streams.retain(|id| id.initiator() != side);
                self.send_streams.retain(|id, _| id.initiator() != side);
                self.recv_streams.retain(|id, _| id.initiator() != side);
                let Some(available) = self.recv_streams.iter().try_fold(
                    MAX_REASSEMBLY_CHUNKS,
                    |slots, (_, stream)| slots.checked_sub(stream.chunks.len()),
                ) else {
                    self.close_transport(now, TransportErrorCode::INTERNAL_ERROR, b"stream chunk accounting");
                    return;
                };
                self.available_stream_chunks = available;
                // Rotate the original queue once. Each kept control reuses its vacated slot.
                for _ in 0..self.pending_controls.len() {
                    let Some(control) = self.pending_controls.pop_front() else { break };
                    let keep = match control {
                        RetransmitControl::ResetStream { id, .. }
                        | RetransmitControl::StopSending { id, .. }
                        | RetransmitControl::MaxStreamData { id, .. } => id.initiator() != side,
                        RetransmitControl::HandshakeDone
                        | RetransmitControl::MaxData(_)
                        | RetransmitControl::MaxStreams { .. } => true,
                    };
                    if keep {
                        self.queue_control(control);
                    }
                }
                self.send_datagrams.clear();
                self.next_local_bidi = 0;
                self.next_local_uni = 0;
                self.total_sent_data = 0;
                // Replace cached 0-RTT transport limits with server's actual limits.
                self.max_local_bidi = self.peer_params.initial_max_streams_bidi;
                self.max_local_uni = self.peer_params.initial_max_streams_uni;
                self.peer_max_data = self.peer_params.initial_max_data;
                // Release bytes_in_flight for discarded 0-RTT packets before removing them.
                let mut discarded_bytes = 0usize;
                let Some(app) = self.spaces.get_mut(PnSpaceId::AppData.index()) else {
                    self.close_transport(now, TransportErrorCode::INTERNAL_ERROR, b"missing application space");
                    return;
                };
                app.sent.retain(|_, p| {
                    if p.is_zero_rtt {
                        discarded_bytes = discarded_bytes.saturating_add(p.size);
                        false
                    } else {
                        true
                    }
                });
                self.bytes_in_flight = self.bytes_in_flight.saturating_sub(discarded_bytes);
            }
            if self.side == Side::Client {
                self.zero_rtt_keys = None;
            }

            if self.side == Side::Server {
                self.handshake_confirmed = true;
                self.prepare_next_phase();
                self.queue_control(RetransmitControl::HandshakeDone);
                if self.is_closed() {
                    return;
                }
                self.discard_space(PnSpaceId::Handshake.index());
            }
            // Reset idle clock on handshake completion and emit Connected!
            self.last_activity = now;
            self.sent_since_last_recv = false;
            self.queue_event(Event::Connected);
        }
    }

    // -----------------------------------------------------------------------
    // RFC 9002 ACK & Loss Detection
    // -----------------------------------------------------------------------

    fn on_ack(
        &mut self,
        space_idx: usize,
        now: Duration,
        ack: &AckFrame<'_>,
    ) -> Result<(), TransportFailure> using alloc: blaze_own::Alloc<'_> {
        // RFC 9000 §13.1: ACK for a packet number never sent is a PROTOCOL_VIOLATION.
        let space = self.spaces.get_mut(space_idx).ok_or(TransportErrorCode::INTERNAL_ERROR)?;
        if ack.largest >= space.next_pn {
            return Err(TransportErrorCode::PROTOCOL_VIOLATION.into());
        }
        let mut newly_acked_largest: Option<Duration> = None;
        let mut newly_acked_pns = cap::Vec::<u64>::new();

        // The decoder guarantees disjoint ranges. Seek each range once,
        // visiting only tracked packets, even across huge numeric gaps.
        let mut upper_bound = space.next_pn;
        for &(start, end) in ack.ranges.as_slice() {
            if start > end || end >= upper_bound || end > ack.largest {
                return Err(TransportErrorCode::PROTOCOL_VIOLATION.into());
            }
            upper_bound = start;
            for (&pn, _) in space.sent.range(start..=end) {
                newly_acked_pns.try_push(pn)?;
            }
        }
        let prev_largest = space.largest_acked;
        let new_largest = prev_largest.map_or(ack.largest, |prev| prev.max(ack.largest));
        space.largest_acked = Some(new_largest);
        if newly_acked_pns.is_empty() {
            // An untracked ACK-only packet can still advance the loss threshold.
            if prev_largest != Some(new_largest) {
                self.detect_losses(space_idx, now);
            }
            return Ok(());
        }
        let [_, handshake, _] = &self.spaces;
        if self.side == Side::Server || self.handshake_confirmed || handshake.largest_acked.is_some() {
            self.pto_count = 0;
        }

        let mut acked_eliciting = false;
        let mut acked_for_cc = 0usize;
        let mut fin_acked_streams = cap::Vec::<StreamId>::new();
        for &pn in newly_acked_pns.iter() {
            let pkt = self.spaces.get_mut(space_idx)
                .and_then(|space| space.sent.remove(&pn))
                .ok_or(TransportErrorCode::INTERNAL_ERROR)?;
            acked_eliciting |= pkt.ack_eliciting;
            self.bytes_in_flight = self.bytes_in_flight.checked_sub(pkt.size)
                .ok_or(TransportErrorCode::INTERNAL_ERROR)?;
            let in_recovery = self
                .congestion_recovery_start
                .is_some_and(|start| pkt.time_sent <= start);
            if !in_recovery {
                acked_for_cc = acked_for_cc.checked_add(pkt.size)
                    .ok_or(TransportErrorCode::INTERNAL_ERROR)?;
            }
            if pn == ack.largest {
                newly_acked_largest = Some(pkt.time_sent);
            }
            for &(sid, off, len, fin) in pkt.stream_chunks.as_slice() {
                if let Some(st) = self.send_streams.get_mut(&sid) {
                    let (emit_fin, became_writable) = st.on_acked(off, len, fin)?;
                    if emit_fin {
                        self.queue_event(Event::Stream(StreamEvent::Finished { id: sid }));
                        fin_acked_streams.try_push(sid)?;
                    }
                    if became_writable {
                        self.queue_event(Event::Stream(StreamEvent::Writable { id: sid }));
                    }
                }
            }
        }
        for &sid in fin_acked_streams.iter() {
            self.maybe_replenish_peer_streams(sid);
        }

        // Update RTT sample (RFC 9002 §5.3).
        if let Some(sent_at) = newly_acked_largest.filter(|_| acked_eliciting) {
            let latest = now.saturating_sub(sent_at);
            self.latest_rtt = latest;
            if !self.has_rtt_sample {
                self.min_rtt = latest;
                self.smoothed_rtt = latest;
                self.rttvar = latest.checked_div(2).ok_or(TransportErrorCode::INTERNAL_ERROR)?;
                self.has_rtt_sample = true;
            } else {
                self.min_rtt = self.min_rtt.min(latest);
                let ack_delay = if space_idx == PnSpaceId::AppData.index() && self.handshake_confirmed {
                    let exponent = u32::try_from(self.peer_params.ack_delay_exponent.min(20))?;
                    let ack_delay_us = ack.delay.saturating_mul(2u64.saturating_pow(exponent));
                    Duration::from_micros(ack_delay_us).min(self.peer_max_ack_delay())
                } else {
                    Duration::ZERO
                };
                let adjusted = if latest.saturating_sub(self.min_rtt) >= ack_delay {
                    latest.saturating_sub(ack_delay)
                } else {
                    latest
                };
                // Move toward the sample by a fraction of the difference.
                // Both estimates remain between the inputs even near Duration::MAX.
                let smooth = |old: Duration, sample: Duration, divisor: u32| {
                    let step = sample.abs_diff(old).checked_div(divisor)
                        .ok_or(TransportErrorCode::INTERNAL_ERROR)?;
                    if sample >= old {
                        old.checked_add(step)
                    } else {
                        old.checked_sub(step)
                    }.ok_or(TransportErrorCode::INTERNAL_ERROR)
                };
                self.smoothed_rtt = smooth(self.smoothed_rtt, adjusted, 8)?;
                self.rttvar = smooth(self.rttvar, self.smoothed_rtt.abs_diff(adjusted), 4)?;
            }
        }

        // Losses in this ACK enter recovery before any congestion window growth.
        let recovery_start = self.congestion_recovery_start;
        self.detect_losses(space_idx, now);
        if acked_for_cc > 0 && self.congestion_recovery_start == recovery_start {
            let increment = if self.cwnd < self.ssthresh {
                acked_for_cc
            } else {
                self.max_udp_payload.saturating_mul(acked_for_cc)
                    .checked_div(self.cwnd).ok_or(TransportErrorCode::INTERNAL_ERROR)?.max(1)
            };
            self.cwnd = self.cwnd.saturating_add(increment).min(4_194_304);
        }
        Ok(())
    }

    fn detect_losses(&mut self, space_idx: usize, now: Duration) using alloc: blaze_own::Alloc<'_> {
        let Some(space) = self.spaces.get_mut(space_idx) else {
            self.close_transport(now, TransportErrorCode::INTERNAL_ERROR, b"invalid loss space");
            return;
        };
        let Some(largest_acked) = space.largest_acked else { return };
        let max_rtt = self.latest_rtt.max(self.smoothed_rtt);
        let Some(margin) = max_rtt.checked_div(8) else {
            self.close_transport(now, TransportErrorCode::INTERNAL_ERROR, b"invalid loss delay");
            return;
        };
        let loss_delay = max_rtt.saturating_add(margin).max(GRANULARITY);

        let grant = alloc;
        let mut lost_pns = LinearGuard::new(cap::Vec::<u64>::new(), |v| v.drop_with(grant));
        let mut next_loss_time: Option<Duration> = None;

        let collected = space.sent.range(..largest_acked).try_for_each(|(&pn, pkt)| {
            // Subtract the send timestamp, not the threshold: a packet sent at
            // time zero must not be lost before a full loss delay has passed.
            if now.saturating_sub(pkt.time_sent) >= loss_delay
                || largest_acked.saturating_sub(pn) >= PACKET_THRESHOLD
            {
                return with alloc = grant { lost_pns.try_push(pn) };
            }
            if let Some(due) = pkt.time_sent.checked_add(loss_delay) {
                next_loss_time = Some(next_loss_time.map_or(due, |prev| prev.min(due)));
            }
            Ok(())
        });
        if collected.is_err() {
            self.close_transport(now, TransportErrorCode::INTERNAL_ERROR, b"loss queue allocation failed");
            return;
        }
        space.loss_time = next_loss_time;

        if lost_pns.is_empty() {
            return;
        }
        let mut largest_lost_sent_time: Option<Duration> = None;
        for &pn in lost_pns.iter() {
            let Some(pkt) = self.spaces.get_mut(space_idx).and_then(|sp| sp.sent.remove(&pn)) else {
                self.close_transport(now, TransportErrorCode::INTERNAL_ERROR, b"lost packet missing");
                return;
            };
            self.bytes_in_flight = self.bytes_in_flight.saturating_sub(pkt.size);
            largest_lost_sent_time =
                Some(largest_lost_sent_time.map_or(pkt.time_sent, |prev| prev.max(pkt.time_sent)));
            self.requeue_packet_contents(pkt);
        }
        // RFC 9002 §7.3.2: enter NewReno congestion recovery at most once per RTT, only for in-flight loss.
        if largest_lost_sent_time.is_some_and(|lost_at| {
            self.congestion_recovery_start.map_or(true, |start| lost_at > start)
        }) {
            self.congestion_recovery_start = Some(now);
            self.ssthresh = self.cwnd.saturating_div(2).max(MIN_CWND).max(self.max_udp_payload.saturating_mul(2));
            self.cwnd = self.ssthresh;
        }
    }

    /// Re-queue frames from the oldest ack-eliciting packet for PTO probing WITHOUT removing it
    /// from `sent` (RFC 9002 §6.2.4: PTO does not declare packets lost!).
    fn queue_pto_probe_data(&mut self, space_idx: usize) {
        let Some(pkt) = self.spaces.get(space_idx)
            .and_then(|space| space.sent.values().find(|p| p.ack_eliciting)) else { return };
        let crypto_range = pkt.crypto_range;
        let mut stream_chunks = Buffer::new(self.alloc);
        let mut controls = Buffer::new(self.alloc);
        if stream_chunks.try_extend_from_slice(pkt.stream_chunks.as_slice()).is_err()
            || controls.try_extend_from_slice(pkt.controls.as_slice()).is_err()
        {
            self.close_transport(self.last_activity, TransportErrorCode::INTERNAL_ERROR, b"probe allocation failed");
            return;
        }
        self.requeue_frames(crypto_range, stream_chunks, controls);
    }

    fn requeue_packet_contents(&mut self, pkt: SentPacket<'a>) {
        self.requeue_frames(pkt.crypto_range, pkt.stream_chunks, pkt.controls);
    }

    fn requeue_frames(
        &mut self,
        crypto_range: Option<(QuicEncryptionLevel, u16, u16)>,
        stream_chunks: Buffer<'a, (StreamId, u64, usize, bool)>,
        controls: Buffer<'a, RetransmitControl>,
    ) {
        if let Some((lvl, off, len)) = crypto_range {
            let [initial, handshake, app] = &mut self.crypto_send;
            let crypto = match lvl {
                QuicEncryptionLevel::Initial => initial,
                QuicEncryptionLevel::Handshake => handshake,
                QuicEncryptionLevel::OneRtt => app,
                QuicEncryptionLevel::ZeroRtt => {
                    self.close_transport(self.last_activity, TransportErrorCode::INTERNAL_ERROR, b"0-RTT CRYPTO");
                    return;
                }
            };
            if let Err(code) = crypto.queue_retransmit(usize::from(off), usize::from(len)) {
                self.close_transport(self.last_activity, code, b"CRYPTO retransmission failed");
                return;
            }
        }
        for &(sid, off, len, fin) in stream_chunks.as_slice() {
            if let Some(st) = self.send_streams.get_mut(&sid) {
                if let Err(code) = st.queue_lost(off, len, fin) {
                    self.close_transport(self.last_activity, code, b"STREAM retransmission failed");
                    return;
                }
                if st.has_sendable(u64::MAX) && self.pending_streams.try_insert(sid).is_err() {
                    self.close_transport(
                        self.last_activity,
                        TransportErrorCode::INTERNAL_ERROR,
                        b"pending stream allocation failed",
                    );
                    return;
                }
            }
        }
        for &ctrl in controls.as_slice() {
            self.queue_control(ctrl);
        }
    }

    // -----------------------------------------------------------------------
    // Stream Frame Handlers
    // -----------------------------------------------------------------------

    fn ensure_peer_stream(&mut self, id: StreamId) -> Result<(), TransportFailure> {
        let is_peer_initiated = id.initiator() != self.side;
        if !is_peer_initiated {
            if id.dir() == Dir::Uni {
                return Err(TransportErrorCode::STREAM_STATE_ERROR.into());
            }
            if id.index() >= self.next_local_bidi {
                return Err(TransportErrorCode::STREAM_STATE_ERROR.into());
            }
            return Ok(());
        }
        let dir = id.dir();
        let idx = id.index();
        let (next_slot, max_slot) = match dir {
            Dir::Bi => (&mut self.next_peer_bidi, self.max_peer_bidi),
            Dir::Uni => (&mut self.next_peer_uni, self.max_peer_uni),
        };
        if idx >= max_slot.min(crate::wire::MAX_STREAM_COUNT) {
            return Err(TransportErrorCode::STREAM_LIMIT_ERROR.into());
        }
        if idx >= *next_slot {
            // Lower IDs open implicitly. Keep the interval until a stream is used.
            *next_slot = idx.checked_add(1).ok_or(TransportErrorCode::STREAM_LIMIT_ERROR)?;
            self.queue_event(Event::Stream(StreamEvent::Opened { dir }));
        }
        self.materialize_peer_stream(id)
    }

    fn materialize_peer_stream(&mut self, id: StreamId) -> Result<(), TransportFailure> {
        let opened = match id.dir() {
            Dir::Bi => self.next_peer_bidi,
            Dir::Uni => self.next_peer_uni,
        };
        if id.initiator() == self.side || id.index() >= opened || self.recv_streams.contains_key(&id) {
            return Ok(());
        }
        if self.recv_streams.len() >= MAX_STREAM_STATES
            || (id.dir() == Dir::Bi && self.send_streams.len() >= MAX_STREAM_STATES)
        {
            return Err(TransportErrorCode::INTERNAL_ERROR.into());
        }
        let window = self.local_transport.initial_max_stream_data;
        self.recv_streams.try_insert(id, RecvStreamState::new(window, self.alloc))?;
        if id.dir() == Dir::Bi {
            let limit = self.peer_params.initial_max_stream_data_bidi_local;
            if let Err(error) = self.send_streams.try_insert(id, SendStreamState::new(limit, self.alloc)) {
                self.recv_streams.remove(&id);
                return Err(error.into());
            }
        }
        Ok(())
    }

    fn on_stream_frame(
        &mut self,
        id: StreamId,
        offset: u64,
        fin: bool,
        data: &[u8],
    ) -> Result<(), TransportFailure> {
        self.ensure_peer_stream(id)?;
        let st = self.recv_streams.get_mut(&id).ok_or(TransportErrorCode::STREAM_STATE_ERROR)?;
        let credit = self.local_max_data.saturating_sub(self.total_recv_data);
        let (delta, readable) = st.insert(offset, data, fin, credit, &mut self.available_stream_chunks)?;
        self.total_recv_data = self.total_recv_data.checked_add(delta)
            .ok_or(TransportErrorCode::FLOW_CONTROL_ERROR)?;
        if st.stopped_code.is_some() {
            st.read_offset = st.highest_recv;
            if delta > 0 {
                self.maybe_replenish_conn_window(delta);
            }
            if fin {
                self.maybe_replenish_peer_streams(id);
            }
        }
        if readable {
            self.queue_event(Event::Stream(StreamEvent::Readable { id }));
        }
        Ok(())
    }

    fn on_reset_stream(
        &mut self,
        id: StreamId,
        error_code: VarInt,
        final_size: u64,
    ) -> Result<(), TransportFailure> {
        self.ensure_peer_stream(id)?;
        let st = self.recv_streams.get_mut(&id).ok_or(TransportErrorCode::STREAM_STATE_ERROR)?;
        let delta = final_size.saturating_sub(st.highest_recv);
        if final_size > st.max_stream_data || delta > self.local_max_data.saturating_sub(self.total_recv_data) {
            return Err(TransportErrorCode::FLOW_CONTROL_ERROR.into());
        }
        if let Some(prev_fs) = st.final_size {
            if prev_fs != final_size {
                return Err(TransportErrorCode::FINAL_SIZE_ERROR.into());
            }
        } else if final_size < st.highest_recv {
            return Err(TransportErrorCode::FINAL_SIZE_ERROR.into());
        } else {
            st.final_size = Some(final_size);
        }
        st.highest_recv = final_size;
        self.total_recv_data = self.total_recv_data.checked_add(delta)
            .ok_or(TransportErrorCode::FLOW_CONTROL_ERROR)?;
        if st.reset_code.is_none() && !st.fin_delivered {
            let discarded_credit = final_size.saturating_sub(st.read_offset);
            st.read_offset = final_size;
            st.reset_code = Some(error_code);
            st.discard_chunks(&mut self.available_stream_chunks)?;
            if st.stopped_code.is_none() {
                self.queue_event(Event::Stream(StreamEvent::Readable { id }));
            }
            if discarded_credit > 0 {
                self.maybe_replenish_conn_window(discarded_credit);
            }
            self.maybe_replenish_peer_streams(id);
        }
        Ok(())
    }

    fn on_stop_sending(
        &mut self,
        id: StreamId,
        error_code: VarInt,
    ) -> Result<(), TransportFailure> {
        let is_peer_initiated = id.initiator() != self.side;
        if is_peer_initiated {
            if id.dir() == Dir::Uni {
                // Peer cannot send STOP_SENDING for its own unidirectional send stream.
                return Err(TransportErrorCode::STREAM_STATE_ERROR.into());
            }
            self.ensure_peer_stream(id)?;
        } else {
            let next_local = match id.dir() {
                Dir::Bi => self.next_local_bidi,
                Dir::Uni => self.next_local_uni,
            };
            if id.index() >= next_local {
                return Err(TransportErrorCode::STREAM_STATE_ERROR.into());
            }
        }
        let st = self.send_streams.get_mut(&id).ok_or(TransportErrorCode::STREAM_STATE_ERROR)?;
        if st.stopped_code.is_none() && st.reset_code.is_none() && !st.finished_emitted {
            st.stopped_code = Some(error_code);
            st.buf.clear();
            st.retransmit.clear();
            let final_size = st.next_send;
            self.queue_control(RetransmitControl::ResetStream {
                id,
                code: error_code,
                final_size,
            });
            self.queue_event(Event::Stream(StreamEvent::Stopped { id, error_code }));
            self.maybe_replenish_peer_streams(id);
        }
        Ok(())
    }

    fn is_peer_stream_terminal(&self, id: StreamId) -> bool {
        let recv_done = self
            .recv_streams
            .get(&id)
            .is_some_and(|r| r.fin_delivered || r.reset_code.is_some() || (r.stopped_code.is_some() && r.final_size.is_some()));
        if !recv_done {
            return false;
        }
        if id.dir() == Dir::Bi {
            self.send_streams.get(&id).is_some_and(|s| {
                s.finished_emitted || s.reset_code.is_some() || s.stopped_code.is_some()
            })
        } else {
            true
        }
    }

    fn maybe_replenish_peer_streams(&mut self, id: StreamId) {
        if id.initiator() == self.side {
            return;
        }
        if !self.is_peer_stream_terminal(id) {
            return;
        }
        let Some(recv) = self.recv_streams.get_mut(&id) else {
            return;
        };
        if recv.stream_credit_granted {
            return;
        }
        recv.stream_credit_granted = true;
        let dir = id.dir();
        let (closed, max_slot, init_limit) = match dir {
            Dir::Bi => (
                &mut self.closed_peer_bidi,
                &mut self.max_peer_bidi,
                self.local_transport.initial_max_streams_bidi,
            ),
            Dir::Uni => (
                &mut self.closed_peer_uni,
                &mut self.max_peer_uni,
                self.local_transport.initial_max_streams_uni,
            ),
        };
        let Some(count) = closed.checked_add(1).filter(|&n| n <= crate::wire::MAX_STREAM_COUNT) else {
            self.close_transport(self.last_activity, TransportErrorCode::INTERNAL_ERROR, b"closed stream count");
            return;
        };
        *closed = count;
        let Some(limit) = count.checked_add(init_limit) else {
            self.close_transport(self.last_activity, TransportErrorCode::INTERNAL_ERROR, b"stream count limit");
            return;
        };
        let target = limit.min(crate::wire::MAX_STREAM_COUNT);
        let increase = target.saturating_sub(*max_slot);
        if increase > 0 && (target == crate::wire::MAX_STREAM_COUNT || increase >= init_limit >> 1) {
            *max_slot = target;
            self.queue_control(RetransmitControl::MaxStreams { dir, limit: target });
        }
    }

    fn maybe_replenish_conn_window(&mut self, consumed: u64) {
        let Some(total) = self.total_consumed_data.checked_add(consumed)
            .filter(|&n| n <= self.total_recv_data) else {
            self.close_transport(self.last_activity, TransportErrorCode::INTERNAL_ERROR, b"consumed data");
            return;
        };
        let window = self.local_transport.initial_max_data;
        let Some(limit) = total.checked_add(window) else {
            self.close_transport(self.last_activity, TransportErrorCode::INTERNAL_ERROR, b"connection window");
            return;
        };
        self.total_consumed_data = total;
        let target = limit.min(crate::varint::VARINT_MAX);
        let increase = target.saturating_sub(self.local_max_data);
        if increase > 0 && (target == crate::varint::VARINT_MAX || increase >= window >> 1) {
            self.local_max_data = target;
            self.queue_control(RetransmitControl::MaxData(target));
        }
    }

    // -----------------------------------------------------------------------
    // Outbound Packet Generation (`poll_transmit`)
    // -----------------------------------------------------------------------

    /// Build the next outbound UDP datagram into `out` (appending to `out` and returning its
    /// [`Transmit`] descriptor), or `None` if nothing is ready to send right now.
    pub fn poll_transmit(
        &mut self,
        now: Duration,
        max_datagrams: usize,
        out: &mut Buffer<'_, u8>,
    ) -> Option<Transmit> {
        if max_datagrams == 0 {
            return None;
        }
        // RFC 9000 §8.1. Reserve a full packet before consuming queued frames,
        // then charge only the bytes emitted, including ACKs, probes and closes.
        let limit = if self.side == Side::Server && !self.addr_validated {
            let limit = self.bytes_received_before_validation.checked_mul(3)?;
            if self.bytes_sent_before_validation.checked_add(crate::DEFAULT_MAX_UDP_PAYLOAD)? > limit {
                return None;
            }
            Some(limit)
        } else {
            None
        };
        if out.try_reserve(crate::DEFAULT_MAX_UDP_PAYLOAD).is_err() {
            return None;
        }
        let start = out.len();
        let Some(tx) = self.emit_datagram(now, out) else {
            out.truncate(start);
            return None;
        };
        if let Some(limit) = limit {
            let Some(total) = self.bytes_sent_before_validation.checked_add(tx.size)
                .filter(|&n| n <= limit && out.len().checked_sub(start) == Some(tx.size))
            else {
                out.truncate(start);
                self.close_transport(now, TransportErrorCode::INTERNAL_ERROR, b"amplification limit");
                return None;
            };
            self.bytes_sent_before_validation = total;
        }
        Some(tx)
    }

    fn emit_datagram(
        &mut self,
        now: Duration,
        out: &mut Buffer<'_, u8>,
    ) -> Option<Transmit> {
        let start = out.len();

        // RFC 9000 §10.2.3: the peer may have missed any part of our flight.
        // Send one datagram per available level, preserving the Initial padding
        // and anti-amplification checks on every poll.
        if let CloseState::Closing { code, next, .. } = &mut self.close_state {
            let mut payload = Buffer::new(self.alloc);
            if payload.try_reserve(MAX_CLOSE_REASON_LEN.saturating_add(12)).is_err() {
                return None;
            }
            let app = self.one_rtt_keys.as_ref().map(|_| PnSpaceId::AppData);
            let handshake = self.handshake_keys.as_ref().map(|_| PnSpaceId::Handshake);
            let (space, keys, pn) = loop {
                let space = (*next)?;
                let keys = match space {
                    PnSpaceId::Initial => {
                        *next = handshake.or(app);
                        self.initial_keys.as_ref()
                    }
                    PnSpaceId::Handshake => {
                        *next = app;
                        self.handshake_keys.as_ref()
                    }
                    PnSpaceId::AppData => {
                        *next = None;
                        self.one_rtt_keys.as_ref()
                    }
                };
                if let Some(keys) = keys {
                    let pn = self.spaces.get(space.index())?.next_pn;
                    if pn <= MAX_PACKET_NUMBER
                        && (!self.handshake_confirmed || space == PnSpaceId::AppData)
                    {
                        break (space, keys, pn);
                    }
                }
            };
            let code = *code;
            self.spaces.get_mut(space.index())?.next_pn = pn.checked_add(1)?;
            let limit = if space == PnSpaceId::Initial {
                self.initial_frame_limit(self.initial_token().len())
            } else {
                MAX_FRAME_PAYLOAD
            };
            if code.encode(space, self.close_reason.as_bytes(), limit, &mut payload).is_err() {
                return None;
            }
            let encoded = match space {
                PnSpaceId::Initial => write_long_packet_with_token(
                    LongPacketType::Initial,
                    &self.remote_cid,
                    &self.local_cid,
                    self.initial_token(),
                    pn,
                    payload.as_slice(),
                    if self.side == Side::Client { 1200 } else { 0 },
                    &keys.local,
                    out,
                ),
                PnSpaceId::Handshake => write_long_packet(
                    LongPacketType::Handshake,
                    &self.remote_cid,
                    &self.local_cid,
                    pn,
                    payload.as_slice(),
                    0,
                    &keys.local,
                    out,
                ),
                PnSpaceId::AppData => write_short_packet(
                    &self.remote_cid,
                    pn,
                    self.one_rtt_key_phase,
                    payload.as_slice(),
                    &keys.local,
                    out,
                ),
            };
            if encoded.is_err() {
                return None;
            }
            let size = out.len().checked_sub(start).filter(|&n| n != 0)?;
            self.last_send = now;
            return Some(Transmit { destination: self.remote, size });
        }

        if !matches!(self.close_state, CloseState::Open) {
            return None;
        }

        // Do not advertise 0-RTT acceptance before the endpoint has reserved
        // the ticket nonce, even if the caller polls transmission first.
        if self.pending_replay_check {
            return None;
        }

        // 2. Initial packet (if Initial keys exist and anything pending).
        let initial = self.spaces.first()?;
        if self.initial_keys.is_some()
            && (self.crypto_send.first()?.has_pending() || initial.ack_needed || initial.ping_needed)
        {
            if let Some(tx) = self.emit_long_crypto_packet(
                now,
                PnSpaceId::Initial,
                QuicEncryptionLevel::Initial,
                LongPacketType::Initial,
                out,
            ) {
                return Some(tx);
            }
            if !matches!(self.close_state, CloseState::Open) {
                return None;
            }
        }

        // 3. Handshake packet (if Handshake keys exist and anything pending).
        let handshake = self.spaces.get(PnSpaceId::Handshake.index())?;
        if self.handshake_keys.is_some()
            && (self.crypto_send.get(PnSpaceId::Handshake.index())?.has_pending()
                || handshake.ack_needed
                || handshake.ping_needed)
        {
            if let Some(tx) = self.emit_long_crypto_packet(
                now,
                PnSpaceId::Handshake,
                QuicEncryptionLevel::Handshake,
                LongPacketType::Handshake,
                out,
            ) {
                return Some(tx);
            }
            if !matches!(self.close_state, CloseState::Open) {
                return None;
            }
        }

        // 4. 0-RTT packet (client with 0-RTT keys before 1-RTT keys are installed).
        if self.side == Side::Client
            && self.one_rtt_keys.is_none()
            && self.zero_rtt_keys.is_some()
        {
            return self.emit_app_packet(now, true, out);
        }

        // 5. 1-RTT Short Header packet.
        if self.one_rtt_keys.is_some() {
            return self.emit_app_packet(now, false, out);
        }

        None
    }

    fn emit_long_crypto_packet(
        &mut self,
        now: Duration,
        space: PnSpaceId,
        level: QuicEncryptionLevel,
        ty: LongPacketType,
        out: &mut Buffer<'_, u8>,
    ) -> Option<Transmit> {
        let start = out.len();
        let space_idx = space.index();
        let frame_limit = if ty == LongPacketType::Initial {
            self.initial_frame_limit(self.initial_token().len())
        } else {
            MAX_FRAME_PAYLOAD
        };
        let state = self.spaces.get_mut(space_idx)?;
        let pn = state.next_pn;
        if pn > MAX_PACKET_NUMBER {
            self.close_transport(now, TransportErrorCode::INTERNAL_ERROR, b"packet number exhausted");
            return None;
        }
        if state.sent.len() >= MAX_SENT_PACKETS {
            self.close_transport(now, TransportErrorCode::INTERNAL_ERROR, b"sent packet limit");
            return None;
        }
        let can_send = self.cwnd.saturating_sub(self.bytes_in_flight) >= 1200
            || (self.pto_probes_remaining > 0 && state.ping_needed);
        if !can_send && ty == LongPacketType::Initial && self.side == Side::Client {
            return None;
        }
        let mut payload = Buffer::new(self.alloc);
        if let Err(error) = payload.try_reserve(frame_limit) {
            self.close_transport(now, error, b"long packet payload");
            return None;
        }
        let mut ack_eliciting = false;
        let mut crypto_range = None;

        if state.ack_needed && !state.recv_ranges.is_empty() {
            let ranges = state.recv_ranges.as_slice();
            // Worst case 19 bytes for the first range, 16 per extra range.
            let count = frame_limit.checked_sub(20)?.checked_div(16)?.checked_add(1)?;
            if let Err(error) = payload.put_ack(ranges.get(ranges.len().saturating_sub(count)..)?, 0) {
                self.close_transport(now, error, b"ACK encoding");
                return None;
            }
            state.ack_needed = false;
            state.ack_due = None;
            state.ack_eliciting_since_ack = 0;
        }

        let budget = if can_send {
            frame_limit.saturating_sub(payload.len()).saturating_sub(16)
        } else {
            0
        };
        let crypto = self.crypto_send.get_mut(space_idx)?;
        if let Some((off, len)) = crypto.take_chunk(budget) {
            let bytes = off.checked_add(len).and_then(|end| crypto.buf.as_slice().get(off..end));
            let (Ok(off), Ok(len), Some(bytes)) = (u16::try_from(off), u16::try_from(len), bytes) else {
                self.close_transport(now, TransportErrorCode::INTERNAL_ERROR, b"crypto range");
                return None;
            };
            if let Err(error) = payload.put_crypto(u64::from(off), bytes) {
                self.close_transport(now, error, b"crypto frame");
                return None;
            }
            crypto_range = Some((level, off, len));
            ack_eliciting = true;
        }

        if can_send && state.ping_needed {
            state.ping_needed = false;
            if !ack_eliciting {
                let Ok(ping) = u8::try_from(FRAME_PING) else { return None };
                if let Err(error) = payload.try_push(ping) {
                    self.close_transport(now, error, b"PING frame");
                    return None;
                }
                ack_eliciting = true;
            }
        }

        if payload.is_empty() {
            return None;
        }

        state.next_pn = pn.checked_add(1)?;
        // RFC 9000 §14.1: Client Initial and ack-eliciting Server Initial padded to >= 1200 bytes.
        let pad = if ty == LongPacketType::Initial && (self.side == Side::Client || ack_eliciting) {
            1200
        } else {
            0
        };

        let keys = match ty {
            LongPacketType::Initial => &self.initial_keys.as_ref()?.local,
            LongPacketType::Handshake => &self.handshake_keys.as_ref()?.local,
            LongPacketType::Retry | LongPacketType::ZeroRtt => return None,
        };
        let token = if ty == LongPacketType::Initial { self.initial_token() } else { &[] };
        if let Err(error) = write_long_packet_with_token(
            ty, &self.remote_cid, &self.local_cid, token, pn, payload.as_slice(), pad, keys, out,
        ) {
            self.close_transport(now, error, b"long packet encoding");
            return None;
        }
        let size = out.len().checked_sub(start)?;
        if ack_eliciting || pad != 0 {
            let packet = SentPacket {
                time_sent: now,
                size,
                stream_chunks: Buffer::new(self.alloc),
                controls: Buffer::new(self.alloc),
                crypto_range,
                ack_eliciting,
                is_zero_rtt: false,
            };
            let recorded = self.spaces.get_mut(space_idx)
                .ok_or(TransportFailure::Code(TransportErrorCode::INTERNAL_ERROR))
                .and_then(|s| s.sent.try_insert(pn, packet).map_err(TransportFailure::from));
            if let Err(error) = recorded {
                out.truncate(start);
                self.close_transport(now, error, b"packet history");
                return None;
            }
            self.bytes_in_flight = self.bytes_in_flight.saturating_add(size);
            if ack_eliciting && !self.sent_since_last_recv {
                self.last_activity = now;
                self.sent_since_last_recv = true;
            }
            if ack_eliciting {
                self.pto_probes_remaining = self.pto_probes_remaining.saturating_sub(1);
            }
        }
        self.last_send = now;
        // RFC 9001 §4.9.1: Client discards Initial keys when sending its first Handshake packet.
        if ty == LongPacketType::Handshake && self.side == Side::Client && self.initial_keys.is_some()
        {
            self.discard_space(PnSpaceId::Initial.index());
        }
        Some(Transmit { destination: self.remote, size })
    }

    fn emit_app_packet(
        &mut self,
        now: Duration,
        is_zero_rtt: bool,
        out: &mut Buffer<'_, u8>,
    ) -> Option<Transmit> {
        let start = out.len();
        let space_idx = PnSpaceId::AppData.index();
        let state = self.spaces.get_mut(space_idx)?;
        let pn = state.next_pn;
        if pn > MAX_PACKET_NUMBER {
            self.close_transport(now, TransportErrorCode::INTERNAL_ERROR, b"packet number exhausted");
            return None;
        }
        // ACK-only packets need no history. Reserve the final slot for a PTO
        // probe and fail explicitly if even that probe goes unacknowledged.
        let probe = self.pto_probes_remaining > 0 && state.ping_needed;
        if probe && state.sent.len() >= MAX_SENT_PACKETS {
            self.close_transport(now, TransportErrorCode::INTERNAL_ERROR, b"sent packet limit");
            return None;
        }
        let can_send_data = probe
            || (state.sent.len() < MAX_SENT_PACKETS.saturating_sub(1)
                && self.cwnd.saturating_sub(self.bytes_in_flight) >= 1200);
        let mut payload = Buffer::new(self.alloc);
        let mut ack_eliciting = false;
        let mut crypto_range = None;
        let mut stream_chunks = Buffer::new(self.alloc);
        let mut controls = Buffer::new(self.alloc);

        // 1. ACK (1-RTT only; never in 0-RTT per RFC 9000 §12.5).
        let send_ack = !is_zero_rtt && state.ack_needed && !state.recv_ranges.is_empty();
        let queued = !self.send_datagrams.is_empty() || !self.pending_streams.is_empty()
            || (!is_zero_rtt && (state.ping_needed || !self.pending_path_responses.is_empty()
                || !self.pending_controls.is_empty() || self.crypto_send.get(space_idx)?.has_pending()));
        if !send_ack && !(can_send_data && queued) {
            return None;
        }
        if let Err(error) = payload.try_reserve(MAX_FRAME_PAYLOAD) {
            self.close_transport(now, error, b"application packet payload");
            return None;
        }
        if send_ack {
            let delay_us = now.saturating_sub(state.largest_recv_time).as_micros();
            // Default ack_delay_exponent = 3.
            let delay = delay_us.checked_shr(3)?.min(u128::from(crate::VARINT_MAX));
            let Ok(delay_enc) = u64::try_from(delay) else { return None };
            if let Err(error) = payload.put_ack(state.recv_ranges.as_slice(), delay_enc) {
                self.close_transport(now, error, b"ACK encoding");
                return None;
            }
            state.ack_needed = false;
            state.ack_due = None;
            state.ack_eliciting_since_ack = 0;
        }

        // 2. PATH_RESPONSE (1-RTT only).
        if can_send_data && !is_zero_rtt {
            while MAX_FRAME_PAYLOAD.saturating_sub(payload.len()) >= 9 {
                let Some(tok) = self.pending_path_responses.pop_front() else { break };
                let Ok(response) = u8::try_from(FRAME_PATH_RESPONSE) else { return None };
                if let Err(error) = payload.try_push(response).map_err(|e| e.why)
                    .and_then(|()| payload.try_extend_from_slice(&tok))
                {
                    self.close_transport(now, error, b"path response frame");
                    return None;
                }
                ack_eliciting = true;
            }
        }

        // 3. 1-RTT CRYPTO (`NewSessionTicket`, 1-RTT only).
        if can_send_data && !is_zero_rtt {
            let budget = MAX_FRAME_PAYLOAD.saturating_sub(payload.len()).saturating_sub(16);
            let crypto = self.crypto_send.get_mut(space_idx)?;
            if let Some((off, len)) = crypto.take_chunk(budget) {
                let bytes = off.checked_add(len).and_then(|end| crypto.buf.as_slice().get(off..end));
                let (Ok(off), Ok(len), Some(bytes)) = (u16::try_from(off), u16::try_from(len), bytes) else {
                    self.close_transport(now, TransportErrorCode::INTERNAL_ERROR, b"crypto range");
                    return None;
                };
                if let Err(error) = payload.put_crypto(u64::from(off), bytes) {
                    self.close_transport(now, error, b"crypto frame");
                    return None;
                }
                crypto_range = Some((QuicEncryptionLevel::OneRtt, off, len));
                ack_eliciting = true;
            }
        }

        // 4. Pending control frames (`HANDSHAKE_DONE`, `RESET_STREAM`, `STOP_SENDING`, `MAX_*`).
        if can_send_data && !is_zero_rtt {
            while MAX_FRAME_PAYLOAD.saturating_sub(payload.len()) >= 32 {
                let Some(ctrl) = self.pending_controls.pop_front() else { break };
                let encoded = match ctrl {
                    RetransmitControl::HandshakeDone => {
                        let Ok(done) = u8::try_from(FRAME_HANDSHAKE_DONE) else { return None };
                        payload.try_push(done).map_err(TransportFailure::from)
                    }
                    RetransmitControl::ResetStream { id, code, final_size } => {
                        payload.put_reset_stream(id, code, final_size)
                    }
                    RetransmitControl::StopSending { id, code } => {
                        payload.put_stop_sending(id, code)
                    }
                    RetransmitControl::MaxData(limit) => payload.put_max_data(limit),
                    RetransmitControl::MaxStreamData { id, limit } => payload.put_max_stream_data(id, limit),
                    RetransmitControl::MaxStreams { dir, limit } => payload.put_max_streams(dir, limit),
                };
                if let Err(error) = encoded.and_then(|()| controls.try_push(ctrl).map_err(TransportFailure::from)) {
                    self.close_transport(now, error, b"control frame");
                    return None;
                }
                ack_eliciting = true;
            }
        }

        // 5. RFC 9221 permits DATAGRAM in both 0-RTT and 1-RTT.
        if can_send_data {
            while let Some(dgram) = self.send_datagrams.front() {
                // Admission checked the encoded length against MAX_FRAME_PAYLOAD.
                // Reserve a conservative header when packing additional frames.
                if !payload.is_empty()
                    && dgram.len().saturating_add(8) > MAX_FRAME_PAYLOAD.saturating_sub(payload.len())
                {
                    break;
                }
                let Some(dgram) = self.send_datagrams.pop_front() else { break };
                if let Err(error) = payload.put_datagram(dgram.as_slice()) {
                    self.close_transport(now, error, b"datagram frame");
                    return None;
                }
                ack_eliciting = true;
            }
        }

        // 6. STREAM frames (respecting congestion window and flow control).
        if can_send_data {
            let mut conn_credit = self.peer_max_data.saturating_sub(self.total_sent_data);
            // Keep connection-blocked streams pending. Stream-blocked ones
            // are reactivated by MAX_STREAM_DATA, and completed ones leave the set.
            with alloc = self.alloc.local() {
                let mut inactive = cap::Vec::<StreamId>::new();
                let mut stream_error: Option<(TransportFailure, &[u8])> = None;
                for &id in self.pending_streams.iter() {
                    let budget = MAX_FRAME_PAYLOAD.saturating_sub(payload.len()).saturating_sub(24);
                    if budget == 0 {
                        break;
                    }
                    if let Some(st) = self.send_streams.get_mut(&id) {
                        if let Some((off, at, len, fin, fresh)) = st.take_send(budget, conn_credit) {
                            let bytes = at.checked_add(len).and_then(|end| st.buf.as_slice().get(at..end));
                            let (Some(bytes), Some(credit), Some(total)) = (
                                bytes, conn_credit.checked_sub(fresh), self.total_sent_data.checked_add(fresh),
                            ) else {
                                stream_error = Some((TransportErrorCode::INTERNAL_ERROR.into(), b"stream range or credit"));
                                break;
                            };
                            if let Err(error) = payload.put_stream(id, off, fin, bytes)
                                .and_then(|()| stream_chunks.try_push((id, off, len, fin)).map_err(TransportFailure::from))
                            {
                                stream_error = Some((error, b"stream frame"));
                                break;
                            }
                            conn_credit = credit;
                            self.total_sent_data = total;
                            ack_eliciting = true;
                        }
                        if st.has_sendable(u64::MAX) {
                            continue;
                        }
                    }
                    let staged = inactive.try_push(id);
                    if let Err(error) = staged {
                        stream_error = Some((error.into(), b"inactive stream list"));
                        break;
                    }
                }
                if let Some((error, reason)) = stream_error {
                    self.close_transport(now, error, reason);
                    return None;
                }
                for &id in inactive.iter() {
                    self.pending_streams.remove(&id);
                }
            }
        }

        // 7. Keep-alive or PTO PING.
        if can_send_data && !is_zero_rtt && state.ping_needed {
            state.ping_needed = false;
            if !ack_eliciting {
                let Ok(ping) = u8::try_from(FRAME_PING) else { return None };
                if let Err(error) = payload.try_push(ping) {
                    self.close_transport(now, error, b"PING frame");
                    return None;
                }
                ack_eliciting = true;
            }
        }

        if payload.is_empty() {
            return None;
        }

        state.next_pn = pn.checked_add(1)?;
        let encoded = if is_zero_rtt {
            let keys = self.zero_rtt_keys.as_ref()?;
            write_long_packet(
                LongPacketType::ZeroRtt,
                &self.remote_cid,
                &self.local_cid,
                pn,
                payload.as_slice(),
                0,
                keys,
                out,
            )
        } else {
            let keys = &self.one_rtt_keys.as_ref()?.local;
            write_short_packet(
                &self.remote_cid,
                pn,
                self.one_rtt_key_phase,
                payload.as_slice(),
                keys,
                out,
            )
        };
        if let Err(error) = encoded {
            self.close_transport(now, error, b"app packet encoding");
            return None;
        }
        let size = out.len().checked_sub(start)?;
        if ack_eliciting {
            let packet = SentPacket {
                time_sent: now,
                size,
                stream_chunks,
                controls,
                crypto_range,
                ack_eliciting,
                is_zero_rtt,
            };
            if let Err(error) = state.sent.try_insert(pn, packet) {
                out.truncate(start);
                self.close_transport(now, error.why, b"packet history");
                return None;
            }
            self.bytes_in_flight = self.bytes_in_flight.saturating_add(size);
            if !self.sent_since_last_recv {
                self.last_activity = now;
                self.sent_since_last_recv = true;
            }
            self.pto_probes_remaining = self.pto_probes_remaining.saturating_sub(1);
        }
        // An ACK for reordered old packets alone cannot authorize another update.
        if send_ack && self.handshake_confirmed && self.next_one_rtt_keys.is_none()
            && state.largest_recv_pn().is_some_and(|largest| {
                self.phase_bounds.current_min.is_some_and(|first| largest >= first)
            })
        {
            self.prepare_next_phase();
        }
        self.last_send = now;
        Some(Transmit { destination: self.remote, size })
    }
}

// ---------------------------------------------------------------------------
// Stream & Datagram Sub-Handles (matching blaze-http::h3::endpoint's clean API)
// ---------------------------------------------------------------------------

/// Stream allocation & acceptance handle on a [`Connection`].
pub struct Streams<'c, 'a> {
    conn: &'c mut Connection<'a>,
}

impl<'a> Streams<'_, 'a> {
    /// Open a local stream if peer credit and local stream state are available.
    pub fn open(&mut self, dir: Dir) -> Option<StreamId> {
        let (next_slot, max_slot, send_win) = match dir {
            Dir::Bi => (
                &mut self.conn.next_local_bidi,
                self.conn.max_local_bidi,
                // RFC 9000 §18.2: peer's `bidi_remote` governs our send credit on locally-initiated bidi streams.
                self.conn.peer_params.initial_max_stream_data_bidi_remote,
            ),
            Dir::Uni => (
                &mut self.conn.next_local_uni,
                self.conn.max_local_uni,
                self.conn.peer_params.initial_max_stream_data_uni,
            ),
        };
        if *next_slot >= max_slot.min(crate::wire::MAX_STREAM_COUNT)
            || self.conn.send_streams.len() >= MAX_STREAM_STATES
            || (dir == Dir::Bi && self.conn.recv_streams.len() >= MAX_STREAM_STATES)
        {
            return None;
        }
        let idx = *next_slot;
        let next = idx.checked_add(1)?;
        let id = StreamId::new(self.conn.side, dir, idx);
        let send = SendStreamState::new(send_win, self.conn.alloc);
        if self.conn.send_streams.try_insert(id, send).is_err() {
            return None;
        }
        if dir == Dir::Bi {
            let recv_win = self.conn.local_transport.initial_max_stream_data;
            let recv = RecvStreamState::new(recv_win, self.conn.alloc);
            if self.conn.recv_streams.try_insert(id, recv).is_err() {
                self.conn.send_streams.remove(&id);
                return None;
            }
        }
        *next_slot = next;
        Some(id)
    }

    /// Accept the next peer-initiated stream of direction `dir`.
    pub fn accept(&mut self, dir: Dir) -> Option<StreamId> {
        let (next, opened) = match dir {
            Dir::Bi => (&mut self.conn.next_accept_bidi, self.conn.next_peer_bidi),
            Dir::Uni => (&mut self.conn.next_accept_uni, self.conn.next_peer_uni),
        };
        if *next >= opened.min(crate::wire::MAX_STREAM_COUNT) {
            return None;
        }
        let peer = match self.conn.side {
            Side::Client => Side::Server,
            Side::Server => Side::Client,
        };
        let id = StreamId::new(peer, dir, *next);
        *next = next.checked_add(1)?;
        Some(id)
    }
}

/// Send-side stream handle on a [`Connection`].
pub struct SendStream<'c, 'a> {
    conn: &'c mut Connection<'a>,
    id: StreamId,
}

impl SendStream<'_, '_> {
    /// Queue bytes to send on this stream, returning bytes accepted.
    pub fn write(&mut self, data: &[u8]) -> Result<usize, WriteError> {
        let st = self.conn.send_streams.get_mut(&self.id).ok_or(WriteError::ClosedStream)?;
        if let Some(code) = st.stopped_code {
            return Err(WriteError::Stopped(code));
        }
        if st.fin_queued || st.reset_code.is_some() {
            return Err(WriteError::ClosedStream);
        }
        let queued = st.buf.len().checked_sub(st.buf_head).ok_or(WriteError::ClosedStream)?;
        let room = SEND_STREAM_BUF_CAP.saturating_sub(queued);
        if room == 0 {
            st.was_blocked = true;
            return Err(WriteError::Blocked);
        }
        let remaining = crate::varint::VARINT_MAX.saturating_sub(st.write_end);
        if remaining == 0 {
            return Err(WriteError::ClosedStream);
        }
        let take = data.len().min(room).min(usize::try_from(remaining).unwrap_or(usize::MAX));
        let bytes = data.get(..take).ok_or(WriteError::ClosedStream)?;
        let Ok(len) = u64::try_from(take) else { return Err(WriteError::ClosedStream) };
        let end = st.write_end.checked_add(len).ok_or(WriteError::ClosedStream)?;
        if st.has_sendable(u64::MAX) || (end > st.next_send && st.next_send < st.max_stream_data) {
            if let Err(error) = self.conn.pending_streams.try_insert(self.id) {
                self.conn.close_transport(self.conn.last_activity, error.why, b"pending stream allocation");
                return Err(WriteError::ClosedStream);
            }
        }
        if let Err(error) = st.buf.try_extend_from_slice(bytes) {
            self.conn.close_transport(self.conn.last_activity, error, b"stream send buffer");
            return Err(WriteError::ClosedStream);
        }
        st.write_end = end;
        if take < data.len() {
            st.was_blocked = true;
        }
        Ok(take)
    }

    /// Queue the stream's FIN once all previously written bytes are sent.
    pub fn finish(&mut self) -> Result<(), FinishError> {
        let st = self.conn.send_streams.get_mut(&self.id).ok_or(FinishError::ClosedStream)?;
        if let Some(code) = st.stopped_code {
            return Err(FinishError::Stopped(code));
        }
        if st.reset_code.is_some() || st.fin_queued {
            return Err(FinishError::ClosedStream);
        }
        if let Err(error) = self.conn.pending_streams.try_insert(self.id) {
            self.conn.close_transport(self.conn.last_activity, error.why, b"pending FIN allocation");
            return Err(FinishError::ClosedStream);
        }
        st.fin_queued = true;
        Ok(())
    }

    /// Abruptly reset this send stream with `error_code` (`RESET_STREAM`).
    pub fn reset(&mut self, error_code: VarInt) -> Result<(), ClosedStream> {
        let st = self.conn.send_streams.get_mut(&self.id).ok_or(ClosedStream)?;
        if st.reset_code.is_some() || st.stopped_code.is_some() || st.finished_emitted {
            return Err(ClosedStream);
        }
        st.reset_code = Some(error_code);
        let final_size = st.next_send;
        st.buf.clear();
        st.retransmit.clear();
        self.conn.queue_control(RetransmitControl::ResetStream {
            id: self.id,
            code: error_code,
            final_size,
        });
        self.conn.maybe_replenish_peer_streams(self.id);
        Ok(())
    }
}

/// Receive-side stream handle on a [`Connection`].
pub struct RecvStream<'c, 'a> {
    conn: &'c mut Connection<'a>,
    id: StreamId,
}

impl<'c, 'a> RecvStream<'c, 'a> {
    /// Open an ordered chunk reader over this receive stream.
    pub fn read(&'c mut self, _ordered: bool) -> Result<Chunks<'c, 'a>, ClosedStream> {
        let start = self.conn.recv_streams.get(&self.id).ok_or(ClosedStream)?.read_offset;
        Ok(Chunks { conn: self.conn, id: self.id, start })
    }

    /// Ask the peer to stop sending on this stream (`STOP_SENDING`).
    pub fn stop(&mut self, error_code: VarInt) -> Result<(), ClosedStream> {
        let st = self.conn.recv_streams.get_mut(&self.id).ok_or(ClosedStream)?;
        if st.stopped_code.is_some() || st.fin_delivered || st.reset_code.is_some() {
            return Err(ClosedStream);
        }
        let discarded = st.highest_recv.checked_sub(st.read_offset).ok_or(ClosedStream)?;
        if let Err(error) = st.discard_chunks(&mut self.conn.available_stream_chunks) {
            self.conn.close_transport(self.conn.last_activity, error, b"stream chunk accounting");
            return Err(ClosedStream);
        }
        st.stopped_code = Some(error_code);
        st.read_offset = st.highest_recv;
        if discarded > 0 {
            self.conn.maybe_replenish_conn_window(discarded);
        }
        self.conn.queue_control(RetransmitControl::StopSending {
            id: self.id,
            code: error_code,
        });
        self.conn.maybe_replenish_peer_streams(self.id);
        Ok(())
    }
}

/// One ordered chunk read from a [`RecvStream`].
pub struct Chunk<'a> {
    pub bytes: Buffer<'a, u8>,
}

/// Active ordered reader over a [`RecvStream`].
pub struct Chunks<'c, 'a> {
    conn: &'c mut Connection<'a>,
    id: StreamId,
    start: u64,
}

impl<'a> Chunks<'_, 'a> {
    /// Read the next contiguous chunk up to `max_len` bytes (`Ok(None)` = clean FIN).
    pub fn next(&mut self, max_len: usize) -> Result<Option<Chunk<'a>>, ReadError> {
        let Some(st) = self.conn.recv_streams.get_mut(&self.id) else {
            return Ok(None);
        };
        if let Some(code) = st.reset_code {
            return Err(ReadError::Reset(code));
        }
        if st.stopped_code.is_some() || (st.chunks.is_empty() && st.final_size == Some(st.read_offset)) {
            st.fin_delivered |= st.stopped_code.is_none();
            self.conn.maybe_replenish_peer_streams(self.id);
            return Ok(None);
        }
        if max_len == 0 || !st.has_readable() {
            return Err(ReadError::Blocked);
        }
        st.take_readable(max_len, &mut self.conn.available_stream_chunks).map(Some).map_err(|error| {
            // A failed copy cannot generate another readability edge. Wake via ConnectionLost.
            self.conn.close_transport(self.conn.last_activity, error, b"stream read buffer");
            ReadError::Blocked
        })
    }

    /// Release consumed flow-control credit (`MAX_STREAM_DATA` / `MAX_DATA`), returning whether
    /// new flow-control frames were queued.
    pub fn finalize(self) -> bool {
        let mut sent_fc = false;
        let Some(st) = self.conn.recv_streams.get_mut(&self.id) else { return false };
        // The reader borrows the stream exclusively. Only take_readable advances this offset.
        let Some(consumed) = st.read_offset.checked_sub(self.start) else {
            self.conn.close_transport(self.conn.last_activity, TransportErrorCode::INTERNAL_ERROR, b"stream read offset");
            return false;
        };
        if let Some(new_limit) = st.maybe_replenish_window() {
            self.conn.queue_control(RetransmitControl::MaxStreamData { id: self.id, limit: new_limit });
            sent_fc = true;
        }
        if consumed > 0 {
            let prev = self.conn.local_max_data;
            self.conn.maybe_replenish_conn_window(consumed);
            sent_fc |= self.conn.local_max_data > prev;
        }
        sent_fc
    }
}

/// RFC 9221 unreliable datagram handle on a [`Connection`].
pub struct Datagrams<'c, 'a> {
    conn: &'c mut Connection<'a>,
}

impl<'a> Datagrams<'_, 'a> {
    /// Queue an unreliable QUIC `DATAGRAM` frame for transmission.
    pub fn send(&mut self, data: &[u8]) -> Result<(), SendDatagramError> {
        if self.conn.is_closed() {
            return Err(SendDatagramError::Disabled);
        }
        let Some(peer_max) = self.conn.peer_params.max_datagram_frame_size.filter(|&max| max != 0) else {
            return Err(SendDatagramError::UnsupportedByPeer);
        };
        // RFC 9221 §3: max_datagram_frame_size applies to the encoded DATAGRAM frame (type + len + payload).
        if data.len() > MAX_FRAME_PAYLOAD {
            return Err(SendDatagramError::TooLarge);
        }
        let Ok(len) = u32::try_from(data.len()) else {
            return Err(SendDatagramError::TooLarge);
        };
        let len_vi = VarInt::from_u32(len).encoded_len();
        let encoded_len = 1usize.saturating_add(len_vi).saturating_add(data.len());
        if encoded_len > MAX_FRAME_PAYLOAD
            || !u64::try_from(encoded_len).is_ok_and(|len| len <= peer_max)
        {
            return Err(SendDatagramError::TooLarge);
        }
        let mut payload = Buffer::new(self.conn.alloc);
        payload.try_extend_from_slice(data).map_err(SendDatagramError::Allocation)?;
        if self.conn.send_datagrams.len() >= MAX_SEND_DATAGRAMS {
            self.conn.send_datagrams.pop_front();
        }
        with alloc = self.conn.alloc.local() {
            self.conn.send_datagrams.try_push_back(payload).map_err(|e| SendDatagramError::Allocation(e.why))
        }
    }

    /// Pop the oldest received unreliable QUIC `DATAGRAM` payload.
    pub fn pop_received(&mut self) -> Option<Buffer<'a, u8>> {
        let dgram = self.conn.recv_datagrams.pop_front()?;
        self.conn.recv_datagram_bytes =
            self.conn.recv_datagram_bytes.saturating_sub(dgram.len().saturating_add(DATAGRAM_ENTRY_OVERHEAD));
        Some(dgram)
    }
}

// ---------------------------------------------------------------------------
// Internal TLS Error -> RFC 9001 CRYPTO_ERROR Alert Mapping
// ---------------------------------------------------------------------------

fn tls_error_code(err: TlsError, side: Side, level: QuicEncryptionLevel) -> TransportErrorCode {
    use blaze_tls::{HandshakeError as H, RecordError as R, X509Error as X};

    let alert = match err {
        TlsError::AlertReceived { description, .. } => description,
        TlsError::Certificate(e) => match e {
            X::Expired { .. } | X::NotYetValid { .. } => AlertDescription::CertificateExpired,
            X::UnknownIssuer => AlertDescription::UnknownCa,
            X::UnsupportedVersion(_) | X::UnsupportedSignatureAlgorithm
            | X::UnsupportedPublicKey => AlertDescription::UnsupportedCertificate,
            X::RootStoreFull => AlertDescription::InternalError,
            X::UnexpectedEof | X::UnexpectedTag { .. } | X::InvalidDerLength | X::TrailingData
            | X::InvalidBitString | X::InvalidOid | X::SignatureAlgorithmMismatch
            | X::InvalidPublicKey | X::Ed25519Key(_) | X::InvalidValidityTime | X::DuplicateExtension
            | X::UnsupportedCriticalExtension | X::InvalidExtension(_) | X::HostnameMismatch
            | X::InvalidExtendedKeyUsage | X::InvalidKeyUsage | X::InvalidCaConstraints
            | X::BadSignature | X::ChainTooDeep => AlertDescription::BadCertificate,
        },
        TlsError::Handshake(h) => match h {
            H::QUIC_TRAILING_CRYPTO | H::QUIC_INVALID_EARLY_DATA_SIZE => {
                return TransportErrorCode::PROTOCOL_VIOLATION;
            }
            // RFC 9001 §4.4 forbids post-handshake CertificateRequest (13).
            H::UnexpectedMessage { got: 13, .. }
                if side == Side::Client && level == QuicEncryptionLevel::OneRtt =>
            {
                return TransportErrorCode::PROTOCOL_VIOLATION;
            }
            // Includes TLS KeyUpdate, explicitly 0x010a in RFC 9001 §6.
            H::UnexpectedMessage { .. } | H::SecondHelloRetryRequest => {
                AlertDescription::UnexpectedMessage
            }
            H::InvalidAlpn => AlertDescription::NoApplicationProtocol,
            H::InvalidFinishedMac | H::InvalidCertificateVerify => AlertDescription::DecryptError,
            H::MissingExtension(_) => AlertDescription::MissingExtension,
            H::UnexpectedExtension(_) => AlertDescription::UnsupportedExtension,
            H::UnsupportedVersion(_) => AlertDescription::ProtocolVersion,
            H::MalformedMessage(_) | H::MessageTooLarge { .. } | H::EmptyCertificateChain => {
                AlertDescription::DecodeError
            }
            H::UnsupportedCipherSuite(_) | H::UnsupportedGroup(_)
            | H::UnsupportedSignatureScheme(_) => match side {
                Side::Server => AlertDescription::HandshakeFailure,
                Side::Client => AlertDescription::IllegalParameter,
            },
            H::InvalidKeyShare | H::MlKem(_) | H::InvalidServerHello(_) | H::InvalidHelloRetryRequest(_)
            | H::PolicyViolation(_) => AlertDescription::IllegalParameter,
            H::BufferTooSmall => AlertDescription::InternalError,
        },
        TlsError::Record(e) => match e {
            R::OversizedPlaintext { .. } | R::OversizedCiphertext { .. } => {
                AlertDescription::RecordOverflow
            }
            R::TruncatedCiphertext { .. } | R::DecryptionFailed => AlertDescription::BadRecordMac,
            R::InvalidContentType(_) | R::InvalidInnerContentType(_) | R::BadRecordVersion(_)
            | R::EmptyInnerPlaintext | R::InvalidChangeCipherSpec
            | R::UnexpectedPlaintextRecord(_) => AlertDescription::UnexpectedMessage,
            R::SequenceOverflow | R::OutputBufferFull => AlertDescription::InternalError,
        },
        TlsError::InvalidServerName => AlertDescription::UnrecognizedName,
        TlsError::ConnectionClosed | TlsError::BufferFull => AlertDescription::InternalError,
    };
    TransportErrorCode::crypto(alert.to_u8())
}

#[test]
fn stream_reassembly_slots_are_shared_and_released_once() {
    let alloc = blaze_own::testing::heap().shared();
    let mut first = RecvStreamState::new(16, alloc);
    let mut second = RecvStreamState::new(16, alloc);
    let mut slots = 2;
    assert_eq!(first.insert(0, b"ab", false, 16, &mut slots), Ok((2, true)));
    assert_eq!(second.insert(1, b"y", false, 14, &mut slots), Ok((2, false)));
    assert_eq!(slots, 0);
    assert_eq!(second.insert(1, b"y", false, 12, &mut slots), Ok((0, false)));
    let chunk = crate::must_ok(first.take_readable(1, &mut slots), "read first byte");
    assert_eq!(chunk.bytes.as_slice(), b"a");
    assert_eq!(slots, 0);
    let chunk = crate::must_ok(first.take_readable(1, &mut slots), "read second byte");
    assert_eq!(chunk.bytes.as_slice(), b"b");
    assert_eq!(slots, 1);
    // Two holes need two slots. Failing to stage the second commits neither.
    assert!(second.insert(0, b"xyz", true, 12, &mut slots).is_err());
    assert_eq!(second.final_size, None);
    assert_eq!(second.buffered_bytes, 1);
    assert_eq!(slots, 1);
    assert_eq!(second.insert(0, b"x", false, 12, &mut slots), Ok((0, true)));
    assert_eq!(slots, 0);
    crate::must_ok(second.discard_chunks(&mut slots), "receive stream operation");
    crate::must_ok(second.discard_chunks(&mut slots), "receive stream operation");
    assert_eq!(slots, 2);
}

#[test]
fn receive_credit_stops_at_the_varint_limit() {
    let alloc = blaze_own::testing::heap().shared();
    let mut stream = RecvStreamState::new(16, alloc);
    let mut slots = 1;
    stream.read_offset = crate::VARINT_MAX - 1;
    stream.highest_recv = stream.read_offset;
    stream.max_stream_data = stream.read_offset;
    assert_eq!(stream.maybe_replenish_window(), Some(crate::VARINT_MAX));
    assert_eq!(stream.maybe_replenish_window(), None);
    assert_eq!(stream.insert(crate::VARINT_MAX, b"x", true, 1, &mut slots),
        Err(TransportErrorCode::FRAME_ENCODING_ERROR.into()));
    let offset = stream.read_offset;
    assert_eq!(stream.insert(offset, b"x", true, 0, &mut slots),
        Err(TransportErrorCode::FLOW_CONTROL_ERROR.into()));
    assert_eq!(stream.insert(offset, b"x", true, 1, &mut slots), Ok((1, true)));
    assert_eq!(stream.final_size, Some(crate::VARINT_MAX));
}

#[test]
fn quic_preserves_tls_alert_codes_and_transport_exceptions() {
    use blaze_tls::{HandshakeError as H, X509Error};
    let code = |err| tls_error_code(err, Side::Client, QuicEncryptionLevel::OneRtt).into_inner();
    for byte in 0..=u8::MAX {
        let err = TlsError::AlertReceived { level: 2, description: AlertDescription::from_u8(byte) };
        assert_eq!(code(err), 0x100 + u64::from(byte));
    }
    assert_eq!(code(H::UnexpectedMessage { expected: "NewSessionTicket", got: 24 }.into()), 0x10a);
    assert_eq!(code(H::UnexpectedMessage { expected: "NewSessionTicket", got: 13 }.into()), 0x0a);
    assert_eq!(code(H::QUIC_TRAILING_CRYPTO.into()), 0x0a);
    assert_eq!(code(H::InvalidAlpn.into()), 0x178);
    assert_eq!(code(H::MissingExtension(57).into()), 0x16d);
    assert_eq!(code(H::PolicyViolation("key_share in EncryptedExtensions").into()), 0x12f);
    assert_eq!(code(H::UnexpectedExtension(0xfafa).into()), 0x16e);
    assert_eq!(code(H::MalformedMessage("length").into()), 0x132);
    assert_eq!(code(X509Error::UnknownIssuer.into()), 0x130);
    assert_eq!(code(X509Error::Expired { now: 2, not_after: 1 }.into()), 0x12d);
}
