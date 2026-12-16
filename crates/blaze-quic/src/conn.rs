//! Sans-IO RFC 9000 / 9001 / 9002 / 9221 QUIC connection state machine.

#![blaze::sans_io]

use core::net::SocketAddr;
use core::time::Duration;

use blaze_own::{Arc, BTreeMap, BTreeSet, Box, SharedAlloc, Vec, VecDeque};
use blaze_tls::{
    AlertDescription, CertVerifier, ClientEntropy, MAX_QUIC_TRANSPORT_PARAMS_LEN,
    QuicEncryptionLevel, QuicKeyPair, QuicPacketKeys, QuicTicketData, QuicTlsClient, QuicTlsOutput,
    QuicTlsServer, ServerEntropy, ServerName, TlsError, derive_initial_keys,
};

use crate::config::{ClientConfig, ServerConfig, TransportConfig};
use crate::types::{
    ApplicationClose, CloseReason, ClosedStream, ConnectError, ConnectionClose, ConnectionError,
    ConnectionEvent, ConnectionId, Dir, EndpointEvent, Event, FinishError, MAX_CLOSE_REASON_LEN,
    ReadError, SendDatagramError, Side, StreamEvent, StreamId, Transmit, TransportError,
    TransportErrorCode, WriteError,
};
use crate::varint::VarInt;
use crate::wire::{
    AckFrame, FRAME_HANDSHAKE_DONE, FRAME_PATH_RESPONSE, FRAME_PING, Frame, LongPacketType,
    MAX_PACKET_NUMBER, OpenPacketError, PacketHeader, QUIC_VERSION_1, TransportParams,
    decode_frame, inspect_packet, put_ack, put_connection_close_app,
    put_connection_close_transport, put_crypto, put_datagram, put_max_data, put_max_stream_data,
    put_max_streams, put_reset_stream, put_stop_sending, put_stream, unprotect_and_open,
    write_long_packet, write_long_packet_with_token, write_short_packet,
};

const INITIAL_RTT: Duration = Duration::from_millis(333);
const INITIAL_RTTVAR: Duration = Duration::from_micros(166_500);
const GRANULARITY: Duration = Duration::from_millis(1);
const MAX_ACK_DELAY: Duration = Duration::from_millis(25);
const PACKET_THRESHOLD: u64 = 3;
const MIN_CWND: usize = 2_400;
const SEND_STREAM_BUF_CAP: usize = 512 << 10;
const MAX_BUFFERED_0RTT: usize = 16;
const MAX_FRAME_PAYLOAD: usize = 1_100;
const MAX_CRYPTO_BUFFER_BYTES: usize = 64 << 10;
const MAX_SEND_DATAGRAMS: usize = 64;
const DATAGRAM_ENTRY_OVERHEAD: usize = 16;

/// Packet number space index (RFC 9000 §12.3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum PnSpaceId {
    Initial = 0,
    Handshake = 1,
    AppData = 2,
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

struct SentPacket<'a> {
    time_sent: Duration,
    ack_eliciting: bool,
    in_flight: bool,
    size: usize,
    is_zero_rtt: bool,
    crypto_range: Option<(QuicEncryptionLevel, usize, usize)>,
    stream_chunks: Vec<(StreamId, u64, usize, bool), SharedAlloc<'a>>,
    controls: Vec<RetransmitControl, SharedAlloc<'a>>,
}

struct PnSpace<'a> {
    next_pn: u64,
    largest_acked: Option<u64>,
    recv_floor: u64,
    largest_recv_pn: Option<u64>,
    largest_recv_time: Duration,
    /// Sorted, merged inclusive ranges `[start, end]` of received packet numbers.
    recv_ranges: Vec<(u64, u64), SharedAlloc<'a>>,
    last_recv_reordered: bool,
    ack_eliciting_since_ack: u32,
    ack_needed: bool,
    ack_due: Option<Duration>,
    ping_needed: bool,
    sent: BTreeMap<u64, SentPacket<'a>, SharedAlloc<'a>>,
    loss_time: Option<Duration>,
}

impl<'a> PnSpace<'a> {
    fn new(alloc: SharedAlloc<'a>) -> Self {
        Self {
            next_pn: 0,
            largest_acked: None,
            recv_floor: 0,
            largest_recv_pn: None,
            largest_recv_time: Duration::ZERO,
            recv_ranges: Vec::new_in(alloc),
            last_recv_reordered: false,
            ack_eliciting_since_ack: 0,
            ack_needed: false,
            ack_due: None,
            ping_needed: false,
            sent: BTreeMap::new_in(alloc),
            loss_time: None,
        }
    }

    /// Record a received packet number. Returns `true` if new, `false` if duplicate.
    fn record_recv(&mut self, pn: u64, now: Duration) -> bool {
        if pn < self.recv_floor || pn > MAX_PACKET_NUMBER {
            return false;
        }
        let mut idx = self.recv_ranges.as_slice().partition_point(|&(_, end)| end < pn);
        if self.recv_ranges.get(idx).is_some_and(|&(start, _)| start <= pn) {
            return false;
        }
        self.recv_ranges.insert_shift(idx, (pn, pn));
        // Merge with previous if adjacent.
        if idx > 0 && self.recv_ranges[idx - 1].1 + 1 >= self.recv_ranges[idx].0 {
            self.recv_ranges[idx - 1].1 = self.recv_ranges[idx - 1].1.max(self.recv_ranges[idx].1);
            self.recv_ranges.remove_shift(idx);
            idx -= 1;
        }
        // Merge with next if adjacent.
        if idx + 1 < self.recv_ranges.len()
            && self.recv_ranges[idx].1 + 1 >= self.recv_ranges[idx + 1].0
        {
            self.recv_ranges[idx].1 = self.recv_ranges[idx].1.max(self.recv_ranges[idx + 1].1);
            self.recv_ranges.remove_shift(idx + 1);
        }
        // Forget old gaps together with old ACK ranges. Never process a replay
        // just because we stopped advertising its range (RFC 9000 §13.2.3).
        if self.recv_ranges.len() > 256 {
            let (_, end) = self.recv_ranges.remove_shift(0);
            self.recv_floor = end + 1;
        }
        self.last_recv_reordered = self.largest_recv_pn.is_some_and(|prev| pn != prev + 1);
        if self.largest_recv_pn.is_none_or(|prev| pn > prev) {
            self.largest_recv_pn = Some(pn);
            self.largest_recv_time = now;
        }
        true
    }

    fn last_ack_eliciting_sent(&self) -> Option<Duration> {
        self.sent.values().rev().find(|p| p.ack_eliciting).map(|p| p.time_sent)
    }
}

struct CryptoSend<'a> {
    buf: Vec<u8, SharedAlloc<'a>>,
    next_send: usize,
    retransmit: VecDeque<(usize, usize), SharedAlloc<'a>>,
}

impl<'a> CryptoSend<'a> {
    fn new(alloc: SharedAlloc<'a>) -> Self {
        Self {
            buf: Vec::new_in(alloc),
            next_send: 0,
            retransmit: VecDeque::new_in(alloc),
        }
    }

    fn push(&mut self, bytes: &[u8]) {
        self.buf.extend_from_slice(bytes);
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
                let _ = self.retransmit.pop_front();
                continue;
            }
            let take_end = start.saturating_add(max_len).min(clamped_end);
            if take_end < clamped_end {
                self.retransmit[0] = (take_end, clamped_end);
            } else {
                let _ = self.retransmit.pop_front();
            }
            return Some((start, take_end - start));
        }
        if self.next_send < self.buf.len() {
            let start = self.next_send;
            let take = (self.buf.len() - start).min(max_len);
            self.next_send += take;
            return Some((start, take));
        }
        None
    }

    fn queue_retransmit(&mut self, offset: usize, len: usize) {
        if len > 0 {
            self.retransmit.push_back((offset, offset.saturating_add(len)));
        }
    }
}

struct CryptoRecv<'a> {
    next_offset: u64,
    buffered_bytes: usize,
    chunks: BTreeMap<u64, Vec<u8, SharedAlloc<'a>>, SharedAlloc<'a>>,
    alloc: SharedAlloc<'a>,
}

impl<'a> CryptoRecv<'a> {
    fn new(alloc: SharedAlloc<'a>) -> Self {
        Self { next_offset: 0, buffered_bytes: 0, chunks: BTreeMap::new_in(alloc), alloc }
    }

    fn insert(&mut self, offset: u64, data: &[u8], past_level: bool) -> Result<(), TransportErrorCode> {
        let end = offset
            .checked_add(data.len() as u64)
            .filter(|&end| end <= crate::varint::VARINT_MAX)
            .ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?;
        if data.is_empty() || end <= self.next_offset {
            return Ok(());
        }
        // RFC 9001 §4.1.3 permits retransmissions, but no extension of a
        // completed CRYPTO stream, even if there is a gap before these bytes.
        if past_level {
            return Err(TransportErrorCode::PROTOCOL_VIOLATION);
        }
        // Reject far-future gaps beyond the bounded CRYPTO buffer window.
        if end.saturating_sub(self.next_offset) > MAX_CRYPTO_BUFFER_BYTES as u64 {
            return Err(TransportErrorCode::CRYPTO_BUFFER_EXCEEDED);
        }
        let (eff_off, eff_data) = if offset < self.next_offset {
            let skip = (self.next_offset - offset) as usize;
            (self.next_offset, &data[skip..])
        } else {
            (offset, data)
        };
        insert_disjoint_chunk(
            &mut self.chunks,
            &mut self.buffered_bytes,
            MAX_CRYPTO_BUFFER_BYTES,
            TransportErrorCode::CRYPTO_BUFFER_EXCEEDED,
            eff_off,
            eff_data,
            self.alloc,
        )
    }

    fn drain_contiguous(&mut self, out: &mut Vec<u8, SharedAlloc<'a>>) {
        while let Some((&off, _)) = self.chunks.first_key_value() {
            if off > self.next_offset {
                break;
            }
            let Some((_, chunk)) = self.chunks.pop_first() else { break };
            self.buffered_bytes = self.buffered_bytes.saturating_sub(chunk.len());
            let end = off.saturating_add(chunk.len() as u64);
            if end <= self.next_offset {
                continue;
            }
            let skip = (self.next_offset - off) as usize;
            out.extend_from_slice(&chunk[skip..]);
            self.next_offset = end;
        }
    }
}

/// Insert `[offset, offset + data.len())` into `chunks` as strictly disjoint non-overlapping slices,
/// preventing overlapping retransmits from duplicating buffered memory.
fn insert_disjoint_chunk<'a>(
    chunks: &mut BTreeMap<u64, Vec<u8, SharedAlloc<'a>>, SharedAlloc<'a>>,
    buffered_bytes: &mut usize,
    max_bytes: usize,
    limit_error: TransportErrorCode,
    offset: u64,
    data: &[u8],
    alloc: SharedAlloc<'a>,
) -> Result<(), TransportErrorCode> {
    let mut cur = offset;
    let total_end = offset + data.len() as u64; // Both callers checked the original end.
    let mut to_add: Vec<(u64, usize, usize), SharedAlloc<'a>> = Vec::new_in(alloc);

    // Only the immediate predecessor can extend into the new interval.
    let first = chunks.range(..offset).next_back().map_or(offset, |(&off, _)| off);
    for (&ex_off, ex_buf) in chunks.range(first..total_end) {
        let ex_end = ex_off.saturating_add(ex_buf.len() as u64);
        if ex_end <= cur {
            continue;
        }
        let overlap = ex_off.max(cur);
        let len = (ex_end.min(total_end) - overlap) as usize;
        let old = (overlap - ex_off) as usize;
        let new = (overlap - offset) as usize;
        if ex_buf[old..old + len] != data[new..new + len] {
            return Err(TransportErrorCode::PROTOCOL_VIOLATION);
        }
        if ex_off > cur {
            let seg_start = (cur - offset) as usize;
            let seg_end = (ex_off - offset) as usize;
            to_add.push((cur, seg_start, seg_end));
        }
        cur = ex_end.max(cur);
        if cur >= total_end {
            break;
        }
    }
    if cur < total_end {
        let seg_start = (cur - offset) as usize;
        to_add.push((cur, seg_start, data.len()));
    }

    let added_bytes: usize = to_add.iter().map(|&(_, s, e)| e - s).sum();
    // Bound metadata separately so sparse single-byte frames cannot exhaust memory.
    if added_bytes > max_bytes.saturating_sub(*buffered_bytes)
        || to_add.len() > 65_536usize.saturating_sub(chunks.len())
    {
        return Err(limit_error);
    }
    for (seg_off, seg_start, seg_end) in to_add {
        chunks.insert(seg_off, Vec::from_slice_in(&data[seg_start..seg_end], alloc));
    }
    *buffered_bytes += added_bytes;
    Ok(())
}

struct SendStreamState<'a> {
    buf: Vec<u8, SharedAlloc<'a>>,
    /// Index and stream offset of the first byte still awaiting acknowledgment.
    buf_head: usize,
    buf_base: u64,
    /// Total bytes written by the application.
    write_end: u64,
    /// Next unsent byte offset.
    next_send: u64,
    /// Lost byte ranges `[start, end)` to retransmit ahead of fresh data.
    retransmit: VecDeque<(u64, u64), SharedAlloc<'a>>,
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

impl<'a> SendStreamState<'a> {
    fn new(max_stream_data: u64, alloc: SharedAlloc<'a>) -> Self {
        Self {
            buf: Vec::new_in(alloc),
            buf_head: 0,
            buf_base: 0,
            write_end: 0,
            next_send: 0,
            retransmit: VecDeque::new_in(alloc),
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
                let _ = self.retransmit.pop_front();
                continue;
            }
            let take = ((eff_end - eff_start) as usize).min(max_len);
            if take == 0 {
                return None;
            }
            let new_start = eff_start + take as u64;
            if new_start < eff_end {
                self.retransmit[0] = (new_start, eff_end);
            } else {
                let _ = self.retransmit.pop_front();
            }
            let fin = self.fin_retransmit && new_start == self.write_end;
            if fin {
                self.fin_retransmit = false;
            }
            let buf_idx = self.buf_head + (eff_start - self.buf_base) as usize;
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
            let allowed = fresh_avail.min(stream_credit).min(conn_credit).min(max_len as u64);
            if allowed == 0 {
                return None;
            }
            let offset = self.next_send;
            let len = allowed as usize;
            self.next_send += allowed;
            let fin = self.fin_queued && !self.fin_sent && self.next_send == self.write_end;
            if fin {
                self.fin_sent = true;
            }
            let buf_idx = self.buf_head + (offset - self.buf_base) as usize;
            return Some((offset, buf_idx, len, fin, allowed));
        }

        // 4. Bare FIN once all bytes have been sent.
        if self.fin_queued && !self.fin_sent && self.next_send == self.write_end {
            self.fin_sent = true;
            return Some((self.write_end, self.buf.len(), 0, true, 0));
        }

        None
    }

    fn queue_lost(&mut self, offset: u64, len: usize, fin: bool) {
        if self.reset_code.is_some() || self.stopped_code.is_some() {
            return;
        }
        if len > 0 {
            let end = offset.saturating_add(len as u64);
            if end > self.buf_base {
                self.retransmit.push_back((offset.max(self.buf_base), end));
            }
        }
        if fin && !self.fin_acked {
            self.fin_retransmit = true;
        }
    }

    /// Mark `(offset, len, fin)` acknowledged. Returns `(emit_finished, became_writable)`.
    fn on_acked(&mut self, offset: u64, len: usize, fin: bool) -> (bool, bool) {
        if self.reset_code.is_some() || self.stopped_code.is_some() {
            return (false, false);
        }
        let prev_base = self.buf_base;
        if len > 0 {
            let mut start = offset;
            let mut end = offset + len as u64;
            if let Some((&left, &right)) = self.acked.range(..start).next_back() {
                if right >= start {
                    start = left;
                }
            }
            while let Some((&left, &right)) = self.acked.range(start..=end).next() {
                end = end.max(right);
                let _ = self.acked.remove(&left);
            }
            self.acked.insert(start, end);
            if start == 0 && end > self.buf_base {
                self.buf_head += (end - self.buf_base) as usize;
                self.buf_base = end;
                // Compact only when each copied byte can be charged to one ACKed byte.
                if self.buf_head >= self.buf.len() - self.buf_head {
                    self.buf.drain(..self.buf_head);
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
        (emit_finished, became_writable)
    }
}

struct RecvStreamState<'a> {
    read_offset: u64,
    highest_recv: u64,
    buffered_bytes: usize,
    chunks: BTreeMap<u64, Vec<u8, SharedAlloc<'a>>, SharedAlloc<'a>>,
    final_size: Option<u64>,
    reset_code: Option<VarInt>,
    stopped_code: Option<VarInt>,
    max_stream_data: u64,
    window: u64,
    fin_delivered: bool,
    stream_credit_granted: bool,
    alloc: SharedAlloc<'a>,
}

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
            alloc,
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
    ) -> Result<(u64, bool), TransportErrorCode> {
        let end = offset.checked_add(data.len() as u64)
            .filter(|&end| end <= crate::varint::VARINT_MAX)
            .ok_or(TransportErrorCode::FRAME_ENCODING_ERROR)?;
        let delta = end.saturating_sub(self.highest_recv);
        if end > self.max_stream_data || delta > conn_credit {
            return Err(TransportErrorCode::FLOW_CONTROL_ERROR);
        }
        if let Some(fs) = self.final_size {
            if end > fs || (fin && end != fs) {
                return Err(TransportErrorCode::FINAL_SIZE_ERROR);
            }
        } else if fin && end < self.highest_recv {
            return Err(TransportErrorCode::FINAL_SIZE_ERROR);
        }
        let was_readable = self.has_readable();
        if self.stopped_code.is_none()
            && self.reset_code.is_none()
            && !data.is_empty()
            && end > self.read_offset
        {
            let (eff_off, eff_data) = if offset < self.read_offset {
                let skip = (self.read_offset - offset) as usize;
                (self.read_offset, &data[skip..])
            } else {
                (offset, data)
            };
            // Store strictly disjoint intervals bounded by this stream's flow-control window.
            let cap = usize::try_from(self.max_stream_data.saturating_sub(self.read_offset))
                .unwrap_or(usize::MAX);
            insert_disjoint_chunk(
                &mut self.chunks,
                &mut self.buffered_bytes,
                cap,
                TransportErrorCode::INTERNAL_ERROR,
                eff_off,
                eff_data,
                self.alloc,
            )?;
        }
        if fin {
            self.final_size = Some(end);
        }
        self.highest_recv = self.highest_recv.max(end);
        Ok((delta, !was_readable && self.has_readable()))
    }

    fn next_chunk(&mut self, max_len: usize) -> Result<Option<Vec<u8, SharedAlloc<'a>>>, ReadError> {
        if let Some(code) = self.reset_code {
            return Err(ReadError::Reset(code));
        }
        if self.stopped_code.is_some() {
            return Ok(None);
        }
        if let Some((&off, first)) = self.chunks.first_key_value() {
            if off > self.read_offset {
                return Err(ReadError::Blocked);
            }
            if max_len == 0 {
                return Err(ReadError::Blocked);
            }
            let skip = (self.read_offset - off) as usize;
            // Keep a partial chunk in place. Small reads copy only the bytes returned.
            if max_len < first.len() - skip {
                let bytes = Vec::from_slice_in(&first[skip..skip + max_len], self.alloc);
                self.buffered_bytes -= max_len;
                self.read_offset += max_len as u64;
                return Ok(Some(bytes));
            }
            let (_, mut chunk) = self.chunks.pop_first().ok_or(ReadError::Blocked)?;
            if skip > 0 {
                chunk.drain(..skip);
            }
            self.buffered_bytes -= chunk.len();
            self.read_offset += chunk.len() as u64;
            return Ok(Some(chunk));
        }
        if self.final_size == Some(self.read_offset) {
            self.fin_delivered = true;
            return Ok(None);
        }
        Err(ReadError::Blocked)
    }

    /// If receive window is half-consumed, compute a new `MAX_STREAM_DATA` limit.
    fn maybe_replenish_window(&mut self) -> Option<u64> {
        if self.final_size.is_some() || self.reset_code.is_some() || self.stopped_code.is_some() {
            return None;
        }
        let target = self.read_offset.saturating_add(self.window).min(crate::varint::VARINT_MAX);
        if target.saturating_sub(self.max_stream_data) >= (self.window / 2).max(1) {
            self.max_stream_data = target;
            Some(target)
        } else {
            None
        }
    }
}

enum TlsRole<'a> {
    Client {
        tls: Box<QuicTlsClient, SharedAlloc<'a>>,
        verifier: Arc<dyn CertVerifier + Send + Sync, SharedAlloc<'a>>,
    },
    Server {
        tls: Box<QuicTlsServer, SharedAlloc<'a>>,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum CloseCode {
    Application(VarInt),
    Transport(TransportErrorCode),
}

impl CloseCode {
    fn encode<A: core::alloc::Allocator>(
        self,
        space: PnSpaceId,
        reason: &[u8],
        frame_limit: usize,
        out: &mut Vec<u8, A>,
    ) {
        match self {
            Self::Application(code) if space == PnSpaceId::AppData => {
                put_connection_close_app(out, code, reason);
            }
            // RFC 9000 §10.2.3: never expose application details at lower levels.
            Self::Application(_) => {
                put_connection_close_transport(out, TransportErrorCode::APPLICATION_ERROR, &[]);
            }
            Self::Transport(code) => {
                // A large Retry token may leave little room for an Initial.
                // Drop the entire reason to avoid splitting a UTF-8 code point.
                let reason = if reason.len() + 12 > frame_limit { &[][..] } else { reason };
                put_connection_close_transport(out, code, reason);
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
    token: Vec<u8, SharedAlloc<'a>>,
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
        self.current_floor = largest.map_or(0, |n| n + 1);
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
        if pn < self.previous_floor || self.current_min.is_none_or(|n| pn >= n) {
            return false;
        }
        self.current_floor = self.current_floor.max(pn + 1);
        true
    }
}

#[cfg(test)]
mod epoch_tests {
    use super::{CloseCode, CryptoRecv, PhaseBounds, PnSpaceId, TransportErrorCode, VarInt, Vec};

    #[test]
    fn application_close_details_only_appear_in_one_rtt() {
        let mut payload = Vec::new_in(blaze_own::testing::heap().shared());
        let code = CloseCode::Application(VarInt::from_u32(42));
        for space in [PnSpaceId::Initial, PnSpaceId::Handshake] {
            code.encode(space, b"bye", 20, &mut payload);
            assert_eq!(payload.as_slice(), &[0x1c, 0x0c, 0, 0]);
            payload.clear();
        }
        code.encode(PnSpaceId::AppData, b"bye", 20, &mut payload);
        assert_eq!(payload.as_slice(), b"\x1d\x2a\x03bye");
    }

    #[test]
    fn past_crypto_level_only_permits_retransmission() {
        let alloc = blaze_own::testing::heap().shared();
        let mut recv = CryptoRecv::new(alloc);
        recv.insert(0, b"hello", false).unwrap();
        let mut bytes = Vec::new_in(alloc);
        recv.drain_contiguous(&mut bytes);
        recv.insert(2, b"llo", true).unwrap();
        assert_eq!(recv.insert(4, b"o!", true), Err(TransportErrorCode::PROTOCOL_VIOLATION));
        assert_eq!(recv.insert(77, b"x", true), Err(TransportErrorCode::PROTOCOL_VIOLATION));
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
    next_accept_bidi: u64,
    next_accept_uni: u64,
    pending_controls: VecDeque<RetransmitControl, SharedAlloc<'a>>,
    pending_path_responses: VecDeque<[u8; 8], SharedAlloc<'a>>,

    // RFC 9221 unreliable datagrams.
    send_datagrams: VecDeque<Vec<u8, SharedAlloc<'a>>, SharedAlloc<'a>>,
    recv_datagrams: VecDeque<Vec<u8, SharedAlloc<'a>>, SharedAlloc<'a>>,
    recv_datagram_bytes: usize,

    // Buffered 0-RTT packets received by server before ClientHello / replay check completed.
    buffered_0rtt: Vec<Vec<u8, SharedAlloc<'a>>, SharedAlloc<'a>>,

    // Outbound events.
    events: VecDeque<Event<'a>, SharedAlloc<'a>>,
    endpoint_events: VecDeque<EndpointEvent, SharedAlloc<'a>>,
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
        let sni = ServerName::try_from_str(server_name).map_err(|_| ConnectError::InvalidServerName)?;
        let local_tp = TransportParams::from_config(
            &open.config.transport,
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
            &tp_buf[..tp_len],
            ticket,
            ClientEntropy::from_seed(open.seed),
            open.now_unix_secs,
        )
        .map_err(ConnectError::Tls)?;

        let has_0rtt = tls.has_0rtt();
        let remembered_tp = tls
            .peer_transport_params()
            .map(TransportParams::decode_remembered)
            .transpose()
            .map_err(|_| ConnectError::Tls(TlsError::Handshake(
                blaze_tls::HandshakeError::MalformedMessage("cached QUIC parameters"),
            )))?;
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
                local_transport: open.config.transport,
                peer_params,
                remembered_0rtt_params: if has_0rtt { remembered_tp } else { None },
                tls: TlsRole::Client { tls: Box::new_in(tls, alloc), verifier: open.config.verifier },
                initial_keys,
                has_0rtt,
            },
            alloc,
        );
        conn.apply_tls_output(&mut init_out, open.now);
        Ok(conn)
    }

    pub(crate) fn new_server(
        open: ServerOpen,
        config: &ServerConfig,
        alloc: SharedAlloc<'a>,
    ) -> Result<Self, TlsError> {
        let local_tp = TransportParams::from_config(
            &config.transport,
            open.local_cid,
            Some(open.orig_dcid),
            open.max_udp_payload,
        );
        let mut tp_buf = [0u8; MAX_QUIC_TRANSPORT_PARAMS_LEN];
        let tp_len = local_tp.encode(&mut tp_buf).ok_or(TlsError::BufferFull)?;

        let tls = QuicTlsServer::new(
            &config.tls,
            &tp_buf[..tp_len],
            ServerEntropy::from_seed(open.seed),
            open.now_unix_secs,
        )?;
        let initial_keys = derive_initial_keys(open.orig_dcid.as_bytes(), false);
        Ok(Self::new_common(
            CommonOpen {
                side: Side::Server,
                now: open.now,
                remote: open.remote,
                local_cid: open.local_cid,
                orig_dcid: open.orig_dcid,
                remote_cid: open.remote_cid,
                max_udp_payload: open.max_udp_payload,
                local_transport: config.transport,
                peer_params: TransportParams::default(),
                remembered_0rtt_params: None,
                tls: TlsRole::Server { tls: Box::new_in(tls, alloc) },
                initial_keys,
                has_0rtt: false,
            },
            alloc,
        ))
    }

    fn new_common(open: CommonOpen<'a>, alloc: SharedAlloc<'a>) -> Self {
        let max_local_bidi = open.peer_params.initial_max_streams_bidi;
        let max_local_uni = open.peer_params.initial_max_streams_uni;
        let peer_max_data = open.peer_params.initial_max_data;
        Self {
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
            cwnd: (10 * open.max_udp_payload).min(14_720),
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
            next_accept_bidi: 0,
            next_accept_uni: 0,
            pending_controls: VecDeque::new_in(alloc),
            pending_path_responses: VecDeque::new_in(alloc),
            send_datagrams: VecDeque::new_in(alloc),
            recv_datagrams: VecDeque::new_in(alloc),
            recv_datagram_bytes: 0,
            buffered_0rtt: Vec::new_in(alloc),
            events: VecDeque::new_in(alloc),
            endpoint_events: VecDeque::new_in(alloc),
        }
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
        self.materialize_peer_stream(id);
        SendStream { conn: self, id }
    }

    pub fn recv_stream(&mut self, id: StreamId) -> RecvStream<'_, 'a> {
        self.materialize_peer_stream(id);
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

    fn close_transport(&mut self, now: Duration, code: TransportErrorCode, reason: &[u8]) {
        if !matches!(self.close_state, CloseState::Open) {
            return;
        }
        let drain_dur = self.pto_duration(true).saturating_mul(3);
        let close_reason = CloseReason::from_bytes(reason);
        self.close_reason = close_reason.clone();
        self.close_state = CloseState::Closing {
            code: CloseCode::Transport(code),
            deadline: now.saturating_add(drain_dur),
            next: Some(PnSpaceId::Initial),
            rx_count: 0,
        };
        self.emit_lost(ConnectionError::TransportError(TransportError {
            code,
            reason: close_reason,
        }));
    }

    fn emit_lost(&mut self, reason: ConnectionError) {
        if !self.lost_emitted {
            self.lost_emitted = true;
            self.events.push_back(Event::ConnectionLost { reason });
        }
    }

    /// Discard encryption keys and atomically clear all recovery state & in-flight bytes for `space_idx`.
    fn discard_space(&mut self, space_idx: usize) {
        match space_idx {
            0 => self.initial_keys = None,
            1 => self.handshake_keys = None,
            _ => {}
        }
        let sp = &mut self.spaces[space_idx];
        for pkt in sp.sent.values() {
            if pkt.in_flight {
                self.bytes_in_flight = self.bytes_in_flight.saturating_sub(pkt.size);
            }
        }
        sp.sent.clear();
        sp.loss_time = None;
        sp.ack_due = None;
        sp.ack_needed = false;
        sp.ping_needed = false;
        self.pto_count = 0;
        self.pto_probes_remaining = 0;
        self.crypto_send[space_idx].retransmit.clear();
        self.crypto_send[space_idx].next_send = self.crypto_send[space_idx].buf.len();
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
            while shift >= 31 && base != Duration::MAX {
                base = base.saturating_mul(1u32 << 31);
                shift -= 31;
            }
            base.saturating_mul(1u32 << shift.min(31))
        };
        // RFC 9002 §6.2.2: a client may need to open the server's
        // amplification window even after all Initial packets were ACKed.
        if self.side == Side::Client && !self.handshake_confirmed
            && self.spaces[1].largest_acked.is_none()
            && self.spaces[0].last_ack_eliciting_sent().is_none()
            && self.spaces[1].last_ack_eliciting_sent().is_none()
        {
            let idx = if self.handshake_keys.is_some() { 1 } else { 0 };
            return self.last_activity.max(self.last_send).checked_add(probe_delay(false))
                .map(|due| (idx, due));
        }
        let mut best: Option<(usize, Duration)> = None;
        for space_idx in 0..3 {
            let active = match space_idx {
                0 => self.initial_keys.is_some(),
                1 => self.handshake_keys.is_some(),
                _ => self.handshake_confirmed,
            };
            if !active {
                continue;
            }
            if let Some(t) = self.spaces[space_idx].last_ack_eliciting_sent() {
                let include_delay = space_idx == PnSpaceId::AppData as usize && self.handshake_confirmed;
                if let Some(due) = t.checked_add(probe_delay(include_delay)) {
                    if best.is_none_or(|(_, cur)| due < cur) {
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
        if self.connected && !self.spaces[PnSpaceId::AppData as usize].ping_needed {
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
                    self.endpoint_events.push_back(EndpointEvent::Drained);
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
            self.endpoint_events.push_back(EndpointEvent::Drained);
            return;
        }

        // 2. Time-based loss detection per space.
        for space_idx in 0..3 {
            if self.spaces[space_idx].loss_time.is_some_and(|t| now >= t) {
                self.detect_losses(space_idx, now);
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
            self.pto_count = self.pto_count.saturating_add(1);
            self.pto_probes_remaining = 1;
            self.queue_pto_probe_data(pto_space);
            self.spaces[pto_space].ping_needed = true;
        }

        // 5. Keep-alive PING.
        if self.connected
            && self.local_transport.keep_alive_interval.is_some_and(|ka| now.saturating_sub(self.last_send) >= ka)
        {
            self.spaces[PnSpaceId::AppData as usize].ping_needed = true;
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
                    self.endpoint_events.push_back(EndpointEvent::CheckTicketNonce(nonce));
                }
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
        let overhead = 7 + self.local_cid.len() + crate::MAX_CID_LEN
            + 2 + token_len + 2 + 4 + blaze_tls::AEAD_TAG_LEN;
        crate::DEFAULT_MAX_UDP_PAYLOAD.saturating_sub(overhead).min(MAX_FRAME_PAYLOAD)
    }

    // RFC 9000 §17.2.5. The envelope parser already checked version, destination
    // CID length, and the presence of a nonempty token followed by a full tag.
    fn handle_retry(&mut self, now: Duration, scid: ConnectionId, packet: &[u8], token_start: usize) {
        if self.side != Side::Client || self.retry.is_some() || self.has_authenticated_pkt
            || self.spaces[0].next_pn == 0 || scid == self.orig_dcid
        {
            return;
        }
        let (body, tag) = packet.split_at(packet.len() - blaze_tls::AEAD_TAG_LEN);
        let token = &body[token_start..];
        // One ACK range needs at most 19 bytes, plus a possible probe PING.
        if self.initial_frame_limit(token.len()) < 20
            || !blaze_tls::verify_quic_retry_integrity_tag(self.orig_dcid.as_bytes(), body, tag)
        {
            return;
        }

        self.retry = Some(AcceptedRetry {
            source_connection_id: scid,
            token: Vec::from_slice_in(token, self.alloc),
        });
        // Only the server's first Initial locks its SCID, which can differ from Retry.
        self.remote_cid = scid;
        self.discard_space(PnSpaceId::Initial as usize);
        self.initial_keys = Some(derive_initial_keys(scid.as_bytes(), true));
        self.crypto_send[0].next_send = 0;

        // RFC 9002 §6.3. Forget outstanding sends without congestion loss.
        // Reuse the exact ClientHello and 0-RTT keys, never packet numbers.
        let app = &mut self.spaces[PnSpaceId::AppData as usize];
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
        if remote != self.remote || datagram.len() > 65_527 {
            // Ignore packets from unexpected peer addresses (migration not active).
            return None;
        }
        if let CloseState::Closing { ref mut next, ref mut rx_count, .. } = self.close_state {
            if matches!(inspect_packet(datagram, self.local_cid.len()), Ok(PacketHeader::Long {
                version: QUIC_VERSION_1, ty: LongPacketType::Retry, ..
            })) {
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
        let mut consumed_nonce: Option<[u8; 8]> = None;
        let mut offset = 0usize;
        while offset < datagram.len() {
            let slice = &datagram[offset..];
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
            if let PacketHeader::Long {
                version: QUIC_VERSION_1, ty: LongPacketType::Retry, scid, pn_offset, ..
            } = hdr {
                // Retry has no length field and occupies a datagram by itself.
                if offset == 0 {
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
                        self.bytes_received_before_validation.saturating_add(datagram.len());
                }
            }
            let mut pkt_buf = Vec::from_slice_in(&slice[..pkt_end], self.alloc);
            offset += pkt_end;

            match hdr {
                PacketHeader::Long { ty, version, scid, pn_offset, .. } => {
                    if version == 0 {
                        // Version Negotiation packet (RFC 9000 §17.2.1): ignore once any packet authenticated.
                        if self.side == Side::Client
                            && !self.has_authenticated_pkt
                            && self.retry.is_none()
                            && scid == self.orig_dcid
                            && !slice[pn_offset..].chunks_exact(4)
                                .any(|v| v == QUIC_VERSION_1.to_be_bytes())
                        {
                            self.close_state = CloseState::Drained;
                            self.emit_lost(ConnectionError::VersionMismatch);
                            self.endpoint_events.push_back(EndpointEvent::Drained);
                        }
                        break;
                    }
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
                                && !matches!(crate::wire::initial_token(&pkt_buf), Ok([]))
                            {
                                continue;
                            }
                            let Some(keys) = self.initial_keys.as_ref() else { continue };
                            let largest = self.spaces[PnSpaceId::Initial as usize].largest_recv_pn;
                            let opened = match unprotect_and_open(
                                &mut pkt_buf,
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
                                Err(OpenPacketError::DecryptFailed) => continue,
                            };
                            if !self.spaces[PnSpaceId::Initial as usize].record_recv(opened.pn, now) {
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
                                &pkt_buf[opened.payload_start..opened.payload_end],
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
                                    TlsRole::Server { tls } => !tls.is_client_hello_processed(),
                                    TlsRole::Client { .. } => false,
                                };
                                if (ch_still_pending || self.pending_replay_check)
                                    && self.buffered_0rtt.len() < MAX_BUFFERED_0RTT
                                {
                                    self.buffered_0rtt.push(pkt_buf);
                                }
                                continue;
                            }
                            self.process_one_0rtt_packet(now, pn_offset, &mut pkt_buf);
                        }
                        LongPacketType::Handshake => {
                            let Some(keys) = self.handshake_keys.as_ref() else { continue };
                            let largest = self.spaces[PnSpaceId::Handshake as usize].largest_recv_pn;
                            let opened = match unprotect_and_open(
                                &mut pkt_buf,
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
                                Err(OpenPacketError::DecryptFailed) => continue,
                            };
                            if !self.spaces[PnSpaceId::Handshake as usize].record_recv(opened.pn, now) {
                                continue;
                            }
                            self.has_authenticated_pkt = true;
                            // RFC 9001 §4.9.1 & RFC 9000 §8.1: processing a Handshake packet validates address & drops Initial keys.
                            if self.side == Side::Server {
                                self.addr_validated = true;
                                if self.initial_keys.is_some() {
                                    self.discard_space(PnSpaceId::Initial as usize);
                                }
                            }
                            self.last_activity = now;
                            self.sent_since_last_recv = false;
                            self.process_frames(
                                PnSpaceId::Handshake,
                                QuicEncryptionLevel::Handshake,
                                now,
                                &pkt_buf[opened.payload_start..opened.payload_end],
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
                    let largest = self.spaces[PnSpaceId::AppData as usize].largest_recv_pn;
                    let opened = match unprotect_and_open(
                        &mut pkt_buf,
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
                        Err(OpenPacketError::DecryptFailed) => {
                            // Reordering across a key update is legal for three PTOs.
                            let mut previous = None;
                            if let Some((old, expiry)) = self.previous_remote_keys.as_ref() {
                                if now < *expiry {
                                    pkt_buf.as_mut_slice().copy_from_slice(&slice[..pkt_end]);
                                    match unprotect_and_open(&mut pkt_buf, pn_offset, false, largest, old) {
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
                                        Err(OpenPacketError::DecryptFailed) => {}
                                    }
                                }
                            }
                            if let Some(o) = previous {
                                o
                            } else {
                                let Some(next) = self.next_one_rtt_keys.as_ref() else { continue };
                                pkt_buf.as_mut_slice().copy_from_slice(&slice[..pkt_end]);
                                let o = match unprotect_and_open(
                                    &mut pkt_buf, pn_offset, false, largest, &next.remote,
                                ) {
                                    Ok(o) => o,
                                    Err(OpenPacketError::DecryptFailed) => continue,
                                    Err(OpenPacketError::ProtocolViolation) => {
                                        self.close_transport(now, TransportErrorCode::PROTOCOL_VIOLATION,
                                            b"invalid next-phase header");
                                        break;
                                    }
                                };
                                // A server can initiate before HANDSHAKE_DONE reaches the client.
                                if o.key_phase == self.one_rtt_key_phase
                                    || largest.is_some_and(|pn| o.pn <= pn)
                                {
                                    self.close_transport(now, TransportErrorCode(0x0e),
                                        b"invalid key update");
                                    break;
                                }
                                let expiry = now.saturating_add(self.pto_duration(true).saturating_mul(3));
                                match &mut self.tls {
                                    TlsRole::Client { tls, .. } => tls.commit_one_rtt_key_update(),
                                    TlsRole::Server { tls } => tls.commit_one_rtt_key_update(),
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
                    // RFC 9001 §4.9.3: client Finished can overtake early data.
                    // Retire the server's read keys only after authenticating 1-RTT.
                    if self.side == Side::Server {
                        self.zero_rtt_keys = None;
                    }
                    if !self.spaces[PnSpaceId::AppData as usize].record_recv(opened.pn, now) {
                        continue;
                    }
                    self.has_authenticated_pkt = true;
                    self.last_activity = now;
                    self.sent_since_last_recv = false;
                    self.process_frames(
                        PnSpaceId::AppData,
                        QuicEncryptionLevel::OneRtt,
                        now,
                        &pkt_buf[opened.payload_start..opened.payload_end],
                        is_ticket_replayed,
                    );
                }
            }
            if !matches!(self.close_state, CloseState::Open) {
                break;
            }
        }
        consumed_nonce
    }

    fn replay_buffered_0rtt(&mut self, now: Duration) {
        if self.side != Side::Server || self.buffered_0rtt.is_empty() {
            return;
        }
        let buffered = core::mem::replace(&mut self.buffered_0rtt, Vec::new_in(self.alloc));
        if self.zero_rtt_keys.is_some() && !self.pending_replay_check {
            for mut pkt in buffered {
                if !matches!(self.close_state, CloseState::Open) {
                    break;
                }
                if let Ok(PacketHeader::Long { pn_offset, .. }) =
                    inspect_packet(&pkt, self.local_cid.len())
                {
                    self.process_one_0rtt_packet(now, pn_offset, &mut pkt);
                }
            }
        }
    }

    fn process_one_0rtt_packet(&mut self, now: Duration, pn_offset: usize, pkt_buf: &mut [u8]) {
        let Some(keys) = self.zero_rtt_keys.as_ref() else { return };
        let largest = self.spaces[PnSpaceId::AppData as usize].largest_recv_pn;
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
            Err(OpenPacketError::DecryptFailed) => return,
        };
        if !self.spaces[PnSpaceId::AppData as usize].record_recv(opened.pn, now) {
            return;
        }
        // 0-RTT and 1-RTT share packet numbers, even across client Finished.
        self.phase_bounds.current_floor = self.phase_bounds.current_floor.max(opened.pn + 1);
        self.has_authenticated_pkt = true;
        self.last_activity = now;
        self.sent_since_last_recv = false;
        self.process_frames(
            PnSpaceId::AppData,
            QuicEncryptionLevel::ZeroRtt,
            now,
            &pkt_buf[opened.payload_start..opened.payload_end],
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
        let mut pos = 0usize;
        let mut ack_eliciting = false;
        let mut crypto_touched = false;
        let mut consumed_nonce = None;

        while pos < payload.len() {
            let (frame, used) = match decode_frame(&payload[pos..], self.alloc) {
                Ok(v) => v,
                Err(code) => {
                    self.close_transport(now, code, b"malformed QUIC frame");
                    return consumed_nonce;
                }
            };
            pos += used;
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
                    if let Err(code) = self.on_ack(space as usize, now, &ack) {
                        self.close_transport(now, code, b"invalid ACK frame");
                        return consumed_nonce;
                    }
                }
                Frame::Crypto { offset, data } => {
                    let (level_idx, past_level) = match level {
                        QuicEncryptionLevel::Initial => (0, self.handshake_keys.is_some() || self.connected),
                        QuicEncryptionLevel::Handshake => (1, self.connected),
                        QuicEncryptionLevel::OneRtt => (2, false),
                        QuicEncryptionLevel::ZeroRtt => unreachable!(),
                    };
                    if let Err(code) = self.crypto_recv[level_idx].insert(offset, data, past_level) {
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
                        if st.has_sendable(u64::MAX) {
                            self.pending_streams.insert(id);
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
                        self.events.push_back(Event::Stream(StreamEvent::Available { dir }));
                    }
                }
                Frame::PathChallenge(token) => {
                    if self.pending_path_responses.len() < 16 {
                        self.pending_path_responses.push_back(token);
                    }
                }
                Frame::HandshakeDone => {
                    if !self.handshake_confirmed {
                        self.handshake_confirmed = true;
                        self.discard_space(PnSpaceId::Handshake as usize);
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
                    if (encoded_len as u64) > local_max {
                        self.close_transport(
                            now,
                            TransportErrorCode::PROTOCOL_VIOLATION,
                            b"DATAGRAM frame exceeds max_datagram_frame_size",
                        );
                        return consumed_nonce;
                    }
                    let charge = data.len() + DATAGRAM_ENTRY_OVERHEAD;
                    if charge <= self.local_transport.datagram_receive_buffer_size
                        .saturating_sub(self.recv_datagram_bytes)
                    {
                        self.recv_datagram_bytes += charge;
                        self.recv_datagrams.push_back(Vec::from_slice_in(data, self.alloc));
                        self.events.push_back(Event::DatagramReceived);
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
        }

        if ack_eliciting {
            let sp = &mut self.spaces[space as usize];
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
        let mut bytes = Vec::new_in(self.alloc);
        self.crypto_recv[level_idx].drain_contiguous(&mut bytes);
        if bytes.is_empty() {
            return None;
        }

        let mut out = Box::new_in(QuicTlsOutput::empty(), self.alloc);
        let res = match &mut self.tls {
            TlsRole::Client { tls, verifier } => {
                tls.handle_crypto_into(level, &bytes, verifier.as_ref(), &mut out)
            }
            TlsRole::Server { tls } => {
                let check = |nonce: &[u8; 8]| is_ticket_replayed.is_some_and(|f| f(nonce));
                tls.handle_crypto_into(level, &bytes, check, &mut out)
            }
        };

        match res {
            Ok(()) => {
                let consumed = out.consumed_ticket_nonce;
                // TLS sees only contiguous bytes. Reject any undelivered tail
                // before publishing keys, tickets, early data or Connected.
                if (out.handshake_keys.is_some() || out.handshake_complete)
                    && self.crypto_recv[level_idx].buffered_bytes != 0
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
                self.apply_tls_output(&mut out, now);
                if self.is_closed() {
                    return None;
                }
                // Only replay or discard buffered 0-RTT packets AFTER ClientHello has been processed
                // and any async replay check has finished!
                let ch_done = match &self.tls {
                    TlsRole::Server { tls } => tls.is_client_hello_processed(),
                    TlsRole::Client { .. } => false,
                };
                if self.side == Side::Server && ch_done && !self.pending_replay_check {
                    self.replay_buffered_0rtt(now);
                }
                consumed
            }
            Err(err) => {
                let code = tls_error_code(err, self.side, level);
                let mut reason_buf = [0u8; MAX_CLOSE_REASON_LEN];
                let reason_len = write_error_summary(&err, &mut reason_buf);
                self.close_transport(
                    now,
                    code,
                    &reason_buf[..reason_len],
                );
                None
            }
        }
    }

    // Derive once per generation, never on a failed decryption. After a
    // rotation, defer the next generation until we ACK this one (§6.2).
    fn prepare_next_phase(&mut self) {
        let Some(keys) = self.one_rtt_keys.as_ref() else { return };
        self.next_one_rtt_keys = match &self.tls {
            TlsRole::Client { tls, .. } => tls.peek_next_one_rtt_keys(keys),
            TlsRole::Server { tls } => tls.peek_next_one_rtt_keys(keys),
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
                    tls.peer_transport_params()
                } else {
                    None
                }
            }
            TlsRole::Server { tls } => tls.peer_transport_params(),
        };
        if peer_tp_raw.is_none() && (out.handshake_complete
            || matches!(&self.tls, TlsRole::Server { tls } if tls.is_client_hello_processed()))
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
                            if stream.has_sendable(u64::MAX) {
                                self.pending_streams.insert(id);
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

        if !out.crypto_initial().is_empty() {
            self.crypto_send[0].push(out.crypto_initial());
        }
        if !out.crypto_handshake().is_empty() {
            self.crypto_send[1].push(out.crypto_handshake());
        }
        if !out.crypto_one_rtt().is_empty() {
            self.crypto_send[2].push(out.crypto_one_rtt());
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
            self.events.push_back(Event::Ticket(Box::new_in(ticket, self.alloc)));
        }

        if out.handshake_complete && !self.connected {
            self.prepare_next_phase();
            self.connected = true;
            self.accepted_0rtt = out.early_data_accepted;

            // RFC 9001 §4.6.2: if client offered 0-RTT and server refused it, roll back ALL 0-RTT state as a unit!
            if self.side == Side::Client && self.has_0rtt && !self.accepted_0rtt {
                let side = self.side;
                self.pending_streams.retain(|id| id.initiator() != side);
                self.send_streams.retain(|id, _| id.initiator() != side);
                self.recv_streams.retain(|id, _| id.initiator() != side);
                self.pending_controls.retain(|c| match c {
                    RetransmitControl::ResetStream { id, .. }
                    | RetransmitControl::StopSending { id, .. }
                    | RetransmitControl::MaxStreamData { id, .. } => id.initiator() != side,
                    RetransmitControl::HandshakeDone
                    | RetransmitControl::MaxData(_)
                    | RetransmitControl::MaxStreams { .. } => true,
                });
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
                self.spaces[PnSpaceId::AppData as usize].sent.retain(|_, p| {
                    if p.is_zero_rtt {
                        if p.in_flight {
                            discarded_bytes = discarded_bytes.saturating_add(p.size);
                        }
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
                self.pending_controls.push_back(RetransmitControl::HandshakeDone);
                self.discard_space(PnSpaceId::Handshake as usize);
            }
            // Reset idle clock on handshake completion and emit Connected!
            self.last_activity = now;
            self.sent_since_last_recv = false;
            self.events.push_back(Event::Connected);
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
    ) -> Result<(), TransportErrorCode> {
        // RFC 9000 §13.1: ACK for a packet number never sent is a PROTOCOL_VIOLATION.
        if ack.largest >= self.spaces[space_idx].next_pn {
            return Err(TransportErrorCode::PROTOCOL_VIOLATION);
        }
        let mut newly_acked_largest: Option<Duration> = None;
        let mut newly_acked_pns = Vec::new_in(self.alloc);

        // The decoder guarantees disjoint ranges. Seek each range once,
        // visiting only tracked packets, even across huge numeric gaps.
        for &(start, end) in ack.ranges.iter() {
            for (&pn, _) in self.spaces[space_idx].sent.range(start..=end) {
                newly_acked_pns.push(pn);
            }
        }
        let prev_largest = self.spaces[space_idx].largest_acked;
        let new_largest = prev_largest.map_or(ack.largest, |prev| prev.max(ack.largest));
        self.spaces[space_idx].largest_acked = Some(new_largest);
        if newly_acked_pns.is_empty() {
            // An untracked ACK-only packet can still advance the loss threshold.
            if prev_largest != Some(new_largest) {
                self.detect_losses(space_idx, now);
            }
            return Ok(());
        }
        if self.side == Side::Server || self.handshake_confirmed || self.spaces[1].largest_acked.is_some() {
            self.pto_count = 0;
        }

        let mut acked_eliciting = false;
        let mut acked_for_cc = 0usize;
        let mut fin_acked_streams = Vec::new_in(self.alloc);
        for pn in newly_acked_pns {
            let pkt = self.spaces[space_idx].sent.remove(&pn).ok_or(TransportErrorCode::INTERNAL_ERROR)?;
            acked_eliciting |= pkt.ack_eliciting;
            if pkt.in_flight {
                self.bytes_in_flight = self.bytes_in_flight.checked_sub(pkt.size)
                    .ok_or(TransportErrorCode::INTERNAL_ERROR)?;
                let in_recovery = self
                    .congestion_recovery_start
                    .is_some_and(|start| pkt.time_sent <= start);
                if !in_recovery {
                    acked_for_cc = acked_for_cc.checked_add(pkt.size)
                        .ok_or(TransportErrorCode::INTERNAL_ERROR)?;
                }
            }
            if pn == ack.largest {
                newly_acked_largest = Some(pkt.time_sent);
            }
            for (sid, off, len, fin) in pkt.stream_chunks {
                if let Some(st) = self.send_streams.get_mut(&sid) {
                    let (emit_fin, became_writable) = st.on_acked(off, len, fin);
                    if emit_fin {
                        self.events.push_back(Event::Stream(StreamEvent::Finished { id: sid }));
                        fin_acked_streams.push(sid);
                    }
                    if became_writable {
                        self.events.push_back(Event::Stream(StreamEvent::Writable { id: sid }));
                    }
                }
            }
        }
        for sid in fin_acked_streams {
            self.maybe_replenish_peer_streams(sid);
        }

        // Update RTT sample (RFC 9002 §5.3).
        if let Some(sent_at) = newly_acked_largest.filter(|_| acked_eliciting) {
            let latest = now.saturating_sub(sent_at);
            self.latest_rtt = latest;
            if !self.has_rtt_sample {
                self.min_rtt = latest;
                self.smoothed_rtt = latest;
                self.rttvar = latest / 2;
                self.has_rtt_sample = true;
            } else {
                self.min_rtt = self.min_rtt.min(latest);
                let ack_delay = if space_idx == PnSpaceId::AppData as usize && self.handshake_confirmed {
                    let ack_delay_us =
                        ack.delay.saturating_mul(1u64 << self.peer_params.ack_delay_exponent.min(20));
                    Duration::from_micros(ack_delay_us).min(self.peer_max_ack_delay())
                } else {
                    Duration::ZERO
                };
                let adjusted = if latest - self.min_rtt >= ack_delay {
                    latest - ack_delay
                } else {
                    latest
                };
                // Move toward the sample by a fraction of the difference.
                // Both estimates remain between the inputs even near Duration::MAX.
                let smooth = |old: Duration, sample: Duration, divisor: u32| {
                    if sample >= old {
                        old + (sample - old) / divisor
                    } else {
                        old - (old - sample) / divisor
                    }
                };
                self.smoothed_rtt = smooth(self.smoothed_rtt, adjusted, 8);
                self.rttvar = smooth(self.rttvar, self.smoothed_rtt.abs_diff(adjusted), 4);
            }
        }

        // Losses in this ACK enter recovery before any congestion window growth.
        let recovery_start = self.congestion_recovery_start;
        self.detect_losses(space_idx, now);
        if acked_for_cc > 0 && self.congestion_recovery_start == recovery_start {
            let increment = if self.cwnd < self.ssthresh {
                acked_for_cc
            } else {
                (self.max_udp_payload.saturating_mul(acked_for_cc) / self.cwnd.max(1)).max(1)
            };
            self.cwnd = self.cwnd.saturating_add(increment).min(4 << 20);
        }
        Ok(())
    }

    fn detect_losses(&mut self, space_idx: usize, now: Duration) {
        let Some(largest_acked) = self.spaces[space_idx].largest_acked else { return };
        let max_rtt = self.latest_rtt.max(self.smoothed_rtt);
        let loss_delay = max_rtt.saturating_add(max_rtt / 8).max(GRANULARITY);

        let mut lost_pns = Vec::new_in(self.alloc);
        let mut next_loss_time: Option<Duration> = None;

        for (&pn, pkt) in self.spaces[space_idx].sent.range(..largest_acked) {
            // Subtract the send timestamp, not the threshold: a packet sent at
            // time zero must not be lost before a full loss delay has passed.
            if now.saturating_sub(pkt.time_sent) >= loss_delay || largest_acked - pn >= PACKET_THRESHOLD {
                lost_pns.push(pn);
            } else if let Some(due) = pkt.time_sent.checked_add(loss_delay) {
                next_loss_time = Some(next_loss_time.map_or(due, |prev| prev.min(due)));
            }
        }
        self.spaces[space_idx].loss_time = next_loss_time;

        if lost_pns.is_empty() {
            return;
        }
        let mut largest_lost_sent_time: Option<Duration> = None;
        for pn in lost_pns {
            let Some(pkt) = self.spaces[space_idx].sent.remove(&pn) else {
                self.close_transport(now, TransportErrorCode::INTERNAL_ERROR, b"lost packet missing");
                return;
            };
            if pkt.in_flight {
                self.bytes_in_flight = self.bytes_in_flight.saturating_sub(pkt.size);
                largest_lost_sent_time =
                    Some(largest_lost_sent_time.map_or(pkt.time_sent, |prev| prev.max(pkt.time_sent)));
            }
            self.requeue_packet_contents(pkt);
        }
        // RFC 9002 §7.3.2: enter NewReno congestion recovery at most once per RTT, only for in-flight loss.
        if largest_lost_sent_time.is_some_and(|lost_at| {
            self.congestion_recovery_start.is_none_or(|start| lost_at > start)
        }) {
            self.congestion_recovery_start = Some(now);
            self.ssthresh = (self.cwnd / 2).max(MIN_CWND).max(self.max_udp_payload.saturating_mul(2));
            self.cwnd = self.ssthresh;
        }
    }

    /// Re-queue frames from the oldest ack-eliciting packet for PTO probing WITHOUT removing it
    /// from `sent` (RFC 9002 §6.2.4: PTO does not declare packets lost!).
    fn queue_pto_probe_data(&mut self, space_idx: usize) {
        let mut crypto_range = None;
        let mut stream_chunks = Vec::new_in(self.alloc);
        let mut controls = Vec::new_in(self.alloc);
        if let Some((_, pkt)) = self.spaces[space_idx].sent.iter().find(|(_, p)| p.ack_eliciting) {
            crypto_range = pkt.crypto_range;
            for &chunk in &pkt.stream_chunks {
                stream_chunks.push(chunk);
            }
            for &ctrl in &pkt.controls {
                controls.push(ctrl);
            }
        }
        if let Some((lvl, off, len)) = crypto_range {
            let idx = match lvl {
                QuicEncryptionLevel::Initial => 0,
                QuicEncryptionLevel::Handshake => 1,
                QuicEncryptionLevel::OneRtt => 2,
                QuicEncryptionLevel::ZeroRtt => return,
            };
            self.crypto_send[idx].queue_retransmit(off, len);
        }
        for (sid, off, len, fin) in stream_chunks {
            if let Some(st) = self.send_streams.get_mut(&sid) {
                st.queue_lost(off, len, fin);
                if st.has_sendable(u64::MAX) {
                    self.pending_streams.insert(sid);
                }
            }
        }
        for ctrl in controls {
            self.pending_controls.push_back(ctrl);
        }
    }

    fn requeue_packet_contents(&mut self, pkt: SentPacket<'a>) {
        if let Some((lvl, off, len)) = pkt.crypto_range {
            let idx = match lvl {
                QuicEncryptionLevel::Initial => 0,
                QuicEncryptionLevel::Handshake => 1,
                QuicEncryptionLevel::OneRtt => 2,
                QuicEncryptionLevel::ZeroRtt => return,
            };
            self.crypto_send[idx].queue_retransmit(off, len);
        }
        for (sid, off, len, fin) in pkt.stream_chunks {
            if let Some(st) = self.send_streams.get_mut(&sid) {
                st.queue_lost(off, len, fin);
                if st.has_sendable(u64::MAX) {
                    self.pending_streams.insert(sid);
                }
            }
        }
        for ctrl in pkt.controls {
            self.pending_controls.push_back(ctrl);
        }
    }

    // -----------------------------------------------------------------------
    // Stream Frame Handlers
    // -----------------------------------------------------------------------

    fn ensure_peer_stream(&mut self, id: StreamId) -> Result<(), TransportErrorCode> {
        let is_peer_initiated = id.initiator() != self.side;
        if !is_peer_initiated {
            if id.dir() == Dir::Uni {
                return Err(TransportErrorCode::STREAM_STATE_ERROR);
            }
            if id.index() >= self.next_local_bidi {
                return Err(TransportErrorCode::STREAM_STATE_ERROR);
            }
            return Ok(());
        }
        let dir = id.dir();
        let idx = id.index();
        let (next_slot, max_slot) = match dir {
            Dir::Bi => (&mut self.next_peer_bidi, self.max_peer_bidi),
            Dir::Uni => (&mut self.next_peer_uni, self.max_peer_uni),
        };
        if idx >= max_slot {
            return Err(TransportErrorCode::STREAM_LIMIT_ERROR);
        }
        if idx >= *next_slot {
            // Lower IDs open implicitly. Keep the interval until a stream is used.
            *next_slot = idx + 1;
            self.events.push_back(Event::Stream(StreamEvent::Opened { dir }));
        }
        self.materialize_peer_stream(id);
        Ok(())
    }

    fn materialize_peer_stream(&mut self, id: StreamId) {
        let opened = match id.dir() {
            Dir::Bi => self.next_peer_bidi,
            Dir::Uni => self.next_peer_uni,
        };
        if id.initiator() == self.side || id.index() >= opened || self.recv_streams.contains_key(&id) {
            return;
        }
        let window = self.local_transport.initial_max_stream_data;
        self.recv_streams.insert(id, RecvStreamState::new(window, self.alloc));
        if id.dir() == Dir::Bi {
            let limit = self.peer_params.initial_max_stream_data_bidi_local;
            self.send_streams.insert(id, SendStreamState::new(limit, self.alloc));
        }
    }

    fn on_stream_frame(
        &mut self,
        id: StreamId,
        offset: u64,
        fin: bool,
        data: &[u8],
    ) -> Result<(), TransportErrorCode> {
        self.ensure_peer_stream(id)?;
        let st = self.recv_streams.get_mut(&id).ok_or(TransportErrorCode::STREAM_STATE_ERROR)?;
        let credit = self.local_max_data.saturating_sub(self.total_recv_data);
        let (delta, readable) = st.insert(offset, data, fin, credit)?;
        self.total_recv_data += delta;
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
            self.events.push_back(Event::Stream(StreamEvent::Readable { id }));
        }
        Ok(())
    }

    fn on_reset_stream(
        &mut self,
        id: StreamId,
        error_code: VarInt,
        final_size: u64,
    ) -> Result<(), TransportErrorCode> {
        self.ensure_peer_stream(id)?;
        let st = self.recv_streams.get_mut(&id).ok_or(TransportErrorCode::STREAM_STATE_ERROR)?;
        let delta = final_size.saturating_sub(st.highest_recv);
        if final_size > st.max_stream_data || delta > self.local_max_data.saturating_sub(self.total_recv_data) {
            return Err(TransportErrorCode::FLOW_CONTROL_ERROR);
        }
        if let Some(prev_fs) = st.final_size {
            if prev_fs != final_size {
                return Err(TransportErrorCode::FINAL_SIZE_ERROR);
            }
        } else if final_size < st.highest_recv {
            return Err(TransportErrorCode::FINAL_SIZE_ERROR);
        } else {
            st.final_size = Some(final_size);
        }
        st.highest_recv = final_size;
        self.total_recv_data += delta;
        if st.reset_code.is_none() && !st.fin_delivered {
            let discarded_credit = final_size.saturating_sub(st.read_offset);
            st.read_offset = final_size;
            st.reset_code = Some(error_code);
            st.chunks.clear();
            st.buffered_bytes = 0;
            if st.stopped_code.is_none() {
                self.events.push_back(Event::Stream(StreamEvent::Readable { id }));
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
    ) -> Result<(), TransportErrorCode> {
        let is_peer_initiated = id.initiator() != self.side;
        if is_peer_initiated {
            if id.dir() == Dir::Uni {
                // Peer cannot send STOP_SENDING for its own unidirectional send stream.
                return Err(TransportErrorCode::STREAM_STATE_ERROR);
            }
            self.ensure_peer_stream(id)?;
        } else {
            let next_local = match id.dir() {
                Dir::Bi => self.next_local_bidi,
                Dir::Uni => self.next_local_uni,
            };
            if id.index() >= next_local {
                return Err(TransportErrorCode::STREAM_STATE_ERROR);
            }
        }
        let st = self.send_streams.get_mut(&id).ok_or(TransportErrorCode::STREAM_STATE_ERROR)?;
        if st.stopped_code.is_none() && st.reset_code.is_none() && !st.finished_emitted {
            st.stopped_code = Some(error_code);
            st.buf.clear();
            st.retransmit.clear();
            self.pending_controls.push_back(RetransmitControl::ResetStream {
                id,
                code: error_code,
                final_size: st.next_send,
            });
            self.events.push_back(Event::Stream(StreamEvent::Stopped { id, error_code }));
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
        *closed += 1;
        let target = closed.saturating_add(init_limit).min(1u64 << 60);
        if target.saturating_sub(*max_slot) >= (init_limit / 2).max(1) {
            *max_slot = target;
            self.pending_controls.push_back(RetransmitControl::MaxStreams { dir, limit: target });
        }
    }

    fn maybe_replenish_conn_window(&mut self, consumed: u64) {
        self.total_consumed_data = self.total_consumed_data.saturating_add(consumed);
        let window = self.local_transport.initial_max_data;
        let target = self.total_consumed_data.saturating_add(window).min(crate::varint::VARINT_MAX);
        if target.saturating_sub(self.local_max_data) >= (window / 2).max(1) {
            self.local_max_data = target;
            self.pending_controls.push_back(RetransmitControl::MaxData(target));
        }
    }

    // -----------------------------------------------------------------------
    // Outbound Packet Generation (`poll_transmit`)
    // -----------------------------------------------------------------------

    /// Build the next outbound UDP datagram into `out` (appending to `out` and returning its
    /// [`Transmit`] descriptor), or `None` if nothing is ready to send right now.
    pub fn poll_transmit<A: core::alloc::Allocator>(
        &mut self,
        now: Duration,
        _max_datagrams: usize,
        out: &mut Vec<u8, A>,
    ) -> Option<Transmit> {
        let start = out.len();

        // Every builder below emits at most 1200 bytes, including padding.
        // Reserve the full packet before consuming any queued frames.
        if _max_datagrams == 0 || (self.side == Side::Server && !self.addr_validated
            && self.bytes_received_before_validation.saturating_mul(3)
                .saturating_sub(self.bytes_sent_before_validation) < 1200)
        {
            return None;
        }

        // RFC 9000 §10.2.3: the peer may have missed any part of our flight.
        // Send one datagram per available level, preserving the Initial padding
        // and anti-amplification checks on every poll.
        if let CloseState::Closing { code, next, .. } = &mut self.close_state {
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
                    let pn = self.spaces[space as usize].next_pn;
                    if pn <= MAX_PACKET_NUMBER
                        && (!self.handshake_confirmed || space == PnSpaceId::AppData)
                    {
                        break (space, keys, pn);
                    }
                }
            };
            let code = *code;
            self.spaces[space as usize].next_pn += 1;
            let mut payload = Vec::new_in(self.alloc);
            let limit = if space == PnSpaceId::Initial {
                self.initial_frame_limit(self.initial_token().len())
            } else {
                MAX_FRAME_PAYLOAD
            };
            code.encode(space, self.close_reason.as_bytes(), limit, &mut payload);
            match space {
                PnSpaceId::Initial => write_long_packet_with_token(
                    LongPacketType::Initial,
                    &self.remote_cid,
                    &self.local_cid,
                    self.initial_token(),
                    pn,
                    &payload,
                    if self.side == Side::Client { 1200 } else { 0 },
                    &keys.local,
                    out,
                ),
                PnSpaceId::Handshake => write_long_packet(
                    LongPacketType::Handshake,
                    &self.remote_cid,
                    &self.local_cid,
                    pn,
                    &payload,
                    0,
                    &keys.local,
                    out,
                ),
                PnSpaceId::AppData => write_short_packet(
                    &self.remote_cid,
                    pn,
                    self.one_rtt_key_phase,
                    &payload,
                    &keys.local,
                    out,
                ),
            }
            self.last_send = now;
            let size = out.len() - start;
            if self.side == Side::Server && !self.addr_validated {
                self.bytes_sent_before_validation =
                    self.bytes_sent_before_validation.saturating_add(size);
            }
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
        if self.initial_keys.is_some()
            && (self.crypto_send[0].has_pending()
                || self.spaces[0].ack_needed
                || self.spaces[0].ping_needed)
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
        if self.handshake_keys.is_some()
            && (self.crypto_send[1].has_pending()
                || self.spaces[1].ack_needed
                || self.spaces[1].ping_needed)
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

    fn emit_long_crypto_packet<A: core::alloc::Allocator>(
        &mut self,
        now: Duration,
        space: PnSpaceId,
        level: QuicEncryptionLevel,
        ty: LongPacketType,
        out: &mut Vec<u8, A>,
    ) -> Option<Transmit> {
        let start = out.len();
        let space_idx = space as usize;
        let can_send = self.cwnd.saturating_sub(self.bytes_in_flight) >= 1200
            || (self.pto_probes_remaining > 0 && self.spaces[space_idx].ping_needed);
        if !can_send && ty == LongPacketType::Initial && self.side == Side::Client {
            return None;
        }
        let mut payload = Vec::new_in(self.alloc);
        let mut ack_eliciting = false;
        let mut crypto_range = None;

        let frame_limit = if ty == LongPacketType::Initial {
            self.initial_frame_limit(self.initial_token().len())
        } else {
            MAX_FRAME_PAYLOAD
        };
        if self.spaces[space_idx].ack_needed && !self.spaces[space_idx].recv_ranges.is_empty() {
            let ranges = self.spaces[space_idx].recv_ranges.as_slice();
            // Worst case 19 bytes for the first range, 16 per extra range.
            let count = 1 + frame_limit.saturating_sub(20) / 16;
            put_ack(&mut payload, &ranges[ranges.len().saturating_sub(count)..], 0);
            self.spaces[space_idx].ack_needed = false;
            self.spaces[space_idx].ack_due = None;
            self.spaces[space_idx].ack_eliciting_since_ack = 0;
        }

        let budget = if can_send {
            frame_limit.saturating_sub(payload.len()).saturating_sub(16)
        } else {
            0
        };
        if let Some((off, len)) = self.crypto_send[space_idx].take_chunk(budget) {
            put_crypto(
                &mut payload,
                off as u64,
                &self.crypto_send[space_idx].buf[off..off + len],
            );
            crypto_range = Some((level, off, len));
            ack_eliciting = true;
        }

        if can_send && self.spaces[space_idx].ping_needed {
            self.spaces[space_idx].ping_needed = false;
            if !ack_eliciting {
                payload.push(FRAME_PING as u8);
                ack_eliciting = true;
            }
        }

        if payload.is_empty() {
            return None;
        }

        let pn = self.spaces[space_idx].next_pn;
        if pn > MAX_PACKET_NUMBER {
            self.close_transport(now, TransportErrorCode::INTERNAL_ERROR, b"packet number exhausted");
            return None;
        }
        self.spaces[space_idx].next_pn += 1;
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
        write_long_packet_with_token(
            ty, &self.remote_cid, &self.local_cid, token, pn, &payload, pad, keys, out,
        );
        let size = out.len() - start;
        self.last_send = now;
        if self.side == Side::Server && !self.addr_validated {
            self.bytes_sent_before_validation =
                self.bytes_sent_before_validation.saturating_add(size);
        }
        if ack_eliciting || pad != 0 {
            self.bytes_in_flight = self.bytes_in_flight.saturating_add(size);
            if ack_eliciting && !self.sent_since_last_recv {
                self.last_activity = now;
                self.sent_since_last_recv = true;
            }
            if ack_eliciting {
                self.pto_probes_remaining = self.pto_probes_remaining.saturating_sub(1);
            }
            self.spaces[space_idx].sent.insert(
                pn,
                SentPacket {
                    time_sent: now,
                    ack_eliciting,
                    in_flight: true,
                    size,
                    is_zero_rtt: false,
                    crypto_range,
                    stream_chunks: Vec::new_in(self.alloc),
                    controls: Vec::new_in(self.alloc),
                },
            );
        }
        // RFC 9001 §4.9.1: Client discards Initial keys when sending its first Handshake packet.
        if ty == LongPacketType::Handshake && self.side == Side::Client && self.initial_keys.is_some()
        {
            self.discard_space(PnSpaceId::Initial as usize);
        }
        Some(Transmit { destination: self.remote, size })
    }

    fn emit_app_packet<A: core::alloc::Allocator>(
        &mut self,
        now: Duration,
        is_zero_rtt: bool,
        out: &mut Vec<u8, A>,
    ) -> Option<Transmit> {
        let start = out.len();
        let space_idx = PnSpaceId::AppData as usize;
        let can_send_data = self.cwnd.saturating_sub(self.bytes_in_flight) >= 1200
            || (self.pto_probes_remaining > 0 && self.spaces[space_idx].ping_needed);
        let mut payload = Vec::new_in(self.alloc);
        let mut ack_eliciting = false;
        let mut crypto_range = None;
        let mut stream_chunks = Vec::new_in(self.alloc);
        let mut controls = Vec::new_in(self.alloc);

        // 1. ACK (1-RTT only; never in 0-RTT per RFC 9000 §12.5).
        let send_ack = !is_zero_rtt
            && self.spaces[space_idx].ack_needed
            && !self.spaces[space_idx].recv_ranges.is_empty();
        if send_ack {
            let delay_us = now
                .saturating_sub(self.spaces[space_idx].largest_recv_time)
                .as_micros();
            let delay_enc = (delay_us >> 3).min(u128::from(crate::VARINT_MAX)) as u64; // default ack_delay_exponent = 3
            put_ack(&mut payload, &self.spaces[space_idx].recv_ranges, delay_enc);
            self.spaces[space_idx].ack_needed = false;
            self.spaces[space_idx].ack_due = None;
            self.spaces[space_idx].ack_eliciting_since_ack = 0;
        }

        // 2. PATH_RESPONSE (1-RTT only).
        if can_send_data && !is_zero_rtt {
            while let Some(tok) = self.pending_path_responses.pop_front() {
                if payload.len() + 9 > MAX_FRAME_PAYLOAD {
                    self.pending_path_responses.push_front(tok);
                    break;
                }
                payload.push(FRAME_PATH_RESPONSE as u8);
                payload.extend_from_slice(&tok);
                ack_eliciting = true;
            }
        }

        // 3. 1-RTT CRYPTO (`NewSessionTicket`, 1-RTT only).
        if can_send_data && !is_zero_rtt && self.crypto_send[2].has_pending() {
            let budget = MAX_FRAME_PAYLOAD.saturating_sub(payload.len()).saturating_sub(16);
            if let Some((off, len)) = self.crypto_send[2].take_chunk(budget) {
                put_crypto(&mut payload, off as u64, &self.crypto_send[2].buf[off..off + len]);
                crypto_range = Some((QuicEncryptionLevel::OneRtt, off, len));
                ack_eliciting = true;
            }
        }

        // 4. Pending control frames (`HANDSHAKE_DONE`, `RESET_STREAM`, `STOP_SENDING`, `MAX_*`).
        if can_send_data && !is_zero_rtt {
            while let Some(ctrl) = self.pending_controls.pop_front() {
                if payload.len() + 32 > MAX_FRAME_PAYLOAD {
                    self.pending_controls.push_front(ctrl);
                    break;
                }
                match ctrl {
                    RetransmitControl::HandshakeDone => {
                        payload.push(FRAME_HANDSHAKE_DONE as u8);
                    }
                    RetransmitControl::ResetStream { id, code, final_size } => {
                        put_reset_stream(&mut payload, id, code, final_size);
                    }
                    RetransmitControl::StopSending { id, code } => {
                        put_stop_sending(&mut payload, id, code);
                    }
                    RetransmitControl::MaxData(limit) => {
                        put_max_data(&mut payload, limit);
                    }
                    RetransmitControl::MaxStreamData { id, limit } => {
                        put_max_stream_data(&mut payload, id, limit);
                    }
                    RetransmitControl::MaxStreams { dir, limit } => {
                        put_max_streams(&mut payload, dir, limit);
                    }
                }
                controls.push(ctrl);
                ack_eliciting = true;
            }
        }

        // 5. RFC 9221 permits DATAGRAM in both 0-RTT and 1-RTT.
        if can_send_data {
            while let Some(dgram) = self.send_datagrams.front() {
                if payload.len() + dgram.len() + 8 > MAX_FRAME_PAYLOAD && !payload.is_empty() {
                    break;
                }
                let Some(dgram) = self.send_datagrams.pop_front() else { break };
                put_datagram(&mut payload, &dgram);
                ack_eliciting = true;
            }
        }

        // 6. STREAM frames (respecting congestion window and flow control).
        if can_send_data {
            let mut conn_credit = self.peer_max_data.saturating_sub(self.total_sent_data);
            // Keep connection-blocked streams pending. Stream-blocked ones
            // are reactivated by MAX_STREAM_DATA, and completed ones leave the set.
            let mut inactive = Vec::new_in(self.alloc);
            for &id in self.pending_streams.iter() {
                let budget = MAX_FRAME_PAYLOAD.saturating_sub(payload.len()).saturating_sub(24);
                if budget == 0 {
                    break;
                }
                let Some(st) = self.send_streams.get_mut(&id) else {
                    inactive.push(id);
                    continue;
                };
                if let Some((off, buf_idx, len, fin, fresh)) = st.take_send(budget, conn_credit) {
                    put_stream(&mut payload, id, off, fin, &st.buf[buf_idx..buf_idx + len]);
                    self.total_sent_data += fresh;
                    conn_credit = conn_credit.saturating_sub(fresh);
                    stream_chunks.push((id, off, len, fin));
                    ack_eliciting = true;
                }
                if !st.has_sendable(u64::MAX) {
                    inactive.push(id);
                }
            }
            for id in inactive {
                self.pending_streams.remove(&id);
            }
        }

        // 7. Keep-alive or PTO PING.
        if can_send_data && !is_zero_rtt && self.spaces[space_idx].ping_needed {
            self.spaces[space_idx].ping_needed = false;
            if !ack_eliciting {
                payload.push(FRAME_PING as u8);
                ack_eliciting = true;
            }
        }

        if payload.is_empty() {
            return None;
        }

        let pn = self.spaces[space_idx].next_pn;
        if pn > MAX_PACKET_NUMBER {
            self.close_transport(now, TransportErrorCode::INTERNAL_ERROR, b"packet number exhausted");
            return None;
        }
        self.spaces[space_idx].next_pn += 1;
        if is_zero_rtt {
            let keys = self.zero_rtt_keys.as_ref()?;
            write_long_packet(
                LongPacketType::ZeroRtt,
                &self.remote_cid,
                &self.local_cid,
                pn,
                &payload,
                0,
                keys,
                out,
            );
        } else {
            let keys = &self.one_rtt_keys.as_ref()?.local;
            write_short_packet(
                &self.remote_cid,
                pn,
                self.one_rtt_key_phase,
                &payload,
                keys,
                out,
            );
            // The highest acknowledged PN belongs to the latest phase.
            if send_ack && self.connected && self.next_one_rtt_keys.is_none() && out.len() > start {
                self.prepare_next_phase();
            }
        }
        let size = out.len() - start;
        self.last_send = now;
        if self.side == Side::Server && !self.addr_validated {
            self.bytes_sent_before_validation =
                self.bytes_sent_before_validation.saturating_add(size);
        }
        if ack_eliciting {
            self.bytes_in_flight = self.bytes_in_flight.saturating_add(size);
            if !self.sent_since_last_recv {
                self.last_activity = now;
                self.sent_since_last_recv = true;
            }
            self.pto_probes_remaining = self.pto_probes_remaining.saturating_sub(1);
            self.spaces[space_idx].sent.insert(
                pn,
                SentPacket {
                    time_sent: now,
                    ack_eliciting,
                    in_flight: true,
                    size,
                    is_zero_rtt,
                    crypto_range,
                    stream_chunks,
                    controls,
                },
            );
        }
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
    /// Open the next locally-initiated stream of direction `dir`, or `None` if at peer's `MAX_STREAMS`.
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
        if *next_slot >= max_slot.min(1u64 << 60) {
            return None;
        }
        let idx = *next_slot;
        *next_slot += 1;
        let id = StreamId::new(self.conn.side, dir, idx);
        self.conn.send_streams.insert(id, SendStreamState::new(send_win, self.conn.alloc));
        if dir == Dir::Bi {
            let recv_win = self.conn.local_transport.initial_max_stream_data;
            self.conn.recv_streams.insert(id, RecvStreamState::new(recv_win, self.conn.alloc));
        }
        Some(id)
    }

    /// Accept the next peer-initiated stream of direction `dir`.
    pub fn accept(&mut self, dir: Dir) -> Option<StreamId> {
        let (next, opened) = match dir {
            Dir::Bi => (&mut self.conn.next_accept_bidi, self.conn.next_peer_bidi),
            Dir::Uni => (&mut self.conn.next_accept_uni, self.conn.next_peer_uni),
        };
        if *next >= opened {
            return None;
        }
        let peer = match self.conn.side {
            Side::Client => Side::Server,
            Side::Server => Side::Client,
        };
        let id = StreamId::new(peer, dir, *next);
        *next += 1;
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
        let room = SEND_STREAM_BUF_CAP.saturating_sub(st.buf.len() - st.buf_head);
        if room == 0 {
            st.was_blocked = true;
            return Err(WriteError::Blocked);
        }
        let remaining = crate::varint::VARINT_MAX - st.write_end;
        if remaining == 0 {
            return Err(WriteError::ClosedStream);
        }
        let take = data.len().min(room).min(usize::try_from(remaining).unwrap_or(usize::MAX));
        st.buf.extend_from_slice(&data[..take]);
        st.write_end += take as u64;
        if st.has_sendable(u64::MAX) {
            self.conn.pending_streams.insert(self.id);
        }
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
        st.fin_queued = true;
        self.conn.pending_streams.insert(self.id);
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
        self.conn.pending_controls.push_back(RetransmitControl::ResetStream {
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
        if !self.conn.recv_streams.contains_key(&self.id) {
            return Err(ClosedStream);
        }
        Ok(Chunks { conn: self.conn, id: self.id, consumed: 0 })
    }

    /// Ask the peer to stop sending on this stream (`STOP_SENDING`).
    pub fn stop(&mut self, error_code: VarInt) -> Result<(), ClosedStream> {
        let st = self.conn.recv_streams.get_mut(&self.id).ok_or(ClosedStream)?;
        if st.stopped_code.is_some() || st.fin_delivered || st.reset_code.is_some() {
            return Err(ClosedStream);
        }
        st.stopped_code = Some(error_code);
        let discarded = st.highest_recv - st.read_offset;
        st.read_offset = st.highest_recv;
        st.chunks.clear();
        st.buffered_bytes = 0;
        if discarded > 0 {
            self.conn.maybe_replenish_conn_window(discarded);
        }
        self.conn.pending_controls.push_back(RetransmitControl::StopSending {
            id: self.id,
            code: error_code,
        });
        self.conn.maybe_replenish_peer_streams(self.id);
        Ok(())
    }
}

/// One ordered chunk read from a [`RecvStream`].
pub struct Chunk<'a> {
    pub bytes: Vec<u8, SharedAlloc<'a>>,
}

/// Active ordered reader over a [`RecvStream`].
pub struct Chunks<'c, 'a> {
    conn: &'c mut Connection<'a>,
    id: StreamId,
    consumed: u64,
}

impl<'a> Chunks<'_, 'a> {
    /// Read the next contiguous chunk up to `max_len` bytes (`Ok(None)` = clean FIN).
    pub fn next(&mut self, max_len: usize) -> Result<Option<Chunk<'a>>, ReadError> {
        let Some(st) = self.conn.recv_streams.get_mut(&self.id) else {
            return Ok(None);
        };
        match st.next_chunk(max_len)? {
            Some(bytes) => {
                self.consumed += bytes.len() as u64;
                Ok(Some(Chunk { bytes }))
            }
            None => {
                self.conn.maybe_replenish_peer_streams(self.id);
                Ok(None)
            }
        }
    }

    /// Release consumed flow-control credit (`MAX_STREAM_DATA` / `MAX_DATA`), returning whether
    /// new flow-control frames were queued.
    pub fn finalize(self) -> bool {
        let mut sent_fc = false;
        if let Some(new_limit) = self.conn.recv_streams.get_mut(&self.id)
            .and_then(RecvStreamState::maybe_replenish_window)
        {
            self.conn
                .pending_controls
                .push_back(RetransmitControl::MaxStreamData { id: self.id, limit: new_limit });
            sent_fc = true;
        }
        if self.consumed > 0 {
            let prev = self.conn.local_max_data;
            self.conn.maybe_replenish_conn_window(self.consumed);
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
        let len_vi = VarInt::from_u64(data.len() as u64).map_or(8, VarInt::encoded_len);
        let encoded_len = 1usize.saturating_add(len_vi).saturating_add(data.len());
        if (encoded_len as u64) > peer_max || encoded_len > MAX_FRAME_PAYLOAD {
            return Err(SendDatagramError::TooLarge);
        }
        if self.conn.send_datagrams.len() >= MAX_SEND_DATAGRAMS {
            self.conn.send_datagrams.pop_front();
        }
        self.conn.send_datagrams.push_back(Vec::from_slice_in(data, self.conn.alloc));
        Ok(())
    }

    /// Pop the oldest received unreliable QUIC `DATAGRAM` payload.
    pub fn pop_received(&mut self) -> Option<Vec<u8, SharedAlloc<'a>>> {
        let dgram = self.conn.recv_datagrams.pop_front()?;
        self.conn.recv_datagram_bytes =
            self.conn.recv_datagram_bytes.saturating_sub(dgram.len() + DATAGRAM_ENTRY_OVERHEAD);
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
            | X::InvalidPublicKey | X::InvalidValidityTime | X::DuplicateExtension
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
            H::InvalidKeyShare | H::InvalidServerHello(_) | H::InvalidHelloRetryRequest(_)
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

pub(crate) fn write_error_summary(err: &TlsError, out: &mut [u8; MAX_CLOSE_REASON_LEN]) -> usize {
    use core::fmt::Write;
    struct SliceWriter<'b> {
        buf: &'b mut [u8],
        pos: usize,
    }
    impl Write for SliceWriter<'_> {
        fn write_str(&mut self, s: &str) -> core::fmt::Result {
            let bytes = s.as_bytes();
            let take = bytes.len().min(self.buf.len() - self.pos);
            self.buf[self.pos..self.pos + take].copy_from_slice(&bytes[..take]);
            self.pos += take;
            Ok(())
        }
    }
    let mut w = SliceWriter { buf: out, pos: 0 };
    if write!(w, "{err}").is_err() {
        return w.pos;
    }
    w.pos
}
