//! Zero-allocation `#![no_std]` `blaze-tab` formatters for replay timelines, watchpoints, and
//! `BZRL01` boundary-event inspection.
//!
//! Emits crisp LLM- and human-readable `blaze-tab` records and homogeneous tables (`[[cols]; [rows]]`)
//! using a fixed-capacity UTF-8 buffer ([`TabBuf`]) with zero heap allocation, zero `core::fmt`,
//! zero `as` casts, and zero panics.

#![blaze::sans_io]

use crate::log::{BoundaryEvent, EventSeq, ReplayError, VerifiedLog};

/// Fixed-capacity UTF-8 text buffer written without heap allocation or `core::fmt`.
#[derive(Clone, Debug)]
pub struct TabBuf<const N: usize> {
    bytes: [u8; N],
    len: usize,
    truncated: bool,
}

impl<const N: usize> TabBuf<N> {
    /// Creates an empty `blaze-tab` buffer.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self { bytes: [0u8; N], len: 0, truncated: false }
    }

    /// Number of valid UTF-8 bytes written.
    #[inline]
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// True if zero bytes have been written.
    #[inline]
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// True if any write exceeded the fixed capacity `N`.
    #[inline]
    #[must_use]
    pub const fn is_truncated(&self) -> bool {
        self.truncated
    }

    /// Valid UTF-8 view of the formatted `blaze-tab` document.
    #[inline]
    #[must_use]
    pub fn as_str(&self) -> &str {
        match core::str::from_utf8(&self.bytes[..self.len]) {
            Ok(s) => s,
            Err(_) => "",
        }
    }

    #[inline]
    pub(crate) fn push_byte(&mut self, b: u8) {
        if !self.truncated && self.len < N {
            self.bytes[self.len] = b;
            self.len += 1;
        } else {
            self.truncated = true;
        }
    }

    pub(crate) fn push_str(&mut self, s: &str) {
        if self.truncated {
            return;
        }
        let raw = s.as_bytes();
        if raw.len() <= N - self.len {
            self.bytes[self.len..self.len + raw.len()].copy_from_slice(raw);
            self.len += raw.len();
            return;
        }
        self.truncated = true;
        let mut char_buf = [0u8; 4];
        for ch in s.chars() {
            let encoded = ch.encode_utf8(&mut char_buf).as_bytes();
            if encoded.len() > N - self.len {
                break;
            }
            self.bytes[self.len..self.len + encoded.len()].copy_from_slice(encoded);
            self.len += encoded.len();
        }
    }

    pub(crate) fn push_quoted(&mut self, s: &str) {
        self.push_byte(b'"');
        for ch in s.chars() {
            if self.truncated {
                return;
            }
            match ch {
                '"' => self.push_str("\\\""),
                '\\' => self.push_str("\\\\"),
                '\n' => self.push_str("\\n"),
                '\r' => self.push_str("\\r"),
                '\t' => self.push_str("\\t"),
                c if c.is_control() => {
                    let code = u32::from(c);
                    self.push_str("\\u");
                    let hi = u8::try_from((code >> 8) & 0xFF).unwrap_or(0);
                    let lo = u8::try_from(code & 0xFF).unwrap_or(0);
                    self.push_hex_bytes(&[hi, lo]);
                }
                c => {
                    let mut buf = [0u8; 4];
                    self.push_str(c.encode_utf8(&mut buf));
                }
            }
        }
        self.push_byte(b'"');
    }

    pub(crate) fn push_u64(&mut self, mut n: u64) {
        if n == 0 {
            self.push_byte(b'0');
            return;
        }
        let mut tmp = [0u8; 20];
        let mut idx = 0usize;
        while n > 0 && idx < tmp.len() {
            let digit = u8::try_from(n % 10).unwrap_or(0);
            tmp[idx] = b'0' + digit;
            n /= 10;
            idx += 1;
        }
        while idx > 0 {
            idx -= 1;
            self.push_byte(tmp[idx]);
        }
    }

    pub(crate) fn push_i64(&mut self, n: i64) {
        if n < 0 {
            self.push_byte(b'-');
        }
        self.push_u64(n.unsigned_abs());
    }

    pub(crate) fn push_usize(&mut self, n: usize) {
        match u64::try_from(n) {
            Ok(v) => self.push_u64(v),
            Err(_) => self.push_str("overflow"),
        }
    }

    pub(crate) fn push_hex_bytes(&mut self, bytes: &[u8]) {
        for &b in bytes {
            let pair = blaze_hex::byte(b);
            self.push_byte(pair[0]);
            self.push_byte(pair[1]);
        }
    }

    pub(crate) fn push_hex_literal(&mut self, bytes: &[u8]) {
        self.push_str("0x[");
        self.push_hex_bytes(bytes);
        self.push_byte(b']');
    }

    pub(crate) fn push_bool(&mut self, v: bool) {
        if v {
            self.push_str("true");
        } else {
            self.push_str("false");
        }
    }
}

impl<const N: usize> Default for TabBuf<N> {
    fn default() -> Self {
        Self::new()
    }
}

/// One watchpoint transition captured by [`crate::ReplayEngine::watch_expr`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WatchChange {
    /// Event sequence number where the watched value changed.
    pub seq: EventSeq,
    /// Kind name of the boundary event at `seq`.
    pub event_kind: &'static str,
    /// Watched expression value immediately before `seq`.
    pub prev_value: i64,
    /// Watched expression value immediately after `seq`.
    pub new_value: i64,
    /// State digest immediately after `seq`.
    pub state_digest: [u8; 32],
}

/// Summary row for one checkpoint in a replay timeline table.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CheckpointSummary {
    /// Number of events applied when this checkpoint was captured (`0` = initial state).
    pub applied_count: u64,
    /// Byte offset in the `BZRL01` stream where the next event starts.
    pub byte_offset: usize,
    /// State digest at this checkpoint.
    pub state_digest: [u8; 32],
    /// Outcome label (`"Continue"`, `"Halted"`, `"Trapped"`).
    pub outcome: &'static str,
}

/// Formats a verified `BZRL01` log's metadata, integrity status, and per-kind histogram in
/// canonical `blaze-tab` format.
#[must_use]
pub fn format_log_summary_tab<const N: usize>(log: &VerifiedLog<'_>) -> TabBuf<N> {
    let mut out = TabBuf::<N>::new();
    let hdr = log.header();
    let counts = log.counts();
    let sealed = log.trailer().is_some();
    let signed = log.trailer().and_then(|t| t.signature).is_some();

    out.push_str("{\n");
    out.push_str("  format: \"BZRL01\",\n");
    out.push_str("  version: ");
    out.push_u64(u64::from(hdr.version));
    out.push_str(",\n  bytes: ");
    out.push_usize(log.as_bytes().len());
    out.push_str(",\n  events: ");
    out.push_u64(log.event_count());
    out.push_str(",\n  initial_seed: ");
    out.push_u64(hdr.initial_seed);
    out.push_str(",\n  program_digest: ");
    out.push_hex_literal(&hdr.program_digest);
    out.push_str(",\n  chain_head: ");
    out.push_hex_literal(&log.final_chain_hash());
    out.push_str(",\n  sealed: ");
    out.push_bool(sealed);
    out.push_str(",\n  signed: ");
    out.push_bool(signed);
    if let Some(sig) = log.trailer().and_then(|t| t.signature) {
        out.push_str(",\n  signer_pubkey: ");
        out.push_hex_literal(&sig.public_key);
    }
    out.push_str(",\n  counts: {\n");
    out.push_str("    ClockTick: ");
    out.push_u64(counts.clock_tick);
    out.push_str(",\n    RngDraw: ");
    out.push_u64(counts.rng_draw);
    out.push_str(",\n    NetRecv: ");
    out.push_u64(counts.net_recv);
    out.push_str(",\n    ActorIngress: ");
    out.push_u64(counts.actor_ingress);
    out.push_str(",\n    SyscallReturn: ");
    out.push_u64(counts.syscall_return);
    out.push_str(",\n    FsRead: ");
    out.push_u64(counts.fs_read);
    out.push_str(",\n    UserInput: ");
    out.push_u64(counts.user_input);
    out.push_str(",\n    PanicMarker: ");
    out.push_u64(counts.panic_marker);
    out.push_str("\n  }\n}\n");
    out
}

/// Formats a bounded slice of events `[from_seq..=to_seq]` (capped to `limit` rows) from a verified
/// `BZRL01` log as a homogeneous `blaze-tab` table `[[seq, kind, detail, payload_bytes, chain_prefix]; ...]`.
pub fn format_events_tab<const N: usize>(
    log: &VerifiedLog<'_>,
    from_seq: EventSeq,
    to_seq: Option<EventSeq>,
    limit: usize,
) -> Result<TabBuf<N>, ReplayError> {
    let mut out = TabBuf::<N>::new();
    out.push_str("[[seq kind detail payload_bytes chain_prefix];\n");

    let mut reader = log.reader();
    let mut emitted = 0usize;
    while emitted < limit && !out.is_truncated() {
        if let Some(end) = to_seq {
            if from_seq > end || reader.next_seq() > end {
                break;
            }
        }
        let Some(rec) = reader.next_event()? else {
            break;
        };
        if rec.seq < from_seq {
            continue;
        }
        if emitted != 0 {
            out.push_str(",\n");
        }
        out.push_str("  [");
        out.push_u64(rec.seq.as_u64());
        out.push_str(", ");
        out.push_quoted(rec.event.kind_name());
        out.push_str(", ");
        push_event_detail(&mut out, &rec.event);
        out.push_str(", ");
        out.push_usize(rec.event.payload_len());
        out.push_str(", ");
        out.push_hex_literal(&rec.chain_hash[..8]);
        out.push_byte(b']');
        emitted += 1;
    }

    if emitted != 0 {
        out.push_byte(b'\n');
    }
    out.push_str("]\n");
    Ok(out)
}

/// Formats a replay engine timeline summary (current position, digests, current & final chain
/// hashes, and checkpoint table) as crisp `blaze-tab` output.
#[must_use]
pub fn format_timeline_tab<const N: usize>(
    log: &VerifiedLog<'_>,
    applied_events: u64,
    current_chain_hash: &[u8; 32],
    current_state_digest: &[u8; 32],
    checkpoints: &[CheckpointSummary],
) -> TabBuf<N> {
    let mut out = TabBuf::<N>::new();
    out.push_str("{\n");
    out.push_str("  total_events: ");
    out.push_u64(log.event_count());
    out.push_str(",\n  applied_events: ");
    out.push_u64(applied_events);
    out.push_str(",\n  current_seq: ");
    match applied_events.checked_sub(1) {
        Some(seq) => out.push_u64(seq),
        None => out.push_str("null"),
    }
    out.push_str(",\n  state_digest: ");
    out.push_hex_literal(current_state_digest);
    out.push_str(",\n  current_chain_hash: ");
    out.push_hex_literal(current_chain_hash);
    out.push_str(",\n  log_chain_head: ");
    out.push_hex_literal(&log.final_chain_hash());
    out.push_str(",\n  checkpoint_count: ");
    out.push_usize(checkpoints.len());
    out.push_str(",\n  checkpoints: [[applied byte_offset outcome state_digest_prefix];\n");
    for (i, cp) in checkpoints.iter().enumerate() {
        if i > 0 {
            out.push_str(",\n");
        }
        out.push_str("    [");
        out.push_u64(cp.applied_count);
        out.push_str(", ");
        out.push_usize(cp.byte_offset);
        out.push_str(", ");
        out.push_quoted(cp.outcome);
        out.push_str(", ");
        out.push_hex_literal(&cp.state_digest[..8]);
        out.push_byte(b']');
    }
    if !checkpoints.is_empty() {
        out.push_byte(b'\n');
    }
    out.push_str("  ]\n}\n");
    out
}

/// Formats watchpoint changes captured by [`crate::ReplayEngine::watch_expr`] as a `blaze-tab`
/// table `[[seq, kind, prev, value, state_digest_prefix]; ...]`.
#[must_use]
pub fn format_watch_tab<const N: usize>(expr_name: &str, changes: &[WatchChange]) -> TabBuf<N> {
    let mut out = TabBuf::<N>::new();
    out.push_str("{\n  expr: ");
    out.push_quoted(expr_name);
    out.push_str(",\n  changes: [[seq kind prev value state_digest_prefix];\n");
    for (i, change) in changes.iter().enumerate() {
        if i > 0 {
            out.push_str(",\n");
        }
        out.push_str("    [");
        out.push_u64(change.seq.as_u64());
        out.push_str(", ");
        out.push_quoted(change.event_kind);
        out.push_str(", ");
        out.push_i64(change.prev_value);
        out.push_str(", ");
        out.push_i64(change.new_value);
        out.push_str(", ");
        out.push_hex_literal(&change.state_digest[..8]);
        out.push_byte(b']');
    }
    if !changes.is_empty() {
        out.push_byte(b'\n');
    }
    out.push_str("  ]\n}\n");
    out
}

fn push_event_detail<const N: usize>(out: &mut TabBuf<N>, ev: &BoundaryEvent<'_>) {
    match ev {
        BoundaryEvent::ClockTick { mono_ns } => {
            out.push_str("\"mono_ns=");
            out.push_u64(*mono_ns);
            out.push_byte(b'"');
        }
        BoundaryEvent::RngDraw { bytes } | BoundaryEvent::UserInput { bytes } => {
            let preview_len = bytes.len().min(8);
            out.push_str("\"head=0x");
            out.push_hex_bytes(&bytes[..preview_len]);
            out.push_byte(b'"');
        }
        BoundaryEvent::NetRecv { conn_id, .. } => {
            out.push_str("\"conn_id=");
            out.push_u64(*conn_id);
            out.push_byte(b'"');
        }
        BoundaryEvent::ActorIngress { dst, .. } => {
            out.push_str("\"dst=");
            out.push_u64(*dst);
            out.push_byte(b'"');
        }
        BoundaryEvent::SyscallReturn { nr, ret, .. } => {
            out.push_str("\"nr=");
            out.push_u64(u64::from(*nr));
            out.push_str(",ret=");
            out.push_i64(*ret);
            out.push_byte(b'"');
        }
        BoundaryEvent::FsRead { path_hash, .. } => {
            out.push_str("\"path=0x");
            out.push_hex_bytes(&path_hash[..8]);
            out.push_byte(b'"');
        }
        BoundaryEvent::PanicMarker { msg, .. } => {
            out.push_quoted(msg);
        }
    }
}
