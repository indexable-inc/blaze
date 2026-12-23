//! Length-prefixed deterministic CBOR RPC protocol and sans-IO [`RpcAgent`] for live profiling
//! control, live/historical snapshot inspection, bottleneck analysis, and timeline annotation.
//!
//! Pure `#![no_std]`, zero-`unsafe`, sans-IO: works over Unix sockets, TCP, pipes, or simulated
//! `blaze_runtime::io` byte streams. Snapshot CBOR encoding ([`encode_snapshot_in`]/[`decode_snapshot_in`])
//! is shared between live RPC responses and persisted `.blaze/profiles/<id>.cbor` files (rule 30).

use core::{alloc::Allocator, fmt};

use blaze_cbor::{Decoder, Event, Limits, array, boolean, int, null, text, uint};
use blaze_data::Int;
use blaze_int::{Cast, idx};
use crate::safety::IntNarrowExt;
use blaze_meter::{Bytes, Grouped, Ns};
use blaze_own::{String, Vec, format_in};

use super::{
    BUCKETS, Dist, Level, Report,
    advise::{
        Advice, Category, EffectSummary, ProfileSummary, Severity, SiteSummary, SpanSummary, WaitSummary, analyze_in,
        format_advice_into,
    },
    custom::{CustomMetric, CustomRecorder, CustomSnapshot, JitStats, Mark, MetricKind, ProfileControl},
    encode::dist as encode_dist,
};

/// Wire protocol version for [`RpcRequest`] and [`RpcResponse`].
pub const RPC_VERSION: u64 = 1;

/// Wire and on-disk schema version for [`StoredSnapshot`].
pub const SNAPSHOT_VERSION: u64 = 1;

/// Maximum allowed length-prefixed RPC frame payload (16 MiB).
pub const MAX_RPC_FRAME_BYTES: usize = 16 * 1024 * 1024;

/// Maximum historical snapshots retained in [`RpcAgent`]'s bounded ring buffer.
pub const MAX_HISTORY: usize = 32;

/// Standard RPC error code when a requested snapshot ID is not found.
pub const ERR_NOT_FOUND: u32 = 404;

/// Maximum decoded text field size (bounds untrusted inputs, rule 18).
const MAX_DECODE_TEXT_BYTES: usize = 4_096;

/// Maximum decoded row count per table (bounds untrusted inputs, rule 18).
const MAX_DECODE_ROWS: usize = 512;

/// Maximum CBOR container nesting depth accepted during decoding.
const MAX_DECODE_DEPTH: usize = 32;

/// Refusal returned by framing or deterministic CBOR RPC decoding.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RpcError {
    /// Fewer than 4 bytes available to read the big-endian frame length prefix.
    TruncatedHeader,
    /// Frame payload length is 0.
    EmptyFrame,
    /// Frame payload length exceeds [`MAX_RPC_FRAME_BYTES`].
    FrameTooLarge { len: usize, max: usize },
    /// Fewer than `need` payload bytes are available (`have` present).
    TruncatedPayload { have: usize, need: usize },
    /// Deterministic CBOR decoder refusal.
    Cbor(blaze_cbor::Error),
    /// Wire schema version mismatch.
    UnsupportedVersion { got: u64, expected: u64 },
    /// Out-of-range enum discriminant, array length, or integer value.
    InvalidValue { what: &'static str },
}

impl From<blaze_cbor::Error> for RpcError {
    fn from(err: blaze_cbor::Error) -> RpcError {
        RpcError::Cbor(err)
    }
}

impl fmt::Display for RpcError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RpcError::TruncatedHeader => f.write_str("telemetry rpc: truncated 4-byte frame length header"),
            RpcError::EmptyFrame => f.write_str("telemetry rpc: empty 0-byte frame"),
            RpcError::FrameTooLarge { len, max } => {
                write!(f, "telemetry rpc: frame length {len} exceeds max {max} bytes")
            }
            RpcError::TruncatedPayload { have, need } => {
                write!(f, "telemetry rpc: truncated payload ({have} of {need} bytes)")
            }
            RpcError::Cbor(err) => write!(f, "telemetry rpc: {err}"),
            RpcError::UnsupportedVersion { got, expected } => {
                write!(f, "telemetry rpc: unsupported version {got} (expected {expected})")
            }
            RpcError::InvalidValue { what } => write!(f, "telemetry rpc: invalid {what}"),
        }
    }
}

impl core::error::Error for RpcError {}

/// Execution mode of the profiled process.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ExecMode {
    Aot,
    Jit,
    Unknown,
}

impl ExecMode {
    pub const fn code(self) -> u64 {
        match self {
            ExecMode::Aot => 0,
            ExecMode::Jit => 1,
            ExecMode::Unknown => 2,
        }
    }

    pub const fn from_code(code: u64) -> Option<ExecMode> {
        match code {
            0 => Some(ExecMode::Aot),
            1 => Some(ExecMode::Jit),
            2 => Some(ExecMode::Unknown),
            _ => None,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            ExecMode::Aot => "aot",
            ExecMode::Jit => "jit",
            ExecMode::Unknown => "unknown",
        }
    }
}

/// Identity and timing metadata of the profiled process.
#[derive(Clone, Debug)]
pub struct ProcessMeta<A: Allocator> {
    pub pid: u32,
    pub program: String<A>,
    pub mode: ExecMode,
    pub started_unix_secs: u64,
    pub uptime_ns: u64,
}

impl<A: Allocator> PartialEq for ProcessMeta<A> {
    fn eq(&self, other: &Self) -> bool {
        self.pid == other.pid
            && self.program == other.program
            && self.mode == other.mode
            && self.started_unix_secs == other.started_unix_secs
            && self.uptime_ns == other.uptime_ns
    }
}

impl<A: Allocator> Eq for ProcessMeta<A> {}

impl<A: Allocator> ProcessMeta<A> {
    pub fn clone_in<B: Allocator>(&self, alloc: B) -> ProcessMeta<B> {
        ProcessMeta {
            pid: self.pid,
            program: self.program.clone_in(alloc),
            mode: self.mode,
            started_unix_secs: self.started_unix_secs,
            uptime_ns: self.uptime_ns,
        }
    }
}

/// One self-contained profile snapshot (shared schema for live RPC and `.cbor` archive files).
#[derive(Clone, Debug)]
pub struct StoredSnapshot<A: Allocator> {
    pub id: u64,
    pub captured_unix_secs: u64,
    pub meta: ProcessMeta<A>,
    pub level: Level,
    pub sampler_enabled: bool,
    pub summary: ProfileSummary<A>,
    pub advice: Vec<Advice<A>, A>,
}

impl<A: Allocator> PartialEq for StoredSnapshot<A> {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
            && self.captured_unix_secs == other.captured_unix_secs
            && self.meta == other.meta
            && self.level == other.level
            && self.sampler_enabled == other.sampler_enabled
            && self.summary == other.summary
            && self.advice.as_slice() == other.advice.as_slice()
    }
}

impl<A: Allocator> Eq for StoredSnapshot<A> {}

impl<A: Allocator> StoredSnapshot<A> {
    pub fn clone_in<B: Allocator + Copy>(&self, alloc: B) -> StoredSnapshot<B> {
        let mut advice = Vec::with_capacity_in(self.advice.len(), alloc);
        for item in self.advice.iter() {
            advice.push(item.clone_in(alloc));
        }
        StoredSnapshot {
            id: self.id,
            captured_unix_secs: self.captured_unix_secs,
            meta: self.meta.clone_in(alloc),
            level: self.level,
            sampler_enabled: self.sampler_enabled,
            summary: self.summary.clone_in(alloc),
            advice,
        }
    }
}

/// Client-to-agent telemetry RPC request.
#[derive(Clone, Debug)]
pub enum RpcRequest<A: Allocator> {
    Status,
    SetProfiling { enabled: bool, level: Option<Level>, sampler: Option<bool> },
    Snapshot { reset: bool, include_advice: bool },
    ListSnapshots { limit: u32 },
    GetSnapshot { id: u64 },
    Analyze { id: Option<u64> },
    Annotate { tag: String<A>, note: String<A> },
}

impl<A: Allocator> PartialEq for RpcRequest<A> {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (RpcRequest::Status, RpcRequest::Status) => true,
            (
                RpcRequest::SetProfiling { enabled: e1, level: l1, sampler: s1 },
                RpcRequest::SetProfiling { enabled: e2, level: l2, sampler: s2 },
            ) => e1 == e2 && l1 == l2 && s1 == s2,
            (
                RpcRequest::Snapshot { reset: r1, include_advice: a1 },
                RpcRequest::Snapshot { reset: r2, include_advice: a2 },
            ) => r1 == r2 && a1 == a2,
            (RpcRequest::ListSnapshots { limit: l1 }, RpcRequest::ListSnapshots { limit: l2 }) => l1 == l2,
            (RpcRequest::GetSnapshot { id: i1 }, RpcRequest::GetSnapshot { id: i2 }) => i1 == i2,
            (RpcRequest::Analyze { id: i1 }, RpcRequest::Analyze { id: i2 }) => i1 == i2,
            (
                RpcRequest::Annotate { tag: t1, note: n1 },
                RpcRequest::Annotate { tag: t2, note: n2 },
            ) => t1 == t2 && n1 == n2,
            (
                RpcRequest::Status | RpcRequest::SetProfiling { .. } | RpcRequest::Snapshot { .. }
                | RpcRequest::ListSnapshots { .. } | RpcRequest::GetSnapshot { .. }
                | RpcRequest::Analyze { .. } | RpcRequest::Annotate { .. },
                _,
            ) => false,
        }
    }
}

impl<A: Allocator> Eq for RpcRequest<A> {}

/// Compact metadata row returned by [`RpcRequest::ListSnapshots`].
#[derive(Clone, Debug)]
pub struct SnapshotMeta<A: Allocator> {
    pub id: u64,
    pub captured_unix_secs: u64,
    pub program: String<A>,
    pub mode: ExecMode,
    pub wall_ns: u64,
    pub top_advice: Option<String<A>>,
}

impl<A: Allocator> PartialEq for SnapshotMeta<A> {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
            && self.captured_unix_secs == other.captured_unix_secs
            && self.program == other.program
            && self.mode == other.mode
            && self.wall_ns == other.wall_ns
            && match (&self.top_advice, &other.top_advice) {
                (Some(a), Some(b)) => a == b,
                (None, None) => true,
                (Some(_), None) | (None, Some(_)) => false,
            }
    }
}

impl<A: Allocator> Eq for SnapshotMeta<A> {}

/// Live status payload returned by [`RpcRequest::Status`].
#[derive(Clone, Debug)]
pub struct StatusReply<A: Allocator> {
    pub meta: ProcessMeta<A>,
    pub profiling_enabled: bool,
    pub level: Level,
    pub sampler_enabled: bool,
    pub generation: u64,
    pub custom_metrics: u32,
    pub snapshots_kept: u32,
}

impl<A: Allocator> PartialEq for StatusReply<A> {
    fn eq(&self, other: &Self) -> bool {
        self.meta == other.meta
            && self.profiling_enabled == other.profiling_enabled
            && self.level == other.level
            && self.sampler_enabled == other.sampler_enabled
            && self.generation == other.generation
            && self.custom_metrics == other.custom_metrics
            && self.snapshots_kept == other.snapshots_kept
    }
}

impl<A: Allocator> Eq for StatusReply<A> {}

/// Agent-to-client telemetry RPC response.
#[derive(Clone, Debug)]
pub enum RpcResponse<A: Allocator> {
    Status(StatusReply<A>),
    ProfilingSet { enabled: bool, level: Level, sampler: bool, generation: u64 },
    Snapshot(StoredSnapshot<A>),
    Snapshots(Vec<SnapshotMeta<A>, A>),
    Analysis { snapshot_id: u64, advice: Vec<Advice<A>, A> },
    Annotated { at_ns: u64 },
    Error { code: u32, message: String<A> },
}

impl<A: Allocator> PartialEq for RpcResponse<A> {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (RpcResponse::Status(a), RpcResponse::Status(b)) => a == b,
            (
                RpcResponse::ProfilingSet { enabled: e1, level: l1, sampler: s1, generation: g1 },
                RpcResponse::ProfilingSet { enabled: e2, level: l2, sampler: s2, generation: g2 },
            ) => e1 == e2 && l1 == l2 && s1 == s2 && g1 == g2,
            (RpcResponse::Snapshot(a), RpcResponse::Snapshot(b)) => a == b,
            (RpcResponse::Snapshots(a), RpcResponse::Snapshots(b)) => a.as_slice() == b.as_slice(),
            (
                RpcResponse::Analysis { snapshot_id: i1, advice: a1 },
                RpcResponse::Analysis { snapshot_id: i2, advice: a2 },
            ) => i1 == i2 && a1.as_slice() == a2.as_slice(),
            (RpcResponse::Annotated { at_ns: a }, RpcResponse::Annotated { at_ns: b }) => a == b,
            (
                RpcResponse::Error { code: c1, message: m1 },
                RpcResponse::Error { code: c2, message: m2 },
            ) => c1 == c2 && m1 == m2,
            (
                RpcResponse::Status(_) | RpcResponse::ProfilingSet { .. } | RpcResponse::Snapshot(_)
                | RpcResponse::Snapshots(_) | RpcResponse::Analysis { .. }
                | RpcResponse::Annotated { .. } | RpcResponse::Error { .. },
                _,
            ) => false,
        }
    }
}

impl<A: Allocator> Eq for RpcResponse<A> {}

// ---- Length-prefixed framing ----------------------------------------------------------------

/// Wrap `payload` in a 4-byte big-endian length-prefixed frame, rejecting empty or oversized frames.
pub fn encode_frame_in<A: Allocator>(payload: &[u8], alloc: A) -> Result<Vec<u8, A>, RpcError> {
    if payload.is_empty() {
        return Err(RpcError::EmptyFrame);
    }
    if payload.len() > MAX_RPC_FRAME_BYTES {
        return Err(RpcError::FrameTooLarge { len: payload.len(), max: MAX_RPC_FRAME_BYTES });
    }
    let len_u32 = u32::try_from(payload.len()).map_err(|_| RpcError::FrameTooLarge {
        len: payload.len(),
        max: MAX_RPC_FRAME_BYTES,
    })?;
    let mut out = Vec::with_capacity_in(4 + payload.len(), alloc);
    out.extend_from_slice(&len_u32.to_be_bytes());
    out.extend_from_slice(payload);
    Ok(out)
}

/// Split one complete length-prefixed frame from the front of `buf`, returning `(payload, rest)`.
pub fn decode_frame_prefix(buf: &[u8]) -> Result<(&[u8], &[u8]), RpcError> {
    if buf.len() < 4 {
        return Err(RpcError::TruncatedHeader);
    }
    let len = idx(u32::from_be_bytes([buf[0], buf[1], buf[2], buf[3]]));
    if len == 0 {
        return Err(RpcError::EmptyFrame);
    }
    if len > MAX_RPC_FRAME_BYTES {
        return Err(RpcError::FrameTooLarge { len, max: MAX_RPC_FRAME_BYTES });
    }
    let body = &buf[4..];
    if body.len() < len {
        return Err(RpcError::TruncatedPayload { have: body.len(), need: len });
    }
    Ok((&body[..len], &body[len..]))
}

// ---- Deterministic CBOR encoding helpers ----------------------------------------------------

fn write_process_meta<A: Allocator, B: Allocator>(out: &mut Vec<u8, B>, meta: &ProcessMeta<A>) {
    array(out, 5);
    uint(out, u64::from(meta.pid));
    text(out, meta.program.as_str());
    uint(out, meta.mode.code());
    uint(out, meta.started_unix_secs);
    uint(out, meta.uptime_ns);
}

fn write_opt_jit<B: Allocator>(out: &mut Vec<u8, B>, jit: Option<JitStats>) {
    match jit {
        None => null(out),
        Some(j) => {
            array(out, 7);
            uint(out, j.compiled_fns);
            uint(out, j.compile_ns);
            uint(out, j.tier2_fns);
            uint(out, j.tier2_ns);
            uint(out, j.exec_ns);
            uint(out, j.cache_hits);
            uint(out, j.cache_misses);
        }
    }
}

fn write_custom_metric<A: Allocator, B: Allocator>(out: &mut Vec<u8, B>, m: &CustomMetric<A>) {
    array(out, 11);
    text(out, m.name.as_str());
    text(out, m.unit.as_str());
    uint(out, m.kind.code());
    uint(out, m.count);
    uint(out, m.sum);
    uint(out, m.min);
    uint(out, m.max);
    int(out, Int::from_i64(m.last));
    uint(out, m.hits);
    uint(out, m.total);
    match &m.dist {
        Some(d) => encode_dist(out, d),
        None => null(out),
    }
}

fn write_custom_snapshot<A: Allocator, B: Allocator>(out: &mut Vec<u8, B>, snap: &CustomSnapshot<A>) {
    array(out, 5);
    array(out, Cast::<usize, u64>::widen(snap.metrics.len()));
    for metric in snap.metrics.iter() {
        write_custom_metric(out, metric);
    }
    array(out, Cast::<usize, u64>::widen(snap.marks.len()));
    for mark in snap.marks.iter() {
        array(out, 3);
        uint(out, mark.at_ns);
        text(out, mark.tag.as_str());
        text(out, mark.note.as_str());
    }
    uint(out, snap.dropped_marks);
    uint(out, snap.overflow_metrics);
    write_opt_jit(out, snap.jit);
}

fn write_profile_summary<A: Allocator, B: Allocator>(out: &mut Vec<u8, B>, summary: &ProfileSummary<A>) {
    array(out, 9);
    uint(out, summary.wall_ns);
    uint(out, summary.cpu_ns);
    uint(out, u64::from(summary.workers));

    array(out, Cast::<usize, u64>::widen(summary.top_spans.len()));
    for s in summary.top_spans.iter() {
        array(out, 4);
        text(out, s.path.as_str());
        uint(out, s.count);
        uint(out, s.wall_ns);
        uint(out, s.wall_most_ns);
    }

    array(out, Cast::<usize, u64>::widen(summary.top_waits.len()));
    for w in summary.top_waits.iter() {
        array(out, 6);
        text(out, w.name.as_str());
        uint(out, w.count);
        uint(out, w.total_ns);
        uint(out, w.p50_ns);
        uint(out, w.p99_ns);
        uint(out, w.max_ns);
    }

    array(out, Cast::<usize, u64>::widen(summary.effects.len()));
    for e in summary.effects.iter() {
        array(out, 6);
        text(out, e.kind.as_str());
        boolean(out, e.is_sync);
        uint(out, e.calls);
        uint(out, e.bytes);
        uint(out, e.total_ns);
        uint(out, e.max_ns);
    }

    array(out, Cast::<usize, u64>::widen(summary.top_sites.len()));
    for s in summary.top_sites.iter() {
        array(out, 3);
        text(out, s.site.as_str());
        uint(out, s.allocs);
        uint(out, s.bytes);
    }

    write_opt_jit(out, summary.jit);
    write_custom_snapshot(out, &summary.custom);
}

fn write_advice_list<A: Allocator, B: Allocator>(out: &mut Vec<u8, B>, items: &[Advice<A>]) {
    array(out, Cast::<usize, u64>::widen(items.len()));
    for item in items {
        array(out, 6);
        uint(out, item.severity.code());
        uint(out, item.category.code());
        text(out, item.subject.as_str());
        uint(out, u64::from(item.impact_pct));
        text(out, item.summary.as_str());
        text(out, item.suggestion.as_str());
    }
}

fn write_stored_snapshot<A: Allocator, B: Allocator>(out: &mut Vec<u8, B>, snap: &StoredSnapshot<A>) {
    array(out, 8);
    uint(out, SNAPSHOT_VERSION);
    uint(out, snap.id);
    uint(out, snap.captured_unix_secs);
    write_process_meta(out, &snap.meta);
    uint(out, snap.level.code());
    boolean(out, snap.sampler_enabled);
    write_profile_summary(out, &snap.summary);
    write_advice_list(out, &snap.advice);
}

/// Encode a [`StoredSnapshot`] into deterministic CBOR (shared by live RPC and `.cbor` files).
pub fn encode_snapshot_in<A: Allocator, B: Allocator>(snap: &StoredSnapshot<A>, alloc: B) -> Vec<u8, B> {
    let mut out = Vec::new_in(alloc);
    write_stored_snapshot(&mut out, snap);
    out
}

/// Encode an [`RpcRequest`] into deterministic CBOR.
pub fn encode_request_in<A: Allocator, B: Allocator>(req: &RpcRequest<A>, alloc: B) -> Vec<u8, B> {
    let mut out = Vec::new_in(alloc);
    match req {
        RpcRequest::Status => {
            array(&mut out, 2);
            uint(&mut out, RPC_VERSION);
            uint(&mut out, 0);
        }
        RpcRequest::SetProfiling { enabled, level, sampler } => {
            array(&mut out, 5);
            uint(&mut out, RPC_VERSION);
            uint(&mut out, 1);
            boolean(&mut out, *enabled);
            match level {
                Some(l) => uint(&mut out, l.code()),
                None => null(&mut out),
            }
            match sampler {
                Some(s) => boolean(&mut out, *s),
                None => null(&mut out),
            }
        }
        RpcRequest::Snapshot { reset, include_advice } => {
            array(&mut out, 4);
            uint(&mut out, RPC_VERSION);
            uint(&mut out, 2);
            boolean(&mut out, *reset);
            boolean(&mut out, *include_advice);
        }
        RpcRequest::ListSnapshots { limit } => {
            array(&mut out, 3);
            uint(&mut out, RPC_VERSION);
            uint(&mut out, 3);
            uint(&mut out, u64::from(*limit));
        }
        RpcRequest::GetSnapshot { id } => {
            array(&mut out, 3);
            uint(&mut out, RPC_VERSION);
            uint(&mut out, 4);
            uint(&mut out, *id);
        }
        RpcRequest::Analyze { id } => {
            array(&mut out, 3);
            uint(&mut out, RPC_VERSION);
            uint(&mut out, 5);
            match id {
                Some(id) => uint(&mut out, *id),
                None => null(&mut out),
            }
        }
        RpcRequest::Annotate { tag, note } => {
            array(&mut out, 4);
            uint(&mut out, RPC_VERSION);
            uint(&mut out, 6);
            text(&mut out, tag.as_str());
            text(&mut out, note.as_str());
        }
    }
    out
}

/// Encode an [`RpcResponse`] into deterministic CBOR.
pub fn encode_response_in<A: Allocator, B: Allocator>(resp: &RpcResponse<A>, alloc: B) -> Vec<u8, B> {
    let mut out = Vec::new_in(alloc);
    match resp {
        RpcResponse::Status(reply) => {
            array(&mut out, 3);
            uint(&mut out, RPC_VERSION);
            uint(&mut out, 0);
            array(&mut out, 7);
            write_process_meta(&mut out, &reply.meta);
            boolean(&mut out, reply.profiling_enabled);
            uint(&mut out, reply.level.code());
            boolean(&mut out, reply.sampler_enabled);
            uint(&mut out, reply.generation);
            uint(&mut out, u64::from(reply.custom_metrics));
            uint(&mut out, u64::from(reply.snapshots_kept));
        }
        RpcResponse::ProfilingSet { enabled, level, sampler, generation } => {
            array(&mut out, 6);
            uint(&mut out, RPC_VERSION);
            uint(&mut out, 1);
            boolean(&mut out, *enabled);
            uint(&mut out, level.code());
            boolean(&mut out, *sampler);
            uint(&mut out, *generation);
        }
        RpcResponse::Snapshot(snap) => {
            array(&mut out, 3);
            uint(&mut out, RPC_VERSION);
            uint(&mut out, 2);
            write_stored_snapshot(&mut out, snap);
        }
        RpcResponse::Snapshots(items) => {
            array(&mut out, 3);
            uint(&mut out, RPC_VERSION);
            uint(&mut out, 3);
            array(&mut out, Cast::<usize, u64>::widen(items.len()));
            for item in items.iter() {
                array(&mut out, 6);
                uint(&mut out, item.id);
                uint(&mut out, item.captured_unix_secs);
                text(&mut out, item.program.as_str());
                uint(&mut out, item.mode.code());
                uint(&mut out, item.wall_ns);
                match &item.top_advice {
                    Some(adv) => text(&mut out, adv.as_str()),
                    None => null(&mut out),
                }
            }
        }
        RpcResponse::Analysis { snapshot_id, advice } => {
            array(&mut out, 4);
            uint(&mut out, RPC_VERSION);
            uint(&mut out, 4);
            uint(&mut out, *snapshot_id);
            write_advice_list(&mut out, advice);
        }
        RpcResponse::Annotated { at_ns } => {
            array(&mut out, 3);
            uint(&mut out, RPC_VERSION);
            uint(&mut out, 5);
            uint(&mut out, *at_ns);
        }
        RpcResponse::Error { code, message } => {
            array(&mut out, 4);
            uint(&mut out, RPC_VERSION);
            uint(&mut out, 6);
            uint(&mut out, u64::from(*code));
            text(&mut out, message.as_str());
        }
    }
    out
}

// ---- Deterministic CBOR decoding helpers ----------------------------------------------------

struct CborDec<'a, A: Allocator> {
    dec: Decoder<'a, A>,
}

impl<'a, A: Allocator> CborDec<'a, A> {
    fn new(bytes: &'a [u8], alloc: A) -> Result<CborDec<'a, A>, RpcError> {
        let limits = Limits { most_bytes: MAX_RPC_FRAME_BYTES, most_depth: MAX_DECODE_DEPTH };
        Ok(CborDec { dec: Decoder::new_in(bytes, limits, alloc)? })
    }

    fn next_event(&mut self) -> Result<Event<'a>, RpcError> {
        match self.dec.next()? {
            Some(item) => Ok(item.event),
            None => Err(RpcError::Cbor(blaze_cbor::Error {
                at: self.dec.at(),
                why: blaze_cbor::why::END_AT_VALUE,
            })),
        }
    }

    fn finish(&mut self) -> Result<(), RpcError> {
        match self.dec.next()? {
            None => Ok(()),
            Some(item) => Err(RpcError::Cbor(blaze_cbor::Error {
                at: item.at,
                why: blaze_cbor::why::BYTES_AFTER,
            })),
        }
    }

    fn start_array_exact(&mut self, expected: usize, what: &'static str) -> Result<(), RpcError> {
        let Event::StartList { len } = self.next_event()? else {
            return Err(RpcError::InvalidValue { what });
        };
        if len != expected {
            return Err(RpcError::InvalidValue { what });
        }
        Ok(())
    }

    fn start_array_bounded(&mut self, max: usize, what: &'static str) -> Result<usize, RpcError> {
        let Event::StartList { len } = self.next_event()? else {
            return Err(RpcError::InvalidValue { what });
        };
        if len > max {
            return Err(RpcError::InvalidValue { what });
        }
        Ok(len)
    }

    fn opt_array_exact(&mut self, expected: usize, what: &'static str) -> Result<bool, RpcError> {
        let event = self.next_event()?;
        if let Event::Null = event {
            return Ok(false);
        }
        let Event::StartList { len } = event else {
            return Err(RpcError::InvalidValue { what });
        };
        if len != expected {
            return Err(RpcError::InvalidValue { what });
        }
        Ok(true)
    }

    fn opt_array_bounded(&mut self, max: usize, what: &'static str) -> Result<Option<usize>, RpcError> {
        let event = self.next_event()?;
        if let Event::Null = event {
            return Ok(None);
        }
        let Event::StartList { len } = event else {
            return Err(RpcError::InvalidValue { what });
        };
        if len > max {
            return Err(RpcError::InvalidValue { what });
        }
        Ok(Some(len))
    }

    fn end_array(&mut self) -> Result<(), RpcError> {
        let Event::EndList = self.next_event()? else {
            return Err(RpcError::InvalidValue { what: "array end" });
        };
        Ok(())
    }

    fn u64(&mut self) -> Result<u64, RpcError> {
        let Event::Int(n) = self.next_event()? else {
            return Err(RpcError::InvalidValue { what: "u64" });
        };
        n.as_u64().ok_or(RpcError::InvalidValue { what: "u64" })
    }

    fn opt_u64(&mut self) -> Result<Option<u64>, RpcError> {
        let event = self.next_event()?;
        if let Event::Null = event {
            return Ok(None);
        }
        let Event::Int(n) = event else {
            return Err(RpcError::InvalidValue { what: "optional u64" });
        };
        n.as_u64().map(Some).ok_or(RpcError::InvalidValue { what: "optional u64" })
    }

    fn u32(&mut self) -> Result<u32, RpcError> {
        u32::try_from(self.u64()?).map_err(|_| RpcError::InvalidValue { what: "u32" })
    }

    fn u8(&mut self) -> Result<u8, RpcError> {
        u8::try_from(self.u64()?).map_err(|_| RpcError::InvalidValue { what: "u8" })
    }

    fn i64(&mut self) -> Result<i64, RpcError> {
        let Event::Int(n) = self.next_event()? else {
            return Err(RpcError::InvalidValue { what: "i64" });
        };
        n.as_i64().ok_or(RpcError::InvalidValue { what: "i64" })
    }

    fn bool(&mut self) -> Result<bool, RpcError> {
        let Event::Bool(b) = self.next_event()? else {
            return Err(RpcError::InvalidValue { what: "bool" });
        };
        Ok(b)
    }

    fn opt_bool(&mut self) -> Result<Option<bool>, RpcError> {
        let event = self.next_event()?;
        if let Event::Null = event {
            return Ok(None);
        }
        let Event::Bool(b) = event else {
            return Err(RpcError::InvalidValue { what: "optional bool" });
        };
        Ok(Some(b))
    }

    fn string_in<B: Allocator>(&mut self, max: usize, what: &'static str, alloc: B) -> Result<String<B>, RpcError> {
        let Event::Text(s) = self.next_event()? else {
            return Err(RpcError::InvalidValue { what });
        };
        if s.len() > max {
            return Err(RpcError::InvalidValue { what });
        }
        Ok(String::from_str_in(s, alloc))
    }

    fn opt_string_in<B: Allocator>(
        &mut self,
        max: usize,
        what: &'static str,
        alloc: B,
    ) -> Result<Option<String<B>>, RpcError> {
        let event = self.next_event()?;
        if let Event::Null = event {
            return Ok(None);
        }
        let Event::Text(s) = event else {
            return Err(RpcError::InvalidValue { what });
        };
        if s.len() > max {
            return Err(RpcError::InvalidValue { what });
        }
        Ok(Some(String::from_str_in(s, alloc)))
    }
}

fn read_level<A: Allocator>(d: &mut CborDec<'_, A>) -> Result<Level, RpcError> {
    Level::from_code(d.u64()?).ok_or(RpcError::InvalidValue { what: "Level" })
}

fn read_opt_level<A: Allocator>(d: &mut CborDec<'_, A>) -> Result<Option<Level>, RpcError> {
    match d.opt_u64()? {
        None => Ok(None),
        Some(code) => Level::from_code(code).map(Some).ok_or(RpcError::InvalidValue { what: "Level" }),
    }
}

fn read_exec_mode<A: Allocator>(d: &mut CborDec<'_, A>) -> Result<ExecMode, RpcError> {
    ExecMode::from_code(d.u64()?).ok_or(RpcError::InvalidValue { what: "ExecMode" })
}

fn read_process_meta<A: Allocator + Copy>(d: &mut CborDec<'_, A>, alloc: A) -> Result<ProcessMeta<A>, RpcError> {
    d.start_array_exact(5, "ProcessMeta")?;
    let pid = d.u32()?;
    let program = d.string_in(MAX_DECODE_TEXT_BYTES, "ProcessMeta.program", alloc)?;
    let mode = read_exec_mode(d)?;
    let started_unix_secs = d.u64()?;
    let uptime_ns = d.u64()?;
    d.end_array()?;
    Ok(ProcessMeta { pid, program, mode, started_unix_secs, uptime_ns })
}

fn read_opt_jit<A: Allocator>(d: &mut CborDec<'_, A>) -> Result<Option<JitStats>, RpcError> {
    if !d.opt_array_exact(7, "JitStats")? {
        return Ok(None);
    }
    let compiled_fns = d.u64()?;
    let compile_ns = d.u64()?;
    let tier2_fns = d.u64()?;
    let tier2_ns = d.u64()?;
    let exec_ns = d.u64()?;
    let cache_hits = d.u64()?;
    let cache_misses = d.u64()?;
    d.end_array()?;
    Ok(Some(JitStats { compiled_fns, compile_ns, tier2_fns, tier2_ns, exec_ns, cache_hits, cache_misses }))
}

fn read_opt_dist<A: Allocator>(d: &mut CborDec<'_, A>) -> Result<Option<Dist>, RpcError> {
    let Some(len) = d.opt_array_bounded(BUCKETS, "Dist")? else {
        return Ok(None);
    };
    let mut buckets = [0u64; BUCKETS];
    for _ in 0..len {
        d.start_array_exact(2, "Dist bucket pair")?;
        let idx = d.u64()?;
        let count = d.u64()?;
        d.end_array()?;
        if idx >= Cast::<usize, u64>::widen(BUCKETS) {
            return Err(RpcError::InvalidValue { what: "Dist bucket index" });
        }
        buckets[Cast::<u64, usize>::truncate(idx)] = count;
    }
    d.end_array()?;
    Ok(Some(Dist::from_buckets(buckets)))
}

fn read_custom_snapshot<A: Allocator + Copy>(d: &mut CborDec<'_, A>, alloc: A) -> Result<CustomSnapshot<A>, RpcError> {
    d.start_array_exact(5, "CustomSnapshot")?;

    let mlen = d.start_array_bounded(MAX_DECODE_ROWS, "CustomSnapshot.metrics")?;
    let mut metrics = Vec::with_capacity_in(mlen, alloc);
    for _ in 0..mlen {
        d.start_array_exact(11, "CustomMetric")?;
        let name = d.string_in(MAX_DECODE_TEXT_BYTES, "CustomMetric.name", alloc)?;
        let unit = d.string_in(MAX_DECODE_TEXT_BYTES, "CustomMetric.unit", alloc)?;
        let kind = MetricKind::from_code(d.u64()?).ok_or(RpcError::InvalidValue { what: "MetricKind" })?;
        let count = d.u64()?;
        let sum = d.u64()?;
        let min = d.u64()?;
        let max = d.u64()?;
        let last = d.i64()?;
        let hits = d.u64()?;
        let total = d.u64()?;
        let dist = read_opt_dist(d)?;
        d.end_array()?;
        metrics.push(CustomMetric { name, unit, kind, count, sum, min, max, last, hits, total, dist });
    }
    d.end_array()?;

    let mark_len = d.start_array_bounded(MAX_DECODE_ROWS, "CustomSnapshot.marks")?;
    let mut marks = Vec::with_capacity_in(mark_len, alloc);
    for _ in 0..mark_len {
        d.start_array_exact(3, "Mark")?;
        let at_ns = d.u64()?;
        let tag = d.string_in(MAX_DECODE_TEXT_BYTES, "Mark.tag", alloc)?;
        let note = d.string_in(MAX_DECODE_TEXT_BYTES, "Mark.note", alloc)?;
        d.end_array()?;
        marks.push(Mark { at_ns, tag, note });
    }
    d.end_array()?;

    let dropped_marks = d.u64()?;
    let overflow_metrics = d.u64()?;
    let jit = read_opt_jit(d)?;
    d.end_array()?;
    Ok(CustomSnapshot { metrics, marks, dropped_marks, overflow_metrics, jit })
}

fn read_profile_summary<A: Allocator + Copy>(d: &mut CborDec<'_, A>, alloc: A) -> Result<ProfileSummary<A>, RpcError> {
    d.start_array_exact(9, "ProfileSummary")?;
    let wall_ns = d.u64()?;
    let cpu_ns = d.u64()?;
    let workers = d.u32()?;

    let slen = d.start_array_bounded(MAX_DECODE_ROWS, "ProfileSummary.top_spans")?;
    let mut top_spans = Vec::with_capacity_in(slen, alloc);
    for _ in 0..slen {
        d.start_array_exact(4, "SpanSummary")?;
        let path = d.string_in(MAX_DECODE_TEXT_BYTES, "SpanSummary.path", alloc)?;
        let count = d.u64()?;
        let span_wall_ns = d.u64()?;
        let wall_most_ns = d.u64()?;
        d.end_array()?;
        top_spans.push(SpanSummary { path, count, wall_ns: span_wall_ns, wall_most_ns });
    }
    d.end_array()?;

    let wlen = d.start_array_bounded(MAX_DECODE_ROWS, "ProfileSummary.top_waits")?;
    let mut top_waits = Vec::with_capacity_in(wlen, alloc);
    for _ in 0..wlen {
        d.start_array_exact(6, "WaitSummary")?;
        let name = d.string_in(MAX_DECODE_TEXT_BYTES, "WaitSummary.name", alloc)?;
        let count = d.u64()?;
        let total_ns = d.u64()?;
        let p50_ns = d.u64()?;
        let p99_ns = d.u64()?;
        let max_ns = d.u64()?;
        d.end_array()?;
        top_waits.push(WaitSummary { name, count, total_ns, p50_ns, p99_ns, max_ns });
    }
    d.end_array()?;

    let elen = d.start_array_bounded(MAX_DECODE_ROWS, "ProfileSummary.effects")?;
    let mut effects = Vec::with_capacity_in(elen, alloc);
    for _ in 0..elen {
        d.start_array_exact(6, "EffectSummary")?;
        let kind = d.string_in(MAX_DECODE_TEXT_BYTES, "EffectSummary.kind", alloc)?;
        let is_sync = d.bool()?;
        let calls = d.u64()?;
        let bytes = d.u64()?;
        let total_ns = d.u64()?;
        let max_ns = d.u64()?;
        d.end_array()?;
        effects.push(EffectSummary { kind, is_sync, calls, bytes, total_ns, max_ns });
    }
    d.end_array()?;

    let sitelen = d.start_array_bounded(MAX_DECODE_ROWS, "ProfileSummary.top_sites")?;
    let mut top_sites = Vec::with_capacity_in(sitelen, alloc);
    for _ in 0..sitelen {
        d.start_array_exact(3, "SiteSummary")?;
        let site = d.string_in(MAX_DECODE_TEXT_BYTES, "SiteSummary.site", alloc)?;
        let allocs = d.u64()?;
        let bytes = d.u64()?;
        d.end_array()?;
        top_sites.push(SiteSummary { site, allocs, bytes });
    }
    d.end_array()?;

    let jit = read_opt_jit(d)?;
    let custom = read_custom_snapshot(d, alloc)?;
    d.end_array()?;
    Ok(ProfileSummary { wall_ns, cpu_ns, workers, top_spans, top_waits, effects, top_sites, jit, custom })
}

fn read_advice_list<A: Allocator + Copy>(d: &mut CborDec<'_, A>, alloc: A) -> Result<Vec<Advice<A>, A>, RpcError> {
    let len = d.start_array_bounded(MAX_DECODE_ROWS, "Advice list")?;
    let mut out = Vec::with_capacity_in(len, alloc);
    for _ in 0..len {
        d.start_array_exact(6, "Advice")?;
        let severity = Severity::from_code(d.u64()?).ok_or(RpcError::InvalidValue { what: "Severity" })?;
        let category = Category::from_code(d.u64()?).ok_or(RpcError::InvalidValue { what: "Category" })?;
        let subject = d.string_in(MAX_DECODE_TEXT_BYTES, "Advice.subject", alloc)?;
        let impact_pct = d.u8()?;
        if impact_pct > 100 {
            return Err(RpcError::InvalidValue { what: "Advice.impact_pct" });
        }
        let summary = d.string_in(MAX_DECODE_TEXT_BYTES, "Advice.summary", alloc)?;
        let suggestion = d.string_in(MAX_DECODE_TEXT_BYTES, "Advice.suggestion", alloc)?;
        d.end_array()?;
        out.push(Advice { severity, category, subject, impact_pct, summary, suggestion });
    }
    d.end_array()?;
    Ok(out)
}

fn read_stored_snapshot<A: Allocator + Copy>(d: &mut CborDec<'_, A>, alloc: A) -> Result<StoredSnapshot<A>, RpcError> {
    d.start_array_exact(8, "StoredSnapshot")?;
    let version = d.u64()?;
    if version != SNAPSHOT_VERSION {
        return Err(RpcError::UnsupportedVersion { got: version, expected: SNAPSHOT_VERSION });
    }
    let id = d.u64()?;
    let captured_unix_secs = d.u64()?;
    let meta = read_process_meta(d, alloc)?;
    let level = read_level(d)?;
    let sampler_enabled = d.bool()?;
    let summary = read_profile_summary(d, alloc)?;
    let advice = read_advice_list(d, alloc)?;
    d.end_array()?;
    Ok(StoredSnapshot { id, captured_unix_secs, meta, level, sampler_enabled, summary, advice })
}

/// Decode a deterministic CBOR [`StoredSnapshot`] (live RPC or `.cbor` archive file).
pub fn decode_snapshot_in<A: Allocator + Copy>(bytes: &[u8], alloc: A) -> Result<StoredSnapshot<A>, RpcError> {
    let mut d = CborDec::new(bytes, alloc)?;
    let snap = read_stored_snapshot(&mut d, alloc)?;
    d.finish()?;
    Ok(snap)
}

/// Decode a deterministic CBOR [`RpcRequest`].
pub fn decode_request_in<A: Allocator + Copy>(bytes: &[u8], alloc: A) -> Result<RpcRequest<A>, RpcError> {
    let mut d = CborDec::new(bytes, alloc)?;
    let outer_len = d.start_array_bounded(8, "RpcRequest")?;
    if outer_len < 2 {
        return Err(RpcError::InvalidValue { what: "RpcRequest length" });
    }
    let version = d.u64()?;
    if version != RPC_VERSION {
        return Err(RpcError::UnsupportedVersion { got: version, expected: RPC_VERSION });
    }
    let tag = d.u64()?;
    let req = match tag {
        0 => {
            if outer_len != 2 {
                return Err(RpcError::InvalidValue { what: "Status request length" });
            }
            RpcRequest::Status
        }
        1 => {
            if outer_len != 5 {
                return Err(RpcError::InvalidValue { what: "SetProfiling request length" });
            }
            let enabled = d.bool()?;
            let level = read_opt_level(&mut d)?;
            let sampler = d.opt_bool()?;
            RpcRequest::SetProfiling { enabled, level, sampler }
        }
        2 => {
            if outer_len != 4 {
                return Err(RpcError::InvalidValue { what: "Snapshot request length" });
            }
            let reset = d.bool()?;
            let include_advice = d.bool()?;
            RpcRequest::Snapshot { reset, include_advice }
        }
        3 => {
            if outer_len != 3 {
                return Err(RpcError::InvalidValue { what: "ListSnapshots request length" });
            }
            let limit = d.u32()?;
            RpcRequest::ListSnapshots { limit }
        }
        4 => {
            if outer_len != 3 {
                return Err(RpcError::InvalidValue { what: "GetSnapshot request length" });
            }
            let id = d.u64()?;
            RpcRequest::GetSnapshot { id }
        }
        5 => {
            if outer_len != 3 {
                return Err(RpcError::InvalidValue { what: "Analyze request length" });
            }
            let id = d.opt_u64()?;
            RpcRequest::Analyze { id }
        }
        6 => {
            if outer_len != 4 {
                return Err(RpcError::InvalidValue { what: "Annotate request length" });
            }
            let tag = d.string_in(MAX_DECODE_TEXT_BYTES, "Annotate.tag", alloc)?;
            let note = d.string_in(MAX_DECODE_TEXT_BYTES, "Annotate.note", alloc)?;
            RpcRequest::Annotate { tag, note }
        }
        _ => return Err(RpcError::InvalidValue { what: "RpcRequest tag" }),
    };
    d.end_array()?;
    d.finish()?;
    Ok(req)
}

/// Decode a deterministic CBOR [`RpcResponse`].
pub fn decode_response_in<A: Allocator + Copy>(bytes: &[u8], alloc: A) -> Result<RpcResponse<A>, RpcError> {
    let mut d = CborDec::new(bytes, alloc)?;
    let outer_len = d.start_array_bounded(8, "RpcResponse")?;
    if outer_len < 2 {
        return Err(RpcError::InvalidValue { what: "RpcResponse length" });
    }
    let version = d.u64()?;
    if version != RPC_VERSION {
        return Err(RpcError::UnsupportedVersion { got: version, expected: RPC_VERSION });
    }
    let tag = d.u64()?;
    let resp = match tag {
        0 => {
            if outer_len != 3 {
                return Err(RpcError::InvalidValue { what: "Status response length" });
            }
            d.start_array_exact(7, "StatusReply")?;
            let meta = read_process_meta(&mut d, alloc)?;
            let profiling_enabled = d.bool()?;
            let level = read_level(&mut d)?;
            let sampler_enabled = d.bool()?;
            let generation = d.u64()?;
            let custom_metrics = d.u32()?;
            let snapshots_kept = d.u32()?;
            d.end_array()?;
            RpcResponse::Status(StatusReply {
                meta,
                profiling_enabled,
                level,
                sampler_enabled,
                generation,
                custom_metrics,
                snapshots_kept,
            })
        }
        1 => {
            if outer_len != 6 {
                return Err(RpcError::InvalidValue { what: "ProfilingSet response length" });
            }
            let enabled = d.bool()?;
            let level = read_level(&mut d)?;
            let sampler = d.bool()?;
            let generation = d.u64()?;
            RpcResponse::ProfilingSet { enabled, level, sampler, generation }
        }
        2 => {
            if outer_len != 3 {
                return Err(RpcError::InvalidValue { what: "Snapshot response length" });
            }
            let snap = read_stored_snapshot(&mut d, alloc)?;
            RpcResponse::Snapshot(snap)
        }
        3 => {
            if outer_len != 3 {
                return Err(RpcError::InvalidValue { what: "Snapshots response length" });
            }
            let len = d.start_array_bounded(MAX_DECODE_ROWS, "Snapshots list")?;
            let mut items = Vec::with_capacity_in(len, alloc);
            for _ in 0..len {
                d.start_array_exact(6, "SnapshotMeta")?;
                let id = d.u64()?;
                let captured_unix_secs = d.u64()?;
                let program = d.string_in(MAX_DECODE_TEXT_BYTES, "SnapshotMeta.program", alloc)?;
                let mode = read_exec_mode(&mut d)?;
                let wall_ns = d.u64()?;
                let top_advice = d.opt_string_in(MAX_DECODE_TEXT_BYTES, "SnapshotMeta.top_advice", alloc)?;
                d.end_array()?;
                items.push(SnapshotMeta { id, captured_unix_secs, program, mode, wall_ns, top_advice });
            }
            d.end_array()?;
            RpcResponse::Snapshots(items)
        }
        4 => {
            if outer_len != 4 {
                return Err(RpcError::InvalidValue { what: "Analysis response length" });
            }
            let snapshot_id = d.u64()?;
            let advice = read_advice_list(&mut d, alloc)?;
            RpcResponse::Analysis { snapshot_id, advice }
        }
        5 => {
            if outer_len != 3 {
                return Err(RpcError::InvalidValue { what: "Annotated response length" });
            }
            let at_ns = d.u64()?;
            RpcResponse::Annotated { at_ns }
        }
        6 => {
            if outer_len != 4 {
                return Err(RpcError::InvalidValue { what: "Error response length" });
            }
            let code = d.u32()?;
            let message = d.string_in(MAX_DECODE_TEXT_BYTES, "Error.message", alloc)?;
            RpcResponse::Error { code, message }
        }
        _ => return Err(RpcError::InvalidValue { what: "RpcResponse tag" }),
    };
    d.end_array()?;
    d.finish()?;
    Ok(resp)
}

// ---- Human text & JSON formatting -----------------------------------------------------------

/// Format a [`StoredSnapshot`] as clean, scannable plain text.
pub fn format_snapshot_text_into<A: Allocator>(snap: &StoredSnapshot<A>, out: &mut impl fmt::Write) -> fmt::Result {
    writeln!(
        out,
        "snapshot #{}: {} (pid {}, mode {}, level {}, sampler {}, uptime {})",
        snap.id,
        snap.meta.program.as_str(),
        snap.meta.pid,
        snap.meta.mode.name(),
        snap.level.name(),
        if snap.sampler_enabled { "on" } else { "off" },
        Ns(snap.meta.uptime_ns)
    )?;
    let s = &snap.summary;
    writeln!(out, "summary: wall {}, cpu {}, workers {}", Ns(s.wall_ns), Ns(s.cpu_ns), s.workers)?;
    for span in s.top_spans.iter() {
        writeln!(
            out,
            "  span {}: {}x {} (max {})",
            span.path.as_str(),
            Grouped(span.count),
            Ns(span.wall_ns),
            Ns(span.wall_most_ns)
        )?;
    }
    for wait in s.top_waits.iter() {
        writeln!(
            out,
            "  wait `{}`: {}x {} (p50 {}, p99 {}, max {})",
            wait.name.as_str(),
            Grouped(wait.count),
            Ns(wait.total_ns),
            Ns(wait.p50_ns),
            Ns(wait.p99_ns),
            Ns(wait.max_ns)
        )?;
    }
    for eff in s.effects.iter() {
        writeln!(
            out,
            "  {} {}: {}x {} {}",
            if eff.is_sync { "sync" } else { "effect" },
            eff.kind.as_str(),
            Grouped(eff.calls),
            Ns(eff.total_ns),
            Bytes(eff.bytes)
        )?;
    }
    for site in s.top_sites.iter() {
        writeln!(out, "  site `{}`: {} allocs {}", site.site.as_str(), Grouped(site.allocs), Bytes(site.bytes))?;
    }
    if let Some(jit) = s.jit {
        writeln!(
            out,
            "  jit: {} fns ({} compile, {} tier2 in {}), exec {}, cache {}/{}",
            Grouped(jit.compiled_fns),
            Ns(jit.compile_ns),
            Grouped(jit.tier2_fns),
            Ns(jit.tier2_ns),
            Ns(jit.exec_ns),
            Grouped(jit.cache_hits),
            Grouped(jit.cache_hits.saturating_add(jit.cache_misses))
        )?;
    }
    for m in s.custom.metrics.iter() {
        match m.kind {
            MetricKind::Counter => {
                writeln!(out, "  metric {} (counter): sum {} ({} updates)", m.name.as_str(), Grouped(m.sum), Grouped(m.count))?;
            }
            MetricKind::Gauge => {
                writeln!(out, "  metric {} (gauge): {}", m.name.as_str(), m.last)?;
            }
            MetricKind::Ratio => {
                writeln!(
                    out,
                    "  metric {} (ratio): {}/{} ({}%)",
                    m.name.as_str(),
                    Grouped(m.hits),
                    Grouped(m.total),
                    m.hit_rate_pct().unwrap_or(0)
                )?;
            }
            MetricKind::Timer => {
                writeln!(
                    out,
                    "  metric {} (timer): {}x avg {} max {}",
                    m.name.as_str(),
                    Grouped(m.count),
                    Ns(m.avg().unwrap_or(0)),
                    Ns(m.max)
                )?;
            }
            MetricKind::Hist => {
                if m.unit.is_empty() {
                    writeln!(
                        out,
                        "  metric {} (hist): {}x avg {} max {}",
                        m.name.as_str(),
                        Grouped(m.count),
                        Grouped(m.avg().unwrap_or(0)),
                        Grouped(m.max)
                    )?;
                } else {
                    writeln!(
                        out,
                        "  metric {} (hist {}): {}x avg {} max {}",
                        m.name.as_str(),
                        m.unit.as_str(),
                        Grouped(m.count),
                        Grouped(m.avg().unwrap_or(0)),
                        Grouped(m.max)
                    )?;
                }
            }
        }
    }
    for mark in s.custom.marks.iter() {
        writeln!(out, "  mark @{}: [{}] {}", Ns(mark.at_ns), mark.tag.as_str(), mark.note.as_str())?;
    }
    format_advice_into(&snap.advice, out)
}

fn write_json_str(out: &mut impl fmt::Write, s: &str) -> fmt::Result {
    out.write_char('"')?;
    for ch in s.chars() {
        match ch {
            '"' => out.write_str("\\\"")?,
            '\\' => out.write_str("\\\\")?,
            '\u{08}' => out.write_str("\\b")?,
            '\u{0c}' => out.write_str("\\f")?,
            '\n' => out.write_str("\\n")?,
            '\r' => out.write_str("\\r")?,
            '\t' => out.write_str("\\t")?,
            c if u32::from(c) < 0x20 => write!(out, "\\u{:04x}", u32::from(c))?,
            c => out.write_char(c)?,
        }
    }
    out.write_char('"')
}

fn write_jit_json(out: &mut impl fmt::Write, jit: Option<JitStats>) -> fmt::Result {
    match jit {
        None => out.write_str("null"),
        Some(j) => write!(
            out,
            "{{\"compiled_fns\":{},\"compile_ns\":{},\"tier2_fns\":{},\"tier2_ns\":{},\"exec_ns\":{},\"cache_hits\":{},\"cache_misses\":{}}}",
            j.compiled_fns, j.compile_ns, j.tier2_fns, j.tier2_ns, j.exec_ns, j.cache_hits, j.cache_misses
        ),
    }
}

/// Format a [`StoredSnapshot`] as strict RFC 8259 JSON for agents and `jq` without serde.
pub fn format_snapshot_json_into<A: Allocator>(snap: &StoredSnapshot<A>, out: &mut impl fmt::Write) -> fmt::Result {
    write!(out, "{{\"version\":{},\"id\":{},\"captured_unix_secs\":{},\"meta\":{{\"pid\":{},\"program\":", SNAPSHOT_VERSION, snap.id, snap.captured_unix_secs, snap.meta.pid)?;
    write_json_str(out, snap.meta.program.as_str())?;
    out.write_str(",\"mode\":")?;
    write_json_str(out, snap.meta.mode.name())?;
    write!(
        out,
        ",\"started_unix_secs\":{},\"uptime_ns\":{}}},\"level\":",
        snap.meta.started_unix_secs, snap.meta.uptime_ns
    )?;
    write_json_str(out, snap.level.name())?;
    write!(out, ",\"sampler_enabled\":{},\"summary\":{{", snap.sampler_enabled)?;

    let s = &snap.summary;
    write!(out, "\"wall_ns\":{},\"cpu_ns\":{},\"workers\":{},\"top_spans\":[", s.wall_ns, s.cpu_ns, s.workers)?;
    for (idx, span) in s.top_spans.iter().enumerate() {
        if idx > 0 {
            out.write_char(',')?;
        }
        out.write_str("{\"path\":")?;
        write_json_str(out, span.path.as_str())?;
        write!(out, ",\"count\":{},\"wall_ns\":{},\"wall_most_ns\":{}}}", span.count, span.wall_ns, span.wall_most_ns)?;
    }

    out.write_str("],\"top_waits\":[")?;
    for (idx, w) in s.top_waits.iter().enumerate() {
        if idx > 0 {
            out.write_char(',')?;
        }
        out.write_str("{\"name\":")?;
        write_json_str(out, w.name.as_str())?;
        write!(
            out,
            ",\"count\":{},\"total_ns\":{},\"p50_ns\":{},\"p99_ns\":{},\"max_ns\":{}}}",
            w.count, w.total_ns, w.p50_ns, w.p99_ns, w.max_ns
        )?;
    }

    out.write_str("],\"effects\":[")?;
    for (idx, e) in s.effects.iter().enumerate() {
        if idx > 0 {
            out.write_char(',')?;
        }
        out.write_str("{\"kind\":")?;
        write_json_str(out, e.kind.as_str())?;
        write!(
            out,
            ",\"is_sync\":{},\"calls\":{},\"bytes\":{},\"total_ns\":{},\"max_ns\":{}}}",
            e.is_sync, e.calls, e.bytes, e.total_ns, e.max_ns
        )?;
    }

    out.write_str("],\"top_sites\":[")?;
    for (idx, site) in s.top_sites.iter().enumerate() {
        if idx > 0 {
            out.write_char(',')?;
        }
        out.write_str("{\"site\":")?;
        write_json_str(out, site.site.as_str())?;
        write!(out, ",\"allocs\":{},\"bytes\":{}}}", site.allocs, site.bytes)?;
    }

    out.write_str("],\"jit\":")?;
    write_jit_json(out, s.jit)?;

    out.write_str(",\"custom\":{\"metrics\":[")?;
    for (idx, m) in s.custom.metrics.iter().enumerate() {
        if idx > 0 {
            out.write_char(',')?;
        }
        out.write_str("{\"name\":")?;
        write_json_str(out, m.name.as_str())?;
        out.write_str(",\"unit\":")?;
        write_json_str(out, m.unit.as_str())?;
        out.write_str(",\"kind\":")?;
        write_json_str(out, m.kind.name())?;
        write!(
            out,
            ",\"count\":{},\"sum\":{},\"min\":{},\"max\":{},\"last\":{},\"hits\":{},\"total\":{}}}",
            m.count, m.sum, m.min, m.max, m.last, m.hits, m.total
        )?;
    }
    out.write_str("],\"marks\":[")?;
    for (idx, mark) in s.custom.marks.iter().enumerate() {
        if idx > 0 {
            out.write_char(',')?;
        }
        write!(out, "{{\"at_ns\":{},\"tag\":", mark.at_ns)?;
        write_json_str(out, mark.tag.as_str())?;
        out.write_str(",\"note\":")?;
        write_json_str(out, mark.note.as_str())?;
        out.write_char('}')?;
    }
    write!(
        out,
        "],\"dropped_marks\":{},\"overflow_metrics\":{},\"jit\":",
        s.custom.dropped_marks, s.custom.overflow_metrics
    )?;
    write_jit_json(out, s.custom.jit)?;
    out.write_str("}},\"advice\":[")?;

    for (idx, adv) in snap.advice.iter().enumerate() {
        if idx > 0 {
            out.write_char(',')?;
        }
        out.write_str("{\"severity\":")?;
        write_json_str(out, adv.severity.name())?;
        out.write_str(",\"category\":")?;
        write_json_str(out, adv.category.name())?;
        out.write_str(",\"subject\":")?;
        write_json_str(out, adv.subject.as_str())?;
        write!(out, ",\"impact_pct\":{},\"summary\":", adv.impact_pct)?;
        write_json_str(out, adv.summary.as_str())?;
        out.write_str(",\"suggestion\":")?;
        write_json_str(out, adv.suggestion.as_str())?;
        out.write_char('}')?;
    }
    out.write_str("]}")
}

// ---- Sans-IO Stateful RPC Agent -------------------------------------------------------------

/// Sans-IO in-process telemetry RPC handler owning live profiling controls, a bounded snapshot
/// history ring ([`MAX_HISTORY`]), and a [`CustomRecorder`].
pub struct RpcAgent<A: Allocator + Copy> {
    alloc: A,
    control: ProfileControl,
    recorder: CustomRecorder<A>,
    history: Vec<StoredSnapshot<A>, A>,
    history_head: usize,
    next_id: u64,
}

impl<A: Allocator + Copy> RpcAgent<A> {
    /// Construct a new sans-IO agent with initial profiling state `control`.
    pub fn new_in(control: ProfileControl, alloc: A) -> RpcAgent<A> {
        RpcAgent {
            alloc,
            control,
            recorder: CustomRecorder::new_in(alloc),
            history: Vec::new_in(alloc),
            history_head: 0,
            next_id: 1,
        }
    }

    /// Live lock-free profiling control state inspected by worker threads.
    pub fn control(&self) -> &ProfileControl {
        &self.control
    }

    /// Borrow the attached custom metric & mark recorder.
    pub fn recorder(&self) -> &CustomRecorder<A> {
        &self.recorder
    }

    /// Mutably borrow the attached custom metric & mark recorder.
    pub fn recorder_mut(&mut self) -> &mut CustomRecorder<A> {
        &mut self.recorder
    }

    /// Number of historical snapshots currently retained in the ring buffer.
    pub fn snapshots_kept(&self) -> usize {
        self.history.len()
    }

    fn push_history(&mut self, snap: StoredSnapshot<A>) {
        if self.history.len() < MAX_HISTORY {
            self.history.push(snap);
        } else {
            self.history[self.history_head] = snap;
            self.history_head = (self.history_head + 1) % MAX_HISTORY;
        }
    }

    fn find_snapshot(&self, id: u64) -> Option<&StoredSnapshot<A>> {
        self.history.iter().find(|s| s.id == id)
    }

    fn latest_snapshot(&self) -> Option<&StoredSnapshot<A>> {
        if self.history.is_empty() {
            None
        } else if self.history.len() < MAX_HISTORY {
            self.history.last()
        } else {
            Some(&self.history[(self.history_head + MAX_HISTORY - 1) % MAX_HISTORY])
        }
    }

    fn build_summary<R: Allocator + Copy>(&self, uptime_ns: u64, report: Option<&Report<R>>) -> ProfileSummary<A> {
        let custom = self.recorder.snapshot_in(self.alloc);
        let jit = self.recorder.jit_stats();
        match report {
            Some(rep) => ProfileSummary::from_report_in(rep, Some(&custom), jit, self.alloc),
            None => ProfileSummary {
                wall_ns: uptime_ns,
                cpu_ns: 0,
                workers: 1,
                top_spans: Vec::new_in(self.alloc),
                top_waits: Vec::new_in(self.alloc),
                effects: Vec::new_in(self.alloc),
                top_sites: Vec::new_in(self.alloc),
                jit,
                custom,
            },
        }
    }

    /// Deterministically handle one [`RpcRequest`] with zero IO.
    pub fn handle_request(
        &mut self,
        meta: ProcessMeta<A>,
        now_unix_secs: u64,
        uptime_ns: u64,
        report: Option<&Report<A>>,
        req: RpcRequest<A>,
    ) -> RpcResponse<A> {
        self.handle_request_with_report(meta, now_unix_secs, uptime_ns, report, req)
    }

    /// Deterministically handle one [`RpcRequest`] accepting a [`Report`] backed by any allocator `R`.
    pub fn handle_request_with_report<R: Allocator + Copy>(
        &mut self,
        mut meta: ProcessMeta<A>,
        now_unix_secs: u64,
        uptime_ns: u64,
        report: Option<&Report<R>>,
        req: RpcRequest<A>,
    ) -> RpcResponse<A> {
        meta.uptime_ns = uptime_ns;
        match req {
            RpcRequest::Status => RpcResponse::Status(StatusReply {
                meta,
                profiling_enabled: self.control.is_enabled(),
                level: self.control.level(),
                sampler_enabled: self.control.sampler_enabled(),
                generation: self.control.generation(),
                custom_metrics: self.recorder.metric_count().trunc_u32(),
                snapshots_kept: self.history.len().trunc_u32(),
            }),
            RpcRequest::SetProfiling { enabled, level, sampler } => {
                let generation = self.control.set(enabled, level, sampler);
                RpcResponse::ProfilingSet {
                    enabled: self.control.is_enabled(),
                    level: self.control.level(),
                    sampler: self.control.sampler_enabled(),
                    generation,
                }
            }
            RpcRequest::Snapshot { reset, include_advice } => {
                let summary = self.build_summary(uptime_ns, report);
                if reset {
                    self.recorder.reset();
                }
                let advice = if include_advice {
                    analyze_in(&summary, self.alloc)
                } else {
                    Vec::new_in(self.alloc)
                };
                let id = self.next_id;
                self.next_id = self.next_id.wrapping_add(1).max(1);
                let snap = StoredSnapshot {
                    id,
                    captured_unix_secs: now_unix_secs,
                    meta,
                    level: self.control.level(),
                    sampler_enabled: self.control.sampler_enabled(),
                    summary,
                    advice,
                };
                self.push_history(snap.clone_in(self.alloc));
                RpcResponse::Snapshot(snap)
            }
            RpcRequest::ListSnapshots { limit } => {
                let cap = idx(limit).min(self.history.len());
                let mut items = Vec::with_capacity_in(cap, self.alloc);
                if cap > 0 {
                    let split = if self.history.len() < MAX_HISTORY { 0 } else { self.history_head };
                    let ordered = self.history[split..].iter().chain(self.history[..split].iter());
                    for snap in ordered.rev().take(cap) {
                        items.push(SnapshotMeta {
                            id: snap.id,
                            captured_unix_secs: snap.captured_unix_secs,
                            program: snap.meta.program.clone_in(self.alloc),
                            mode: snap.meta.mode,
                            wall_ns: snap.summary.wall_ns,
                            top_advice: snap.advice.first().map(|a| a.summary.clone_in(self.alloc)),
                        });
                    }
                }
                RpcResponse::Snapshots(items)
            }
            RpcRequest::GetSnapshot { id } => match self.find_snapshot(id) {
                Some(snap) => RpcResponse::Snapshot(snap.clone_in(self.alloc)),
                None => RpcResponse::Error {
                    code: ERR_NOT_FOUND,
                    message: format_in!(self.alloc, "snapshot #{id} not found"),
                },
            },
            RpcRequest::Analyze { id } => match id {
                Some(target_id) => match self.find_snapshot(target_id) {
                    Some(snap) => {
                        let advice = analyze_in(&snap.summary, self.alloc);
                        RpcResponse::Analysis { snapshot_id: target_id, advice }
                    }
                    None => RpcResponse::Error {
                        code: ERR_NOT_FOUND,
                        message: format_in!(self.alloc, "snapshot #{target_id} not found"),
                    },
                },
                None => match (report, self.latest_snapshot()) {
                    (None, Some(latest)) => {
                        let advice = analyze_in(&latest.summary, self.alloc);
                        RpcResponse::Analysis { snapshot_id: latest.id, advice }
                    }
                    (Some(_), _) | (None, None) => {
                        let summary = self.build_summary(uptime_ns, report);
                        let advice = analyze_in(&summary, self.alloc);
                        RpcResponse::Analysis { snapshot_id: 0, advice }
                    }
                },
            },
            RpcRequest::Annotate { tag, note } => {
                self.recorder.mark_owned(uptime_ns, tag, note);
                RpcResponse::Annotated { at_ns: uptime_ns }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use blaze_meter::{Call, Tally};

    use super::*;
    use crate::telemetry::{Brief, Cell, CellOpts, Exit, ReportOpts, SpanPath, Target, TelemetryPlant, WaitRec};

    fn sample_meta<A: Allocator + Copy>(alloc: A) -> ProcessMeta<A> {
        ProcessMeta {
            pid: 4242,
            program: String::from_str_in("demo-service", alloc),
            mode: ExecMode::Jit,
            started_unix_secs: 1_750_000_000,
            uptime_ns: 250_000_000,
        }
    }

    fn sample_report<A: Allocator + Copy>(alloc: A) -> Report<A> {
        let mut cell = Cell::new(CellOpts { worker: 0, level: Level::Detail }, alloc).unwrap();
        let mut tally = Tally::ZERO;
        let (slot, _path) = cell.span_open(&SpanPath::ROOT, "compile", 0, Brief::ZERO).unwrap();
        cell.wait_ended(
            &mut tally,
            WaitRec { task: 1, on: "store_lock", target: Target::Thing { id: None }, start: 10_000, end: 210_000 },
            TelemetryPlant::None,
        );
        cell.effect(Call::Read, 128_000, 50_000);
        cell.sites().allocated("lower_ir", 40 * 1024 * 1024);
        cell.span_close(slot, 1_000_000, Brief::ZERO);
        cell.stop(1_000_000);

        let mut report = Report::new(ReportOpts { level: Level::Detail, most_workers: 1 }, alloc).unwrap();
        report.merge(&tally, &cell).unwrap();
        report.finish(Exit::Returned).unwrap();
        report
    }

    #[test]
    fn cbor_roundtrip_all_requests_responses_and_snapshots() {
        let alloc = blaze_own::testing::heap().shared();

        let requests = [
            RpcRequest::Status,
            RpcRequest::SetProfiling { enabled: true, level: Some(Level::Detail), sampler: Some(true) },
            RpcRequest::SetProfiling { enabled: false, level: None, sampler: None },
            RpcRequest::Snapshot { reset: true, include_advice: true },
            RpcRequest::ListSnapshots { limit: 16 },
            RpcRequest::GetSnapshot { id: 9 },
            RpcRequest::Analyze { id: None },
            RpcRequest::Analyze { id: Some(7) },
            RpcRequest::Annotate {
                tag: String::from_str_in("deploy", alloc),
                note: String::from_str_in("switched cache \"v2\"\nready", alloc),
            },
        ];

        for req in &requests {
            let bytes = encode_request_in(req, alloc);
            let frame = encode_frame_in(&bytes, alloc).unwrap();
            let (payload, rest) = decode_frame_prefix(&frame).unwrap();
            assert!(rest.is_empty());
            assert_eq!(payload, bytes.as_slice());
            let decoded = decode_request_in(payload, alloc).unwrap();
            assert_eq!(&decoded, req);
        }

        // Build a rich StoredSnapshot including negative gauge, Dist, marks, JitStats, and advice.
        let mut agent = RpcAgent::new_in(ProfileControl::new(true, Level::Detail, true), alloc);
        agent.recorder_mut().counter("jobs", 5);
        agent.recorder_mut().gauge("temp_delta", -42);
        agent.recorder_mut().observe("packet_len", 1024, "bytes");
        agent.recorder_mut().ratio("cache", 5, 30);
        agent.recorder_mut().record_timer("encode", 7_500);
        agent.recorder_mut().mark(123_456, "phase", "warm \"up\"");
        agent.recorder_mut().set_jit_stats(JitStats {
            compiled_fns: 10,
            compile_ns: 400_000,
            tier2_fns: 3,
            tier2_ns: 100_000,
            exec_ns: 600_000,
            cache_hits: 10,
            cache_misses: 60,
        });
        let report = sample_report(alloc);
        let RpcResponse::Snapshot(snap) = agent.handle_request(
            sample_meta(alloc),
            1_750_000_050,
            1_000_000,
            Some(&report),
            RpcRequest::Snapshot { reset: false, include_advice: true },
        ) else {
            panic!("expected Snapshot response");
        };

        // Standalone snapshot CBOR round-trip (on-disk .cbor schema).
        let snap_bytes = encode_snapshot_in(&snap, alloc);
        let snap_back = decode_snapshot_in(&snap_bytes, alloc).unwrap();
        assert_eq!(snap_back, snap);

        // Text + strict RFC 8259 JSON formatting checks.
        let mut text_out = String::new_in(alloc);
        format_snapshot_text_into(&snap, &mut text_out).unwrap();
        assert!(text_out.as_str().contains("snapshot #1: demo-service"));
        assert!(text_out.as_str().contains("compile"));

        let mut json_out = String::new_in(alloc);
        format_snapshot_json_into(&snap, &mut json_out).unwrap();
        let parsed = blaze_json::read_in(json_out.as_bytes(), blaze_json::Limits::SHIPPED, alloc);
        assert!(parsed.is_ok(), "invalid JSON emitted: {}", json_out.as_str());

        let mut metas = Vec::new_in(alloc);
        metas.push(SnapshotMeta {
            id: snap.id,
            captured_unix_secs: snap.captured_unix_secs,
            program: String::from_str_in("demo-service", alloc),
            mode: ExecMode::Jit,
            wall_ns: snap.summary.wall_ns,
            top_advice: snap.advice.first().map(|a| a.summary.clone_in(alloc)),
        });

        let mut advice_copy = Vec::new_in(alloc);
        for item in snap.advice.iter() {
            advice_copy.push(item.clone_in(alloc));
        }

        let responses = [
            RpcResponse::Status(StatusReply {
                meta: sample_meta(alloc),
                profiling_enabled: true,
                level: Level::Detail,
                sampler_enabled: true,
                generation: 3,
                custom_metrics: 5,
                snapshots_kept: 1,
            }),
            RpcResponse::ProfilingSet { enabled: true, level: Level::Spans, sampler: false, generation: 4 },
            RpcResponse::Snapshot(snap),
            RpcResponse::Snapshots(metas),
            RpcResponse::Analysis { snapshot_id: 1, advice: advice_copy },
            RpcResponse::Annotated { at_ns: 999_000 },
            RpcResponse::Error { code: ERR_NOT_FOUND, message: String::from_str_in("missing", alloc) },
        ];

        for resp in &responses {
            let bytes = encode_response_in(resp, alloc);
            let decoded = decode_response_in(&bytes, alloc).unwrap();
            assert_eq!(&decoded, resp);
        }
    }

    #[test]
    fn frame_bounds_and_corrupt_cbor_are_refused() {
        let alloc = blaze_own::testing::heap().shared();

        // Empty payload refused on encode & decode.
        assert_eq!(encode_frame_in(&[], alloc), Err(RpcError::EmptyFrame));
        assert_eq!(decode_frame_prefix(&[0, 0, 0]), Err(RpcError::TruncatedHeader));
        assert_eq!(decode_frame_prefix(&[0, 0, 0, 0]), Err(RpcError::EmptyFrame));

        // Oversized frame refused.
        let too_big = (u32::try_from(MAX_RPC_FRAME_BYTES).unwrap() + 1).to_be_bytes();
        assert_eq!(
            decode_frame_prefix(&too_big),
            Err(RpcError::FrameTooLarge { len: MAX_RPC_FRAME_BYTES + 1, max: MAX_RPC_FRAME_BYTES })
        );

        // Truncated payload refused.
        assert_eq!(
            decode_frame_prefix(&[0, 0, 0, 8, 1, 2, 3]),
            Err(RpcError::TruncatedPayload { have: 3, need: 8 })
        );

        // Trailing bytes & bad versions & bad tags refused.
        fn status_req<A: Allocator>(_alloc: A) -> RpcRequest<A> {
            RpcRequest::Status
        }
        let mut valid = encode_request_in(&status_req(alloc), alloc);
        valid.push(0x00);
        assert!(decode_request_in(&valid, alloc).is_err());

        let mut bad_ver = Vec::new_in(alloc);
        array(&mut bad_ver, 2);
        uint(&mut bad_ver, 99);
        uint(&mut bad_ver, 0);
        assert_eq!(
            decode_request_in(&bad_ver, alloc),
            Err(RpcError::UnsupportedVersion { got: 99, expected: RPC_VERSION })
        );

        let mut bad_tag = Vec::new_in(alloc);
        array(&mut bad_tag, 2);
        uint(&mut bad_tag, RPC_VERSION);
        uint(&mut bad_tag, 99);
        assert_eq!(decode_request_in(&bad_tag, alloc), Err(RpcError::InvalidValue { what: "RpcRequest tag" }));
    }

    #[test]
    fn multi_turn_rpc_agent_conversation() {
        let alloc = blaze_own::testing::heap().shared();
        let mut agent = RpcAgent::new_in(ProfileControl::new(false, Level::Totals, false), alloc);
        let report = sample_report(alloc);

        // 1. Status
        let RpcResponse::Status(st) = agent.handle_request(sample_meta(alloc), 100, 10_000, None, RpcRequest::Status) else {
            panic!("expected Status");
        };
        assert!(!st.profiling_enabled);
        assert_eq!(st.level, Level::Totals);
        assert!(!st.sampler_enabled);
        assert_eq!(st.generation, 0);
        assert_eq!(st.snapshots_kept, 0);

        // 2. SetProfiling(true, Detail, true)
        let RpcResponse::ProfilingSet { enabled, level, sampler, generation } = agent.handle_request(
            sample_meta(alloc),
            101,
            20_000,
            None,
            RpcRequest::SetProfiling { enabled: true, level: Some(Level::Detail), sampler: Some(true) },
        ) else {
            panic!("expected ProfilingSet");
        };
        assert!(enabled);
        assert_eq!(level, Level::Detail);
        assert!(sampler);
        assert_eq!(generation, 1);
        assert_eq!(agent.control().level(), Level::Detail);

        // 3. Annotate + record custom ratio
        agent.recorder_mut().ratio("ast_cache", 6, 30); // 20% hit rate -> triggers CustomRatio advice
        let RpcResponse::Annotated { at_ns } = agent.handle_request(
            sample_meta(alloc),
            102,
            30_000,
            None,
            RpcRequest::Annotate {
                tag: String::from_str_in("checkpoint", alloc),
                note: String::from_str_in("after typecheck", alloc),
            },
        ) else {
            panic!("expected Annotated");
        };
        assert_eq!(at_ns, 30_000);

        // 4. Snapshot
        let RpcResponse::Snapshot(snap) = agent.handle_request(
            sample_meta(alloc),
            103,
            1_000_000,
            Some(&report),
            RpcRequest::Snapshot { reset: true, include_advice: true },
        ) else {
            panic!("expected Snapshot");
        };
        assert_eq!(snap.id, 1);
        assert_eq!(snap.level, Level::Detail);
        assert!(snap.sampler_enabled);
        assert_eq!(snap.summary.custom.marks.len(), 1);
        assert_eq!(snap.summary.custom.marks[0].tag.as_str(), "checkpoint");
        assert!(snap.advice.iter().any(|a| a.category == Category::CustomRatio));
        assert!(snap.advice.iter().any(|a| a.category == Category::CriticalPath));

        // 5. ListSnapshots
        let RpcResponse::Snapshots(list) = agent.handle_request(
            sample_meta(alloc),
            104,
            1_100_000,
            None,
            RpcRequest::ListSnapshots { limit: 10 },
        ) else {
            panic!("expected Snapshots");
        };
        assert_eq!(list.len(), 1);
        assert_eq!(list[0].id, 1);
        assert!(list[0].top_advice.is_some());

        // 6. GetSnapshot (found + missing)
        let RpcResponse::Snapshot(fetched) = agent.handle_request(
            sample_meta(alloc),
            105,
            1_200_000,
            None,
            RpcRequest::GetSnapshot { id: 1 },
        ) else {
            panic!("expected Snapshot");
        };
        assert_eq!(fetched, snap);

        let RpcResponse::Error { code, .. } = agent.handle_request(
            sample_meta(alloc),
            105,
            1_200_000,
            None,
            RpcRequest::GetSnapshot { id: 999 },
        ) else {
            panic!("expected Error");
        };
        assert_eq!(code, ERR_NOT_FOUND);

        // 7. Analyze (explicit id and latest)
        let RpcResponse::Analysis { snapshot_id, advice } = agent.handle_request(
            sample_meta(alloc),
            106,
            1_300_000,
            None,
            RpcRequest::Analyze { id: Some(1) },
        ) else {
            panic!("expected Analysis");
        };
        assert_eq!(snapshot_id, 1);
        assert!(!advice.is_empty());

        let RpcResponse::Analysis { snapshot_id: latest_id, advice: latest_advice } = agent.handle_request(
            sample_meta(alloc),
            107,
            1_400_000,
            None,
            RpcRequest::Analyze { id: None },
        ) else {
            panic!("expected Analysis for latest");
        };
        assert_eq!(latest_id, 1);
        assert_eq!(latest_advice, advice);
    }
}
