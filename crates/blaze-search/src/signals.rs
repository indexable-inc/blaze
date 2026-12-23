//! Behavioral frecency, dwell-time, Navboost query-document voting, and BLAKE3-checksummed
//! `BSG1` binary persistence.

use core::alloc::Allocator;
use core::fmt;

use blaze_hash::cap::Map;
use blaze_own::{DropWith, Erased, Vec, cap, replace_linear};

use crate::model::{ActorKind, DocId, EventKind, SignalEvent};
use crate::{narrow, u64_to_f64};
use crate::normalize::for_each_token;

/// Magic header for serialized signal ledgers (`BSG1`).
pub const BSG1_MAGIC: [u8; 4] = *b"BSG1";

/// Version 2 changes query folding and overflow signatures. The ledger stores
/// only the signature, so version 1 votes cannot be re-keyed on decode.
pub const BSG1_VERSION: u16 = 2;

/// Default half-life for behavioral frecency decay (14 days in milliseconds).
pub const DEFAULT_FRECENCY_HALF_LIFE_MS: u64 = 14 * 24 * 60 * 60 * 1000;

/// Default half-life for Navboost query-document vote decay (30 days in milliseconds).
pub const DEFAULT_NAVBOOST_HALF_LIFE_MS: u64 = 30 * 24 * 60 * 60 * 1000;

/// Maximum magnitude of the clamped Navboost score so votes strongly lift proven hits
/// without overriding lexical relevance completely.
const NAVBOOST_MAX_ABS: f32 = 5.0;

/// Header byte size: magic(4) + version(2) + flags(2) + count(4).
const BSG1_HEADER_LEN: usize = 12;

/// Fixed byte size per serialized [`SignalEvent`] record.
const BSG1_RECORD_LEN: usize = 28;

/// Maximum unique token hashes buffered on the stack for [`query_signature`].
const MAX_SIG_TOKENS: usize = 64;

/// Typed error returned when decoding a `BSG1` signal ledger fails.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LedgerError {
    InvalidMagic,
    UnsupportedVersion(u16),
    Truncated,
    TrailingBytes,
    ChecksumMismatch,
    UnknownActorTag(u8),
    UnknownEventTag(u8),
}

impl fmt::Display for LedgerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LedgerError::InvalidMagic => f.write_str("invalid BSG1 magic header"),
            LedgerError::UnsupportedVersion(v) => write!(f, "unsupported BSG1 version {v}"),
            LedgerError::Truncated => f.write_str("truncated BSG1 ledger"),
            LedgerError::TrailingBytes => f.write_str("unexpected trailing bytes in BSG1 ledger"),
            LedgerError::ChecksumMismatch => f.write_str("BSG1 BLAKE3 checksum mismatch"),
            LedgerError::UnknownActorTag(tag) => write!(f, "unknown BSG1 actor tag {tag}"),
            LedgerError::UnknownEventTag(tag) => write!(f, "unknown BSG1 event tag {tag}"),
        }
    }
}

impl core::error::Error for LedgerError {}

/// Computes an order-independent, normalization-invariant 64-bit signature for `query_text`.
///
/// Queries with the same folded tokens in any order or case (e.g. `"instagram story"` and
/// `"Story Instagram!"`) produce the exact same signature.
pub fn query_signature(query_text: &str) -> u64 {
    let mut hashes = [0u64; MAX_SIG_TOKENS];
    let mut count = 0usize;
    let mut overflow = false;

    for_each_token(query_text, |tok, _, _, _| {
        if overflow {
            return;
        }
        let h = blaze_hash::fnv1a_64(tok.as_bytes());
        if hashes.iter().take(count).any(|&seen| seen == h) {
            return;
        }
        if let Some(slot) = hashes.get_mut(count) {
            *slot = h;
            count = count.strict_add(1);
        } else {
            overflow = true;
        }
    });

    if count == 0 {
        return 0;
    }

    let mut buf = [0u8; MAX_SIG_TOKENS * 8];
    let len = if overflow {
        // Replay only long queries so duplicates before and after overflow
        // contribute equally. Mix each token before the commutative sum to
        // break the linear relations between short FNV hashes.
        let mut sum = 0u128;
        for_each_token(query_text, |tok, _, _, _| {
            let digest = blaze_blake3::hash(tok.as_bytes());
            let mut bytes = [0u8; 16];
            for (dst, src) in bytes.iter_mut().zip(digest.iter()) {
                *dst = *src;
            }
            sum = sum.wrapping_add(u128::from_le_bytes(bytes));
        });
        // The marker makes this length disjoint from every sorted set encoding.
        let Some((marker, rest)) = buf.split_first_mut() else { return 0 };
        *marker = 1;
        let Some(encoded) = rest.get_mut(..16) else { return 0 };
        encoded.copy_from_slice(&sum.to_le_bytes());
        17
    } else {
        // Preserve existing signatures through 64 distinct tokens.
        let Some(used) = hashes.get_mut(..count) else { return 0 };
        used.sort_unstable();
        for (dst, h) in buf.chunks_exact_mut(8).zip(used.iter()) {
            dst.copy_from_slice(&h.to_le_bytes());
        }
        core::mem::size_of_val(used)
    };
    let Some(encoded) = buf.get(..len) else { return 0 };
    let digest = blaze_blake3::hash(encoded);
    let mut out = [0u8; 8];
    for (dst, src) in out.iter_mut().zip(digest.iter()) {
        *dst = *src;
    }
    u64::from_le_bytes(out)
}

/// Deterministic exponential half-life decay factor $2^{-\Delta t / \tau} \in [0, 1]$.
#[inline]
pub fn decay_factor(event_ts_ms: u64, now_ms: u64, half_life_ms: u64) -> f32 {
    if event_ts_ms >= now_ms || half_life_ms == 0 {
        return 1.0;
    }
    let dt = now_ms.abs_diff(event_ts_ms);
    let age_half_lives = u64_to_f64(dt) / u64_to_f64(half_life_ms);
    if age_half_lives >= 120.0 {
        return 0.0;
    }
    narrow(blaze_math::exp2(-age_half_lives))
}

/// Base weight of a single behavioral event for document frecency.
#[inline]
pub fn frecency_event_weight(kind: EventKind) -> f32 {
    match kind {
        EventKind::Edit => 3.0,
        EventKind::Commit => 2.5,
        EventKind::Cite => 2.5,
        EventKind::Open => 1.0,
        EventKind::DwellMs(ms) => {
            if ms == 0 {
                0.0
            } else {
                let secs = f64::from(ms) / 1000.0;
                let w = narrow(blaze_math::ln(1.0 + secs) * 0.65);
                w.min(3.0)
            }
        }
        EventKind::VoteUp => 2.0,
        EventKind::VoteDown => -2.0,
        EventKind::Skip => -0.5,
    }
}

/// Base weight of a query-scoped event for live Navboost scoring.
#[inline]
fn navboost_event_weight(kind: EventKind) -> f32 {
    match kind {
        EventKind::VoteUp => 2.0,
        EventKind::Cite => 1.5,
        EventKind::Edit => 1.2,
        EventKind::Commit => 1.0,
        EventKind::Open => 0.6,
        EventKind::DwellMs(ms) => {
            if ms == 0 {
                0.0
            } else {
                let secs = f64::from(ms) / 1000.0;
                narrow(blaze_math::ln(1.0 + secs) * 0.4).min(1.5)
            }
        }
        EventKind::VoteDown => -2.0,
        EventKind::Skip => -0.75,
    }
}

/// Append-only behavioral signal ledger with exponential-decay frecency, Navboost voting,
/// and BLAKE3-verified `BSG1` binary serialization.
pub struct SignalLedger<A: Allocator + Clone> {
    events: cap::Vec<SignalEvent>,
    // Sparse IDs, with positions in append order to preserve floating-point summation order.
    by_doc: Map<DocId, cap::Vec<usize>>,
    alloc: A,
}

impl<A: Allocator + Clone> Drop for SignalLedger<A> {
    fn drop(&mut self) {
        let owner = Erased::new(&self.alloc);
        let alloc = owner.handle();
        for positions in self.by_doc.values_mut() {
            replace_linear(positions, cap::Vec::new()).drop_with(alloc);
        }
        replace_linear(&mut self.by_doc, Map::new()).drop_with(alloc);
        replace_linear(&mut self.events, cap::Vec::new()).drop_with(alloc);
    }
}

impl<A: Allocator + Clone> SignalLedger<A> {
    /// Creates an empty signal ledger in `alloc`.
    pub fn new_in(alloc: A) -> Self {
        Self {
            events: cap::Vec::new(),
            by_doc: Map::new(),
            alloc,
        }
    }

    /// Number of recorded events.
    #[inline]
    pub fn len(&self) -> usize {
        self.events.len()
    }

    /// Whether no events have been recorded.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.events.is_empty()
    }

    /// Borrowed slice of recorded events in insertion order.
    #[inline]
    pub fn events(&self) -> &[SignalEvent] {
        self.events.as_slice()
    }

    /// Appends a raw behavioral event.
    #[inline]
    pub fn record_event(&mut self, event: SignalEvent) {
        let owner = Erased::new(&self.alloc);
        with alloc = owner.handle() {
            self.events.reserve(1);
            self.by_doc.entry(event.doc_id).or_insert_with(cap::Vec::new).push(self.events.len());
            self.events.push(event);
        }
    }

    fn doc_events(&self, doc_id: DocId) -> impl Iterator<Item = &SignalEvent> {
        self.by_doc
            .get(&doc_id)
            .into_iter()
            .flat_map(|positions| positions.iter())
            .filter_map(move |&pos| self.events.get(pos))
    }

    /// Records a query-specific thumbs-up or thumbs-down vote from a human or LLM actor.
    pub fn record_vote(
        &mut self,
        ts_ms: u64,
        actor: ActorKind,
        query: &str,
        doc_id: DocId,
        up: bool,
    ) {
        let sig = query_signature(query);
        self.record_event(SignalEvent {
            ts_ms,
            actor,
            kind: if up { EventKind::VoteUp } else { EventKind::VoteDown },
            doc_id,
            query_sig: Some(sig),
        });
    }

    /// Computes the exponentially decayed frecency score for `doc_id` at `now_ms`.
    pub fn frecency_score(&self, doc_id: DocId, now_ms: u64, half_life_ms: u64) -> f32 {
        let mut sum = 0.0f64;
        for ev in self.doc_events(doc_id) {
            let w = f64::from(frecency_event_weight(ev.kind));
            let decay = f64::from(decay_factor(ev.ts_ms, now_ms, half_life_ms));
            sum += w * decay;
        }
        narrow(sum)
    }

    /// Computes the capped, exponentially decayed Navboost score for `(query_sig, doc_id)` at `now_ms`.
    pub fn navboost_score(
        &self,
        query_sig: u64,
        doc_id: DocId,
        now_ms: u64,
        half_life_ms: u64,
    ) -> f32 {
        if query_sig == 0 {
            return 0.0;
        }
        let mut sum = 0.0f64;
        for ev in self.doc_events(doc_id) {
            if ev.query_sig == Some(query_sig) {
                let w = f64::from(navboost_event_weight(ev.kind));
                let decay = f64::from(decay_factor(ev.ts_ms, now_ms, half_life_ms));
                sum += w * decay;
            }
        }
        let limit = f64::from(NAVBOOST_MAX_ABS);
        narrow(sum.clamp(-limit, limit))
    }

    /// Encodes the ledger into the compact `BSG1` binary format with a trailing 32-byte
    /// BLAKE3 integrity checksum, using the ledger's own allocator.
    pub fn encode_bsg1(&self) -> Vec<u8, A> {
        let count = u32::try_from(self.events.len()).unwrap_or(u32::MAX);
        let emit_len = usize::try_from(count).unwrap_or(self.events.len());
        const FIXED_BYTES: usize = BSG1_HEADER_LEN + blaze_blake3::OUT_LEN;
        const _: () = assert!(FIXED_BYTES + 4096 * BSG1_RECORD_LEN <= isize::MAX.unsigned_abs());
        let initial_len = FIXED_BYTES.strict_add(emit_len.min(4096).strict_mul(BSG1_RECORD_LEN));
        let mut out = Vec::with_capacity_in(initial_len, self.alloc.clone());

        out.extend_from_slice(&BSG1_MAGIC);
        out.extend_from_slice(&BSG1_VERSION.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes());
        out.extend_from_slice(&count.to_le_bytes());

        for ev in self.events.iter().take(emit_len) {
            let actor_tag: u8 = match ev.actor {
                ActorKind::Human => 0,
                ActorKind::Llm => 1,
            };
            let (event_tag, payload): (u8, u32) = match ev.kind {
                EventKind::Open => (0, 0),
                EventKind::Edit => (1, 0),
                EventKind::Commit => (2, 0),
                EventKind::Cite => (3, 0),
                EventKind::DwellMs(ms) => (4, ms),
                EventKind::VoteUp => (5, 0),
                EventKind::VoteDown => (6, 0),
                EventKind::Skip => (7, 0),
            };
            let (has_sig, sig_val): (u8, u64) = match ev.query_sig {
                Some(s) => (1, s),
                None => (0, 0),
            };

            out.extend_from_slice(&ev.ts_ms.to_le_bytes());
            out.extend_from_slice(&ev.doc_id.0.to_le_bytes());
            out.push(actor_tag);
            out.push(event_tag);
            out.push(has_sig);
            out.push(0u8);
            out.extend_from_slice(&payload.to_le_bytes());
            out.extend_from_slice(&sig_val.to_le_bytes());
        }

        let checksum = blaze_blake3::hash(out.as_slice());
        out.extend_from_slice(&checksum);
        out
    }

    /// Decodes a `BSG1` byte slice after verifying its magic, version, exact length,
    /// and trailing 32-byte BLAKE3 checksum. Version 1 retains frecency events
    /// but discards votes whose query signatures cannot be re-keyed for version 2.
    pub fn decode_bsg1(bytes: &[u8], alloc: A) -> Result<Self, LedgerError> {
        let min_len = BSG1_HEADER_LEN + blaze_blake3::OUT_LEN;
        if bytes.len() < min_len {
            return Err(LedgerError::Truncated);
        }
        if bytes.get(..4) != Some(BSG1_MAGIC.as_slice()) {
            return Err(LedgerError::InvalidMagic);
        }
        let version = read_u16_le(bytes, 4).ok_or(LedgerError::Truncated)?;
        if version != 1 && version != BSG1_VERSION {
            return Err(LedgerError::UnsupportedVersion(version));
        }
        let declared = read_u32_le(bytes, 8).ok_or(LedgerError::Truncated)?;
        // A count wider than usize cannot fit even one byte per record in this slice.
        let Ok(count) = usize::try_from(declared) else {
            return Err(LedgerError::Truncated);
        };
        let payload_len = count
            .checked_mul(BSG1_RECORD_LEN)
            .and_then(|n| n.checked_add(BSG1_HEADER_LEN))
            .ok_or(LedgerError::Truncated)?;
        let expected_len = payload_len
            .checked_add(blaze_blake3::OUT_LEN)
            .ok_or(LedgerError::Truncated)?;

        if bytes.len() < expected_len {
            return Err(LedgerError::Truncated);
        }
        if bytes.len() > expected_len {
            return Err(LedgerError::TrailingBytes);
        }

        let body = bytes.get(..payload_len).ok_or(LedgerError::Truncated)?;
        let trailer = bytes.get(payload_len..expected_len).ok_or(LedgerError::Truncated)?;
        let expected_hash = blaze_blake3::hash(body);
        if trailer != expected_hash.as_slice() {
            return Err(LedgerError::ChecksumMismatch);
        }

        let mut ledger = Self::new_in(alloc);
        // A decoded event is larger than its wire record. Check addressability
        // and limit speculative space until record tags and v1 filtering are known.
        if core::alloc::Layout::array::<SignalEvent>(count).is_err() {
            return Err(LedgerError::Truncated);
        }
        {
            let owner = Erased::new(&ledger.alloc);
            with alloc = owner.handle() {
                ledger.events.reserve_exact(count.min(4096));
            }
        }
        let records = body.get(BSG1_HEADER_LEN..).ok_or(LedgerError::Truncated)?;
        for chunk in records.chunks_exact(BSG1_RECORD_LEN) {
            let ts_ms = read_u64_le(chunk, 0).ok_or(LedgerError::Truncated)?;
            let doc_id = DocId(read_u32_le(chunk, 8).ok_or(LedgerError::Truncated)?);
            let actor_tag = chunk.get(12).copied().ok_or(LedgerError::Truncated)?;
            let event_tag = chunk.get(13).copied().ok_or(LedgerError::Truncated)?;
            let has_sig = chunk.get(14).copied().ok_or(LedgerError::Truncated)?;
            let payload = read_u32_le(chunk, 16).ok_or(LedgerError::Truncated)?;
            let sig_val = read_u64_le(chunk, 20).ok_or(LedgerError::Truncated)?;

            let actor = match actor_tag {
                0 => ActorKind::Human,
                1 => ActorKind::Llm,
                other => return Err(LedgerError::UnknownActorTag(other)),
            };
            let kind = match event_tag {
                0 => EventKind::Open,
                1 => EventKind::Edit,
                2 => EventKind::Commit,
                3 => EventKind::Cite,
                4 => EventKind::DwellMs(payload),
                5 => EventKind::VoteUp,
                6 => EventKind::VoteDown,
                7 => EventKind::Skip,
                other => return Err(LedgerError::UnknownEventTag(other)),
            };
            let query_sig = match has_sig {
                0 => None,
                1 => Some(sig_val),
                other => return Err(LedgerError::UnknownEventTag(other)),
            };
            if version == BSG1_VERSION || query_sig.is_none() {
                ledger.record_event(SignalEvent { ts_ms, actor, kind, doc_id, query_sig });
            }
        }

        Ok(ledger)
    }
}

#[inline]
fn read_u16_le(bytes: &[u8], offset: usize) -> Option<u16> {
    let slice = bytes.get(offset..offset.checked_add(2)?)?;
    let mut bytes = [0; 2];
    bytes.copy_from_slice(slice);
    Some(u16::from_le_bytes(bytes))
}

#[inline]
fn read_u32_le(bytes: &[u8], offset: usize) -> Option<u32> {
    let slice = bytes.get(offset..offset.checked_add(4)?)?;
    let mut bytes = [0; 4];
    bytes.copy_from_slice(slice);
    Some(u32::from_le_bytes(bytes))
}

#[inline]
fn read_u64_le(bytes: &[u8], offset: usize) -> Option<u64> {
    let slice = bytes.get(offset..offset.checked_add(8)?)?;
    let mut bytes = [0; 8];
    bytes.copy_from_slice(slice);
    Some(u64::from_le_bytes(bytes))
}
