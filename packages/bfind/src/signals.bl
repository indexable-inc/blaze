//! Persistent behavioral frecency, dwell-time, and live Navboost voting bridge over
//! `blaze-search`'s BLAKE3-verified `BSG1` [`SignalLedger`].
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, explicit allocators.

use bfind_expr::GuardedVec;
use blaze_data::{Map as DataMap, Value};
use blaze_hash::{FixedState, Set, SetOpts};
use blaze_own::{AllocFailure, SharedAlloc, String as OwnString};
pub use blaze_search::model::{ActorKind, DocId, EventKind, SignalEvent};
pub use blaze_search::signals::{
    BSG1_MAGIC, BSG1_VERSION, DEFAULT_FRECENCY_HALF_LIFE_MS, DEFAULT_NAVBOOST_HALF_LIFE_MS,
    LedgerError, SignalLedger, query_signature,
};

use crate::format::{DisplayText, Output, OutputFormat, RenderError, insert_text, insert_u64, render_value};

/// Deterministic 32-bit [`DocId`] derived from BLAKE3(canonical_path) so `BSG1` ledgers
/// stay 100% portable across restarts without maintaining an auxiliary path-ID table.
#[inline]
pub fn doc_id_for_path(path: &str) -> DocId {
    let trimmed = trim_trailing_slashes(path);
    let [a, b, c, d, ..] = blaze_blake3::hash(trimmed.as_bytes());
    DocId(u32::from_le_bytes([a, b, c, d]))
}

/// Deterministic [`DocId`] for `rel_path` under `root_prefix` (streaming, zero heap allocation).
///
/// When `root_prefix` is empty, hashes `rel_path` directly (ideal for sans-IO unit tests).
/// When `root_prefix` is non-empty (e.g. `/Volumes/Projects`), hashes `"{root_prefix}/{rel_path}"`
/// so it matches `fs::canonicalize(target_path)` recorded by `bfind vote` / `bfind touch`!
pub fn doc_id_for_rel_path(root_prefix: &str, rel_path: &str) -> DocId {
    let rp = trim_trailing_slashes(rel_path).trim_start_matches('/');
    let root = trim_trailing_slashes(root_prefix);
    if root.is_empty() {
        return doc_id_for_path(rp);
    }
    if rp.is_empty() {
        return doc_id_for_path(root);
    }

    let mut hasher = blaze_blake3::Hasher::new();
    hasher.update(root.as_bytes());
    if root != "/" {
        hasher.update(b"/");
    }
    hasher.update(rp.as_bytes());
    let [a, b, c, d, ..] = hasher.finalize();
    DocId(u32::from_le_bytes([a, b, c, d]))
}

#[inline]
fn trim_trailing_slashes(s: &str) -> &str {
    let trimmed = s.trim_end_matches('/');
    if trimmed.is_empty() && s.starts_with('/') { "/" } else { trimmed }
}

/// Parses a CLI behavioral signal event name into [`EventKind`].
pub fn parse_event_kind(raw: &str, dwell_ms: Option<u32>) -> Option<EventKind> {
    if raw.eq_ignore_ascii_case("open") || raw.eq_ignore_ascii_case("touch") {
        if let Some(ms) = dwell_ms {
            if ms > 0 {
                return Some(EventKind::DwellMs(ms));
            }
        }
        Some(EventKind::Open)
    } else if raw.eq_ignore_ascii_case("edit") {
        Some(EventKind::Edit)
    } else if raw.eq_ignore_ascii_case("commit") {
        Some(EventKind::Commit)
    } else if raw.eq_ignore_ascii_case("cite") {
        Some(EventKind::Cite)
    } else if raw.eq_ignore_ascii_case("dwell") {
        Some(EventKind::DwellMs(dwell_ms.unwrap_or(5_000)))
    } else if raw.eq_ignore_ascii_case("skip") {
        Some(EventKind::Skip)
    } else if raw.eq_ignore_ascii_case("vote_up") || raw == "+1" || raw.eq_ignore_ascii_case("up") {
        Some(EventKind::VoteUp)
    } else if raw.eq_ignore_ascii_case("vote_down")
        || raw == "-1"
        || raw.eq_ignore_ascii_case("down")
    {
        Some(EventKind::VoteDown)
    } else {
        None
    }
}

/// Canonical lowercase label for an [`EventKind`].
#[inline]
pub const fn event_kind_label(kind: EventKind) -> &'static str {
    match kind {
        EventKind::Open => "open",
        EventKind::Edit => "edit",
        EventKind::Commit => "commit",
        EventKind::Cite => "cite",
        EventKind::DwellMs(_) => "dwell",
        EventKind::VoteUp => "vote_up",
        EventKind::VoteDown => "vote_down",
        EventKind::Skip => "skip",
    }
}

/// Collects unique [`DocId`]s that have a strictly positive Navboost score for any signature in
/// `query_sigs`, allowing OOV voted codename documents to surface even with zero lexical overlap!
pub fn collect_positive_navboost_docs<'a>(
    ledger: &SignalLedger<SharedAlloc<'a>>,
    query_sigs: &[u64],
    now_ms: u64,
    alloc: SharedAlloc<'a>,
) -> Result<GuardedVec<'a, DocId>, AllocFailure> {
    let mut out = GuardedVec::new_in(alloc);
    if query_sigs.is_empty() || ledger.is_empty() {
        return Ok(out);
    }
    // Score a document only once, even if its votes cancel or are all negative.
    let mut seen = Set::<DocId, _, _>::try_new(SetOpts { hasher: FixedState, alloc, capacity: None })?;
    for ev in ledger.events() {
        let Some(sig) = ev.query_sig else {
            continue;
        };
        if !query_sigs.contains(&sig) {
            continue;
        }
        let previous = seen.len();
        seen.try_get_or_insert_with(&ev.doc_id, |id| *id)?;
        if seen.len() == previous {
            continue;
        }
        let mut total = 0.0f32;
        for &qs in query_sigs {
            total += ledger.navboost_score(qs, ev.doc_id, now_ms, DEFAULT_NAVBOOST_HALF_LIFE_MS);
        }
        if total > 0.0 {
            out.try_push(ev.doc_id).map_err(|e| e.why)?;
        }
    }
    Ok(out)
}

/// Confirmation metadata rendered after `bfind vote`, `bfind touch`, or `bfind signal`.
#[derive(Clone, Copy, Debug)]
pub struct SignalAckMeta<'a> {
    pub action: &'a str,
    pub actor: ActorKind,
    pub kind: EventKind,
    pub path: &'a str,
    pub doc_id: DocId,
    pub query: Option<&'a str>,
    pub query_sig: Option<u64>,
    pub ledger_path: &'a str,
    pub total_events: usize,
}

/// Renders structured (`tab` / `json`) or human (`pretty` / `paths`) confirmation output for a
/// recorded behavioral signal.
pub fn try_format_signal_ack<'a>(
    meta: SignalAckMeta<'_>,
    format: OutputFormat,
    alloc: SharedAlloc<'a>,
) -> Result<OwnString<SharedAlloc<'a>>, RenderError<'a>> {
    match format {
        OutputFormat::Pretty | OutputFormat::Paths => {
            let mut out = Output(OwnString::new_in(alloc));
            write!(
                out,
                "bfind {}: recorded {} (actor={}) for {} [doc_id={:#010x}]",
                DisplayText(meta.action),
                event_kind_label(meta.kind),
                meta.actor.as_str(),
                DisplayText(meta.path),
                meta.doc_id.0,
            )?;
            if let Some(q) = meta.query {
                let sig = meta.query_sig.unwrap_or(0);
                write!(out, " query={q:?} (sig={sig:#018x})")?;
            }
            if let EventKind::DwellMs(ms) = meta.kind {
                write!(out, " dwell_ms={ms}")?;
            }
            writeln!(
                out,
                " -> {} ({} total events)",
                DisplayText(meta.ledger_path), meta.total_events
            )?;
            Ok(out.0)
        }
        OutputFormat::Tab | OutputFormat::Json => {
            let mut root = DataMap::new_in(alloc);
            insert_text(&mut root, "action", meta.action, alloc)?;
            insert_text(&mut root, "event", event_kind_label(meta.kind), alloc)?;
            insert_text(&mut root, "actor", meta.actor.as_str(), alloc)?;
            insert_text(&mut root, "path", meta.path, alloc)?;
            insert_u64(&mut root, "doc_id", u64::from(meta.doc_id.0), alloc)?;
            if let Some(q) = meta.query {
                insert_text(&mut root, "query", q, alloc)?;
            }
            if let Some(sig) = meta.query_sig {
                insert_u64(&mut root, "query_sig", sig, alloc)?;
            }
            if let EventKind::DwellMs(ms) = meta.kind {
                insert_u64(&mut root, "dwell_ms", u64::from(ms), alloc)?;
            }
            insert_text(&mut root, "ledger_path", meta.ledger_path, alloc)?;
            let events = u64::try_from(meta.total_events).unwrap_or(u64::MAX);
            insert_u64(&mut root, "total_events", events, alloc)?;
            render_value(&Value::Map(root), format == OutputFormat::Tab, alloc)
        }
    }
}
