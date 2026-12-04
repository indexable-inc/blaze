//! Persistent behavioral frecency, dwell-time, and live Navboost voting bridge over
//! `blaze-search`'s BLAKE3-verified `BSG1` [`SignalLedger`].
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, explicit allocators.

use core::fmt::Write as _;

use blaze_data::{Int, Map as DataMap, Value};
use blaze_own::{SharedAlloc, String as OwnString, Vec as OwnVec};
pub use blaze_search::model::{ActorKind, DocId, EventKind, SignalEvent};
pub use blaze_search::signals::{
    BSG1_MAGIC, BSG1_VERSION, DEFAULT_FRECENCY_HALF_LIFE_MS, DEFAULT_NAVBOOST_HALF_LIFE_MS,
    LedgerError, SignalLedger, query_signature,
};

use crate::format::OutputFormat;

/// Deterministic 32-bit [`DocId`] derived from BLAKE3(canonical_path) so `BSG1` ledgers
/// stay 100% portable across restarts without maintaining an auxiliary path-ID table.
#[inline]
pub fn doc_id_for_path(path: &str) -> DocId {
    let trimmed = trim_trailing_slashes(path);
    let digest = blaze_blake3::hash(trimmed.as_bytes());
    let raw = u32::from_le_bytes([digest[0], digest[1], digest[2], digest[3]]);
    DocId(raw)
}

/// Deterministic [`DocId`] for `rel_path` under `root_prefix` (zero heap allocation for paths <= 4 KiB).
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

    let need = root.len() + 1 + rp.len();
    if need <= 4096 {
        let mut buf = [0u8; 4096];
        buf[..root.len()].copy_from_slice(root.as_bytes());
        buf[root.len()] = b'/';
        buf[root.len() + 1..need].copy_from_slice(rp.as_bytes());
        let digest = blaze_blake3::hash(&buf[..need]);
        let raw = u32::from_le_bytes([digest[0], digest[1], digest[2], digest[3]]);
        return DocId(raw);
    }

    // Streaming BLAKE3 hash for > 4 KiB paths (still zero heap allocation!).
    let mut hasher = blaze_blake3::Hasher::new();
    hasher.update(root.as_bytes());
    hasher.update(b"/");
    hasher.update(rp.as_bytes());
    let digest = hasher.finalize();
    let raw = u32::from_le_bytes([digest[0], digest[1], digest[2], digest[3]]);
    DocId(raw)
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
) -> OwnVec<DocId, SharedAlloc<'a>> {
    let mut out = OwnVec::new_in(alloc);
    if query_sigs.is_empty() || ledger.is_empty() {
        return out;
    }
    for ev in ledger.events() {
        let Some(sig) = ev.query_sig else {
            continue;
        };
        if !query_sigs.contains(&sig) || out.as_slice().contains(&ev.doc_id) {
            continue;
        }
        let mut total = 0.0f32;
        for &qs in query_sigs {
            total += ledger.navboost_score(qs, ev.doc_id, now_ms, DEFAULT_NAVBOOST_HALF_LIFE_MS);
        }
        if total > 0.0 {
            let _ = out.try_push(ev.doc_id);
        }
    }
    out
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
pub fn format_signal_ack<'a>(
    meta: SignalAckMeta<'_>,
    format: OutputFormat,
    alloc: SharedAlloc<'a>,
) -> OwnString<SharedAlloc<'a>> {
    match format {
        OutputFormat::Pretty | OutputFormat::Paths => {
            let mut out = OwnString::new_in(alloc);
            let _ = write!(
                out,
                "bfind {}: recorded {} (actor={}) for {} [doc_id={:#010x}]",
                meta.action,
                event_kind_label(meta.kind),
                meta.actor.as_str(),
                meta.path,
                meta.doc_id.0,
            );
            if let Some(q) = meta.query {
                let sig = meta.query_sig.unwrap_or(0);
                let _ = write!(out, " query={q:?} (sig={sig:#018x})");
            }
            if let EventKind::DwellMs(ms) = meta.kind {
                let _ = write!(out, " dwell_ms={ms}");
            }
            let _ = writeln!(
                out,
                " -> {} ({} total events)",
                meta.ledger_path, meta.total_events
            );
            out
        }
        OutputFormat::Tab | OutputFormat::Json => {
            let mut root = DataMap::new_in(alloc);
            insert_text(&mut root, "action", meta.action, alloc);
            insert_text(&mut root, "event", event_kind_label(meta.kind), alloc);
            insert_text(&mut root, "actor", meta.actor.as_str(), alloc);
            insert_text(&mut root, "path", meta.path, alloc);
            insert_u64(&mut root, "doc_id", u64::from(meta.doc_id.0), alloc);
            if let Some(q) = meta.query {
                insert_text(&mut root, "query", q, alloc);
            }
            if let Some(sig) = meta.query_sig {
                insert_u64(&mut root, "query_sig", sig, alloc);
            }
            if let EventKind::DwellMs(ms) = meta.kind {
                insert_u64(&mut root, "dwell_ms", u64::from(ms), alloc);
            }
            insert_text(&mut root, "ledger_path", meta.ledger_path, alloc);
            insert_u64(&mut root, "total_events", meta.total_events as u64, alloc);
            let val = Value::Map(root);
            let mut out = OwnString::new_in(alloc);
            if format == OutputFormat::Tab {
                if let Ok(s) = blaze_tab::write_pretty(&val, alloc.local()) {
                    let _ = out.try_push_str(s.as_str());
                    if !s.as_str().ends_with('\n') {
                        let _ = out.try_push('\n');
                    }
                }
            } else if let Ok(s) =
                blaze_json::to_string_in(&val, blaze_json::WriteOptions::PRETTY, alloc)
            {
                let _ = out.try_push_str(s.as_str());
                if !s.as_str().ends_with('\n') {
                    let _ = out.try_push('\n');
                }
            }
            out
        }
    }
}

fn insert_text<'a>(
    map: &mut DataMap<SharedAlloc<'a>>,
    key: &str,
    text: &str,
    alloc: SharedAlloc<'a>,
) {
    let mut k = OwnString::new_in(alloc);
    let _ = k.try_push_str(key);
    let mut v = OwnString::new_in(alloc);
    let _ = v.try_push_str(text);
    let _ = map.insert(k, Value::Text(v));
}

fn insert_u64<'a>(map: &mut DataMap<SharedAlloc<'a>>, key: &str, n: u64, alloc: SharedAlloc<'a>) {
    let mut k = OwnString::new_in(alloc);
    let _ = k.try_push_str(key);
    let _ = map.insert(k, Value::Int(Int::from_u64(n)));
}
