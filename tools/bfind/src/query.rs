//! Google-style search query parser:
//!
//! - Free-text terms: `insta story` (prefers matching all terms, gracefully ranks partial matches)
//! - OR alternatives: `insta|story|stories` (a single clause satisfied by any alternative!)
//! - Quoted phrases: `"post an instagram story"` (boosted strongly when found verbatim/adjacent)
//! - Negations / exclusions: `-install -test`
//! - Structured filters:
//!   - `ext:rs,ts,mjs` (extension allow-list)
//!   - `in:andrewgazelka` or `path:story` (path substring filter)
//!   - `type:dir` or `type:file`
//!   - `depth:3` (max depth override)
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, zero `unsafe`, explicit allocators.

use bfind_expr::QueryHints;
use blaze_own::{SharedAlloc, String as OwnString, Vec as OwnVec};
use blaze_search::normalize::{ScriptKind, dominant_script, fold_text_in};

use crate::tokenize::{TokenIter, is_compound_identifier, pick_rarest_byte_index, to_ascii_lowercase_in};

/// Maximum positive terms tracked in bitmasks (`u64`) for O(1) multi-term coverage tracking.
pub const MAX_TERMS: usize = 64;

/// A single normalized search term with precomputed SIMD anchor metadata.
#[derive(Clone, Debug)]
pub struct QueryTerm<'a> {
    /// Original term text (for case-sensitive mode).
    pub raw: OwnString<SharedAlloc<'a>>,
    /// ASCII-lowercased term bytes (for default smart/case-insensitive mode).
    pub lower: OwnString<SharedAlloc<'a>>,
    /// Index of the rarest byte inside `lower` for fast SIMD `memchr2` scanning.
    pub anchor_idx: usize,
    /// Lowercase anchor byte (`lower[anchor_idx]`).
    pub anchor_lo: u8,
    /// Uppercase anchor byte (same as `anchor_lo` for non-ASCII-letters).
    pub anchor_hi: u8,
    /// Which clause (0..clause_count) this term belongs to.
    /// Terms joined by `|` share the same `clause_id` (OR semantics); space-separated
    /// terms get distinct `clause_id`s (AND-preferred semantics).
    pub clause_id: u16,
    /// True if this term is a stop-word (e.g. `an`, `the`, `from`, `of`) — still searchable
    /// for phrases, but downweighted so `"post an instagram story"` focuses on `post`/`instagram`/`story`!
    pub is_stopword: bool,
    /// Explicit per-term ranking boost multiplier (e.g. `story^3` -> `3.0`; default `1.0`).
    pub boost: f32,
    /// True if the folded term contains non-ASCII UTF-8 bytes (e.g. Kana, Han, Cyrillic).
    pub is_non_ascii: bool,
    /// Coarse Unicode script of this term (from `blaze_search::normalize::dominant_script`).
    pub script: ScriptKind,
    /// Maximum Levenshtein edit distance (`0` = exact, `1..=2` = fuzzy `term~N`).
    pub fuzzy_max_dist: u8,
    /// True if `raw` is a multi-token ASCII compound identifier (`ThisIsCool`, `this_is_cool`,
    /// `THIS_IS_COOL`, `this-is-cool`, `HTTPServer`) eligible for cross-style matching.
    pub is_compound_ident: bool,
}

impl<'a> QueryTerm<'a> {
    pub fn new(raw_str: &str, clause_id: u16, alloc: SharedAlloc<'a>) -> Option<Self> {
        Self::new_with_boost_and_fuzzy(raw_str, clause_id, 1.0, 0, alloc)
    }

    pub fn new_with_boost(
        raw_str: &str,
        clause_id: u16,
        boost: f32,
        alloc: SharedAlloc<'a>,
    ) -> Option<Self> {
        Self::new_with_boost_and_fuzzy(raw_str, clause_id, boost, 0, alloc)
    }

    pub fn new_with_boost_and_fuzzy(
        raw_str: &str,
        clause_id: u16,
        boost: f32,
        fuzzy_max_dist: u8,
        alloc: SharedAlloc<'a>,
    ) -> Option<Self> {
        if raw_str.is_empty() {
            return None;
        }
        let mut raw = OwnString::new_in(alloc);
        let _ = raw.try_push_str(raw_str);
        // Cross-script Unicode/diacritic/Kana/Hanzi folding via `blaze-search`:
        // pure ASCII takes the zero-overhead ASCII lowercase fast path (identical result).
        let lower = if raw_str.is_ascii() {
            to_ascii_lowercase_in(raw_str, alloc)
        } else {
            fold_text_in(raw_str, alloc)
        };
        if lower.is_empty() {
            return None;
        }
        let bytes = lower.as_bytes();
        let anchor_idx = pick_rarest_byte_index(bytes);
        let anchor_lo = bytes[anchor_idx];
        let anchor_hi = if anchor_lo.is_ascii_lowercase() {
            anchor_lo - 32
        } else {
            anchor_lo
        };
        let is_non_ascii = !lower.is_ascii();
        let script = dominant_script(raw_str);
        let is_stopword = !is_non_ascii && is_english_stopword(lower.as_str());
        let is_compound_ident = !is_non_ascii && is_compound_identifier(raw_str.as_bytes());
        Some(Self {
            raw,
            lower,
            anchor_idx,
            anchor_lo,
            anchor_hi,
            clause_id,
            is_stopword,
            boost: if boost.is_finite() && boost > 0.0 { boost } else { 1.0 },
            is_non_ascii,
            script,
            fuzzy_max_dist,
            is_compound_ident,
        })
    }

    #[inline(always)]
    pub fn bytes_lower(&self) -> &[u8] {
        self.lower.as_bytes()
    }

    #[inline(always)]
    pub fn bytes_raw(&self) -> &[u8] {
        self.raw.as_bytes()
    }
}

/// Optional entry-kind restriction (`type:file` or `type:dir`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TypeFilter {
    Any,
    FilesOnly,
    DirsOnly,
}

/// Parsed, normalized query ready for both path scoring and SIMD content scanning.
#[derive(Debug)]
pub struct Query<'a> {
    /// Raw query string as entered by the user.
    pub raw: OwnString<SharedAlloc<'a>>,
    /// Positive terms (each belongs to a `clause_id`; capped at `MAX_TERMS`).
    pub terms: OwnVec<QueryTerm<'a>, SharedAlloc<'a>>,
    /// Number of distinct positive clauses (space-separated groups).
    pub clause_count: u16,
    /// Exact quoted phrases (ASCII-lowercased), each checked for strong phrase bonus.
    pub phrases: OwnVec<OwnString<SharedAlloc<'a>>, SharedAlloc<'a>>,
    /// Negated terms (`-install`): paths/files matching these are penalized or excluded.
    pub excludes: OwnVec<QueryTerm<'a>, SharedAlloc<'a>>,
    /// Extension allow-list from `ext:rs,ts` or `--ext`.
    pub ext_filters: OwnVec<OwnString<SharedAlloc<'a>>, SharedAlloc<'a>>,
    /// Path substring filters from `in:foo` / `path:foo`.
    pub path_filters: OwnVec<OwnString<SharedAlloc<'a>>, SharedAlloc<'a>>,
    /// Optional `type:dir` / `type:file` filter.
    pub type_filter: TypeFilter,
    /// Optional `depth:N` filter embedded in query.
    pub inline_max_depth: Option<u32>,
    /// Case-sensitivity flag (smart-case by default: insensitive unless `--case-sensitive`).
    pub case_sensitive: bool,
    /// Structured ranking boost hints decoded from LLM `--query-tab`/`--query-json` queries.
    pub hints: QueryHints,
}

impl<'a> Query<'a> {
    /// Parses a free-form Google-style search query string into a normalized [`Query`].
    pub fn parse(input: &str, case_sensitive: bool, alloc: SharedAlloc<'a>) -> Self {
        let mut raw = OwnString::new_in(alloc);
        let _ = raw.try_push_str(input);

        let mut terms = OwnVec::new_in(alloc);
        let mut phrases = OwnVec::new_in(alloc);
        let mut excludes = OwnVec::new_in(alloc);
        let mut ext_filters = OwnVec::new_in(alloc);
        let mut path_filters = OwnVec::new_in(alloc);
        let mut type_filter = TypeFilter::Any;
        let mut inline_max_depth = None;
        let mut clause_count: u16 = 0;

        let bytes = input.as_bytes();
        let n = bytes.len();
        let mut i = 0usize;

        while i < n {
            while i < n && bytes[i].is_ascii_whitespace() {
                i += 1;
            }
            if i >= n {
                break;
            }

            // 1. Quoted phrase: `"post an instagram story"`
            if bytes[i] == b'"' {
                i += 1;
                let start = i;
                while i < n && bytes[i] != b'"' {
                    i += 1;
                }
                let phrase_raw = input[start..i].trim();
                if i < n && bytes[i] == b'"' {
                    i += 1;
                }
                if !phrase_raw.is_empty() {
                    let phrase_lower = to_ascii_lowercase_in(phrase_raw, alloc);
                    let _ = phrases.try_push(phrase_lower);
                    // Also add each non-empty word inside the phrase as a positive clause
                    // so BM25F + path matching also leverage the phrase's terms!
                    for span in TokenIter::new(phrase_raw.as_bytes()) {
                        if terms.len() >= MAX_TERMS {
                            break;
                        }
                        if let Ok(tok_str) = core::str::from_utf8(span.slice(phrase_raw.as_bytes())) {
                            if let Some(qt) = QueryTerm::new(tok_str, clause_count, alloc) {
                                let _ = terms.try_push(qt);
                                clause_count = clause_count.saturating_add(1);
                            }
                        }
                    }
                }
                continue;
            }

            // 2. Unquoted token up to next whitespace.
            let start = i;
            while i < n && !bytes[i].is_ascii_whitespace() {
                i += 1;
            }
            let tok = &input[start..i];
            if tok.is_empty() {
                continue;
            }

            // Check structured operators: `ext:`, `in:`, `path:`, `type:`, `depth:`.
            if let Some(rest) = strip_prefix_ignore_ascii_case(tok, "ext:") {
                for ext in rest.split(',') {
                    let ext = ext.trim().trim_start_matches('.');
                    if !ext.is_empty() {
                        let _ = ext_filters.try_push(to_ascii_lowercase_in(ext, alloc));
                    }
                }
                continue;
            }
            if let Some(rest) = strip_prefix_ignore_ascii_case(tok, "in:")
                .or_else(|| strip_prefix_ignore_ascii_case(tok, "path:"))
            {
                let p = rest.trim();
                if !p.is_empty() {
                    let _ = path_filters.try_push(to_ascii_lowercase_in(p, alloc));
                }
                continue;
            }
            if let Some(rest) = strip_prefix_ignore_ascii_case(tok, "type:") {
                let v = to_ascii_lowercase_in(rest.trim(), alloc);
                match v.as_str() {
                    "d" | "dir" | "dirs" | "folder" => type_filter = TypeFilter::DirsOnly,
                    "f" | "file" | "files" => type_filter = TypeFilter::FilesOnly,
                    _ => {}
                }
                continue;
            }
            if let Some(rest) = strip_prefix_ignore_ascii_case(tok, "depth:") {
                if let Ok(d) = rest.trim().parse::<u32>() {
                    inline_max_depth = Some(d);
                }
                continue;
            }

            // Negated term: `-install` (only when followed by non-empty text)
            if let Some(neg) = tok.strip_prefix('-') {
                if !neg.is_empty() {
                    if let Some(qt) = QueryTerm::new(neg, 0, alloc) {
                        let _ = excludes.try_push(qt);
                    }
                    continue;
                }
            }

            // OR-group: `insta|story|stories` -> all branches share one `clause_id`!
            if tok.contains('|') {
                let mut added_any = false;
                for alt in tok.split('|') {
                    let alt = alt.trim();
                    if !alt.is_empty() && terms.len() < MAX_TERMS {
                        if let Some(qt) = QueryTerm::new(alt, clause_count, alloc) {
                            let _ = terms.try_push(qt);
                            added_any = true;
                        }
                    }
                }
                if added_any {
                    clause_count = clause_count.saturating_add(1);
                }
                continue;
            }

            // Normal positive term (skip punctuation-only tokens like `…` or `...`).
            let cleaned = tok.trim_matches(|c: char| !c.is_alphanumeric() && c != '_' && c != '-' && c != '/' && c != '.');
            if cleaned.is_empty() {
                continue;
            }
            if terms.len() < MAX_TERMS {
                if let Some(qt) = QueryTerm::new(cleaned, clause_count, alloc) {
                    let _ = terms.try_push(qt);
                    clause_count = clause_count.saturating_add(1);
                }
            }
        }

        // If ALL terms were stopwords (e.g., user literally searched `"from"` or `"the"`),
        // un-mark them as stopwords so they get full weight!
        let has_non_stop = terms.iter().any(|t| !t.is_stopword);
        if !has_non_stop {
            for t in terms.iter_mut() {
                t.is_stopword = false;
            }
        }

        Self {
            raw,
            terms,
            clause_count,
            phrases,
            excludes,
            ext_filters,
            path_filters,
            type_filter,
            inline_max_depth,
            case_sensitive,
            hints: QueryHints::DEFAULT,
        }
    }

    /// True if the query has at least one positive search term or structured filter.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.terms.is_empty()
            && self.phrases.is_empty()
            && self.ext_filters.is_empty()
            && self.path_filters.is_empty()
    }

    /// Number of non-stopword distinct clauses (used for smooth quorum coverage scoring).
    pub fn significant_clause_count(&self) -> u16 {
        let mut mask = 0u64;
        for t in self.terms.iter() {
            if !t.is_stopword && (t.clause_id as usize) < 64 {
                mask |= 1u64 << t.clause_id;
            }
        }
        let count = mask.count_ones() as u16;
        if count == 0 { self.clause_count } else { count }
    }

    /// Returns true if `ext` passes the query's `ext:` filter (or if no ext filter is active).
    #[inline]
    pub fn matches_ext_filter(&self, ext: Option<&str>) -> bool {
        if self.ext_filters.is_empty() {
            return true;
        }
        let Some(e) = ext else {
            return false;
        };
        for wanted in self.ext_filters.iter() {
            if crate::tokenize::eq_ignore_ascii_case(e.as_bytes(), wanted.as_bytes()) {
                return true;
            }
        }
        false
    }

    /// Returns true if `rel_path` satisfies all `in:`/`path:` filters.
    #[inline]
    pub fn matches_path_filters(&self, rel_path: &str) -> bool {
        if self.path_filters.is_empty() {
            return true;
        }
        for pf in self.path_filters.iter() {
            if !crate::tokenize::contains_ignore_ascii_case(rel_path.as_bytes(), pf.as_bytes()) {
                return false;
            }
        }
        true
    }
}

fn strip_prefix_ignore_ascii_case<'a>(s: &'a str, prefix_lower: &str) -> Option<&'a str> {
    let pb = prefix_lower.as_bytes();
    s.as_bytes()
        .get(..pb.len())
        .filter(|head| head.eq_ignore_ascii_case(pb))
        .map(|_| &s[pb.len()..])
}

/// Small list of ultra-common English function words that dilute multi-word natural queries
/// like `"post an instagram story from the mac"`.
fn is_english_stopword(lower: &str) -> bool {
    matches!(
        lower,
        "a" | "an"
            | "the"
            | "and"
            | "or"
            | "of"
            | "to"
            | "in"
            | "on"
            | "at"
            | "by"
            | "for"
            | "from"
            | "with"
            | "is"
            | "it"
            | "be"
            | "as"
            | "this"
            | "that"
    )
}
