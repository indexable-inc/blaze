//! Unified Google-style BM25F + Structural + Proximity + Recency ranking engine
//! with anti-spam stem folding and project-level MMR diversification.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, zero `unsafe`, explicit allocators.
//! 100% deterministic output: identical tie-breaking independent of parallel walk order.

use blaze_hash::{FixedState, Map, MapOpts};
use blaze_own::{SharedAlloc, String as OwnString, Vec as OwnVec};
use blaze_search::graph::{EntityGraph, authority_boost};
use blaze_search::model::{DocId, Edge, EdgeKind};
use blaze_search::normalize::{ScriptKind, dominant_script, for_each_token};
use blaze_search::signals::{
    DEFAULT_FRECENCY_HALF_LIFE_MS, DEFAULT_NAVBOOST_HALF_LIFE_MS, SignalLedger,
};

use crate::ignore::FileClass;
use crate::query::{MAX_TERMS, Query};
use crate::signals::doc_id_for_rel_path;
use crate::simd_scan::{ContentScan, Snippet};
use crate::tokenize::{
    MatchKind, TokenMatch, basename_stem, canonical_stem_into, contains_ignore_ascii_case,
    default_project_bucket, find_token_sequence_span, match_name_term_cased, split_path,
};

/// Maximum candidate nodes included in `EntityGraph` PageRank (bounds authority compute to < 0.2 ms).
const MAX_GRAPH_NODES: usize = 512;

/// Multiplicative scaling constants fusing `blaze-search` signals with `bfind` BM25F.
const FRECENCY_SCALE: f32 = 8.0;
const NAVBOOST_SCALE: f32 = 25.0;
const AUTHORITY_SCALE: f32 = 6.0;
const RRF_SCALE: f32 = 1_000.0;

/// Whether a candidate is a directory or a regular file.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EntryKind {
    Dir,
    File,
}

/// Raw path-level match summary computed in-flight during directory traversal (zero file I/O).
#[derive(Clone, Copy, Debug)]
pub struct PathMatchSummary {
    /// Best match quality achieved on the basename (`ExactName`, `ExactToken`, `PrefixToken`, ...).
    pub best_basename_kind: MatchKind,
    /// Best match quality achieved anywhere on the full relative path.
    pub best_path_kind: MatchKind,
    /// Sum of boundary-aware weights on the basename across distinct matched query terms.
    pub basename_weight: f32,
    /// Sum of boundary-aware weights on parent path segments across distinct matched query terms.
    pub parent_weight: f32,
    /// Bitmask of `clause_id`s matched on the basename.
    pub basename_clause_mask: u64,
    /// Bitmask of `clause_id`s matched anywhere in the path (basename + parents).
    pub path_clause_mask: u64,
    /// Bitmask of `term_idx` matched as `ExactName`/`ExactToken` on path.
    pub exact_term_mask: u64,
    /// Bitmask of `term_idx` matched as `PrefixToken`/`Substring`/`Subsequence` on path.
    pub non_exact_term_mask: u64,
    /// Number of distinct positive terms (including OR branches) matched in the basename.
    pub distinct_basename_terms: u16,
    /// Number of distinct positive terms matched anywhere in the path.
    pub distinct_path_terms: u16,
    /// Number of quoted phrases matched on the path (literal or identifier-style token sequence).
    pub phrase_hits: u32,
    /// True if an excluded `-term` matched the path.
    pub excluded: bool,
}

impl PathMatchSummary {
    #[inline(always)]
    pub const fn empty() -> Self {
        Self {
            best_basename_kind: MatchKind::None,
            best_path_kind: MatchKind::None,
            basename_weight: 0.0,
            parent_weight: 0.0,
            basename_clause_mask: 0,
            path_clause_mask: 0,
            exact_term_mask: 0,
            non_exact_term_mask: 0,
            distinct_basename_terms: 0,
            distinct_path_terms: 0,
            phrase_hits: 0,
            excluded: false,
        }
    }

    #[inline(always)]
    pub const fn any_hit(self) -> bool {
        (self.distinct_path_terms > 0 || self.phrase_hits > 0) && !self.excluded
    }
}

/// Evaluates `rel_path` (with `basename` and `parent`) against `query` with zero heap allocation.
/// Uses a fast NEON/SSE2 `memchr2` rarest-byte pre-check to reject 90%+ of non-matching paths in ~2 ns!
pub fn score_path_against_query(rel_path: &str, query: &Query<'_>, allow_fuzzy: bool) -> PathMatchSummary {
    let mut summary = PathMatchSummary::empty();

    let rel_bytes = rel_path.as_bytes();
    let term_count = query.terms.len().min(MAX_TERMS);
    let path_is_ascii = rel_path.is_ascii();

    // Fast cross-script path when `rel_path` contains non-ASCII UTF-8 (e.g. `café.md`, `インスタ.md`, `數據.txt`):
    // uses zero-allocation `blaze_search::normalize::for_each_token`!
    if !path_is_ascii {
        return score_path_cross_script(rel_path, query, term_count);
    }

    // Ultra-fast SIMD pre-filter (pure ASCII path):
    // - When `!allow_fuzzy` (default walk & index path scan), a term CANNOT match any segment
    //   unless its lowercase bytes occur contiguously in `rel_path`! Checking `memchr2` +
    //   `eq_ignore_ascii_case` rejects 99.6%+ of paths (vs ~35% for single-byte anchor!) and
    //   tracks an exact `term_hit_mask` so we skip non-matching terms completely below!
    let case_sensitive = query.case_sensitive;
    let mut candidate_term_mask = 0u64;
    for (ti, term) in query.terms.iter().take(term_count).enumerate() {
        if term.is_non_ascii {
            continue;
        }
        let hit = if !allow_fuzzy {
            has_term_in_path_simd(rel_bytes, term, case_sensitive)
        } else if case_sensitive {
            let raw_b = term.bytes_raw();
            raw_b.get(term.anchor_idx).is_some_and(|&b| blaze_memchr::memchr(b, rel_bytes).is_some())
        } else if term.anchor_lo == term.anchor_hi {
            blaze_memchr::memchr(term.anchor_lo, rel_bytes).is_some()
        } else {
            blaze_memchr::memchr2(term.anchor_lo, term.anchor_hi, rel_bytes).is_some()
        };
        if hit {
            candidate_term_mask |= 1u64 << ti;
        }
    }
    if candidate_term_mask == 0 {
        return summary;
    }

    // Check `-excluded` terms against path.
    for ex in query.excludes.iter() {
        if has_term_in_path_simd(rel_bytes, ex, case_sensitive) {
            let ex_bytes = if case_sensitive || ex.is_compound_ident {
                ex.bytes_raw()
            } else {
                ex.bytes_lower()
            };
            let m = match_name_term_cased(rel_path, ex_bytes, case_sensitive, false);
            if m.kind >= MatchKind::ExactToken {
                summary.excluded = true;
                return summary;
            }
        }
    }

    let (parent, basename) = split_path(rel_path);

    for (ti, term) in query.terms.iter().take(term_count).enumerate() {
        if (candidate_term_mask & (1u64 << ti)) == 0 {
            continue;
        }
        let stop_scale = (if term.is_stopword { 0.25 } else { 1.0 }) * term.boost;
        let term_bytes = if case_sensitive || term.is_compound_ident {
            term.bytes_raw()
        } else {
            term.bytes_lower()
        };
        let bm = match_name_term_cased(basename, term_bytes, case_sensitive, allow_fuzzy);

        let mut best_parent = TokenMatch::NONE;
        if !parent.is_empty() {
            for seg in parent.split('/') {
                if seg.is_empty() {
                    continue;
                }
                let sm = match_name_term_cased(seg, term_bytes, case_sensitive, false);
                if sm.kind > best_parent.kind
                    || (sm.kind == best_parent.kind && sm.coverage > best_parent.coverage)
                {
                    best_parent = sm;
                }
            }
        }

        if bm.is_hit() {
            summary.distinct_basename_terms += 1;
            summary.basename_weight += bm.weight() * stop_scale;
            if bm.kind > summary.best_basename_kind {
                summary.best_basename_kind = bm.kind;
            }
            if (term.clause_id as usize) < 64 {
                summary.basename_clause_mask |= 1u64 << term.clause_id;
            }
        }

        let overall = if bm.kind >= best_parent.kind { bm } else { best_parent };
        if overall.is_hit() {
            summary.distinct_path_terms += 1;
            if !bm.is_hit() {
                summary.parent_weight += best_parent.weight() * stop_scale;
            } else if best_parent.is_hit() {
                // Both parent and basename match -> small reinforcement.
                summary.parent_weight += best_parent.weight() * 0.25 * stop_scale;
            }
            if overall.kind > summary.best_path_kind {
                summary.best_path_kind = overall.kind;
            }
            if (term.clause_id as usize) < 64 {
                summary.path_clause_mask |= 1u64 << term.clause_id;
            }
            if overall.kind >= MatchKind::ExactToken {
                summary.exact_term_mask |= 1u64 << ti;
            } else {
                summary.non_exact_term_mask |= 1u64 << ti;
            }
        }
    }

    // Check quoted phrases on path / basename (literal or identifier-style token sequence such as
    // `"this is cool"` matching `ThisIsCool.rs`, `this_is_cool.rs`, `THIS_IS_COOL.rs`, `this-is-cool.rs`).
    for phrase in query.phrases.iter() {
        if path_matches_phrase(rel_bytes, phrase.as_bytes(), case_sensitive) {
            summary.phrase_hits += 1;
        }
    }

    summary
}

#[inline]
fn path_matches_phrase(path_bytes: &[u8], phrase: &[u8], case_sensitive: bool) -> bool {
    if phrase.is_empty() {
        return false;
    }
    if case_sensitive {
        return blaze_memchr::memmem::find(path_bytes, phrase).is_some();
    }
    contains_ignore_ascii_case(path_bytes, phrase)
        || find_token_sequence_span(path_bytes, phrase).is_some()
}

/// Zero-allocation cross-script path matcher using `blaze_search::normalize::for_each_token`.
/// Handles diacritic folding (`café.md` <-> `cafe`), Katakana <-> Hiragana (`インスタ.md` <->
/// `いんすた`), Traditional <-> Simplified Hanzi (`數據.md` <-> `数据`), and CJK bigrams.
fn score_path_cross_script(rel_path: &str, query: &Query<'_>, term_count: usize) -> PathMatchSummary {
    let mut summary = PathMatchSummary::empty();

    // Check exclusions on folded path tokens.
    if !query.excludes.is_empty() {
        let mut excluded = false;
        for_each_token(rel_path, |tok, _, _, _| {
            if excluded {
                return;
            }
            for ex in query.excludes.iter() {
                if tok == ex.lower.as_str() {
                    excluded = true;
                    return;
                }
            }
        });
        if excluded {
            summary.excluded = true;
            return summary;
        }
    }

    let (parent, basename) = split_path(rel_path);
    let stem = basename_stem(basename);

    for (ti, term) in query.terms.iter().take(term_count).enumerate() {
        let needle = term.lower.as_str();
        if needle.is_empty() {
            continue;
        }
        let is_cjk = matches!(term.script, ScriptKind::Han | ScriptKind::Kana | ScriptKind::Hangul);
        let stop_scale = (if term.is_stopword { 0.25 } else { 1.0 }) * term.boost;

        let mut bm = match_segment_cross_script(basename, stem, needle, is_cjk);
        if !bm.is_hit() && !term.is_non_ascii && term.is_compound_ident {
            bm = match_name_term_cased(basename, term.bytes_raw(), false, false);
        }
        let mut best_parent = TokenMatch::NONE;
        if !parent.is_empty() {
            for seg in parent.split('/') {
                if seg.is_empty() {
                    continue;
                }
                let mut sm = match_segment_cross_script(seg, seg, needle, is_cjk);
                if !sm.is_hit() && !term.is_non_ascii && term.is_compound_ident {
                    sm = match_name_term_cased(seg, term.bytes_raw(), false, false);
                }
                if sm.kind > best_parent.kind
                    || (sm.kind == best_parent.kind && sm.coverage > best_parent.coverage)
                {
                    best_parent = sm;
                }
            }
        }

        if bm.is_hit() {
            summary.distinct_basename_terms += 1;
            summary.basename_weight += bm.weight() * stop_scale;
            if bm.kind > summary.best_basename_kind {
                summary.best_basename_kind = bm.kind;
            }
            if (term.clause_id as usize) < 64 {
                summary.basename_clause_mask |= 1u64 << term.clause_id;
            }
        }

        let overall = if bm.kind >= best_parent.kind { bm } else { best_parent };
        if overall.is_hit() {
            summary.distinct_path_terms += 1;
            if !bm.is_hit() {
                summary.parent_weight += best_parent.weight() * stop_scale;
            } else if best_parent.is_hit() {
                summary.parent_weight += best_parent.weight() * 0.25 * stop_scale;
            }
            if overall.kind > summary.best_path_kind {
                summary.best_path_kind = overall.kind;
            }
            if (term.clause_id as usize) < 64 {
                summary.path_clause_mask |= 1u64 << term.clause_id;
            }
            if overall.kind >= MatchKind::ExactToken {
                summary.exact_term_mask |= 1u64 << ti;
            } else {
                summary.non_exact_term_mask |= 1u64 << ti;
            }
        }
    }

    for phrase in query.phrases.iter() {
        if path_matches_phrase(rel_path.as_bytes(), phrase.as_bytes(), query.case_sensitive) {
            summary.phrase_hits += 1;
        }
    }

    summary
}

fn match_segment_cross_script(seg: &str, stem: &str, needle: &str, is_cjk: bool) -> TokenMatch {
    let mut best = TokenMatch::NONE;
    let mut stem_tok_count = 0usize;
    let mut stem_exact = false;
    for_each_token(stem, |tok, _, _, _| {
        stem_tok_count += 1;
        if tok == needle {
            stem_exact = true;
        }
    });
    if stem_exact && stem_tok_count == 1 {
        return TokenMatch { kind: MatchKind::ExactName, coverage: 1.0 };
    }
    for_each_token(seg, |tok, _, _, _| {
        if tok == needle {
            best = TokenMatch { kind: MatchKind::ExactToken, coverage: 1.0 };
        } else if is_cjk && tok.len() > needle.len() && tok.contains(needle) {
            if best.kind < MatchKind::ExactToken {
                best = TokenMatch { kind: MatchKind::ExactToken, coverage: 1.0 };
            }
        } else if tok.len() > needle.len() && tok.starts_with(needle) {
            let cov = (needle.len() as f32 / tok.len() as f32).clamp(0.1, 1.0);
            if best.kind < MatchKind::PrefixToken
                || (best.kind == MatchKind::PrefixToken && cov > best.coverage)
            {
                best = TokenMatch { kind: MatchKind::PrefixToken, coverage: cov };
            }
        } else if tok.len() > needle.len() && tok.contains(needle) {
            let cov = (needle.len() as f32 / tok.len() as f32).clamp(0.1, 1.0);
            if best.kind < MatchKind::Substring
                || (best.kind == MatchKind::Substring && cov > best.coverage)
            {
                best = TokenMatch { kind: MatchKind::Substring, coverage: cov };
            }
        }
    });
    best
}

/// Fast SIMD rarest-byte-anchored substring check for paths (honoring `case_sensitive`).
#[inline]
fn has_term_in_path_simd(
    haystack: &[u8],
    term: &crate::query::QueryTerm<'_>,
    case_sensitive: bool,
) -> bool {
    if !case_sensitive && term.is_compound_ident && find_token_sequence_span(haystack, term.bytes_raw()).is_some() {
        return true;
    }
    let needle = if case_sensitive { term.bytes_raw() } else { term.bytes_lower() };
    let nlen = needle.len();
    if nlen == 0 || haystack.len() < nlen {
        return false;
    }
    let anchor_idx = term.anchor_idx.min(nlen - 1);
    let anchor_exact = needle[anchor_idx];
    let same_case = case_sensitive || term.anchor_lo == term.anchor_hi;
    let mut search_from = anchor_idx;
    let max_anchor_pos = haystack.len() - (nlen - anchor_idx);
    while search_from <= max_anchor_pos {
        let slice = &haystack[search_from..=max_anchor_pos];
        let rel = if case_sensitive {
            blaze_memchr::memchr(anchor_exact, slice)
        } else if same_case {
            blaze_memchr::memchr(term.anchor_lo, slice)
        } else {
            blaze_memchr::memchr2(term.anchor_lo, term.anchor_hi, slice)
        };
        let Some(rel_pos) = rel else {
            return false;
        };
        let anchor_pos = search_from + rel_pos;
        let start = anchor_pos - anchor_idx;
        let matched = if case_sensitive {
            &haystack[start..start + nlen] == needle
        } else {
            haystack[start..start + nlen].eq_ignore_ascii_case(needle)
        };
        if matched {
            return true;
        }
        search_from = anchor_pos + 1;
    }
    false
}

/// One raw candidate collected by a worker thread before corpus-wide IDF scoring.
#[derive(Debug)]
pub struct Candidate<'a> {
    pub kind: EntryKind,
    /// Relative path from the search root (using `/` separators).
    pub rel_path: OwnString<SharedAlloc<'a>>,
    /// Project bucket for diversification (either nearest project-root ancestor or top 1–2 segments).
    pub project_bucket: OwnString<SharedAlloc<'a>>,
    /// Depth from search root (root children = depth 1).
    pub depth: u16,
    /// True if this directory directly contains a project marker (`.git`, `Cargo.toml`, `package.json`, `README.md`, ...).
    pub is_project_root: bool,
    /// Last modification timestamp in whole Unix seconds (from `getattrlistbulk` / `stat`), 0 if unknown.
    pub mtime_secs: u64,
    /// File size in bytes (0 for directories).
    pub file_size: u64,
    /// File class prior.
    pub file_class: FileClass,
    /// Path-level match summary.
    pub path_match: PathMatchSummary,
    /// Optional content scan result (for files whose bytes matched `query`).
    pub content: Option<ContentScan<'a>>,
    /// Extra additive score from multimodal / symbol / GPU visual similarity signals (default `0.0`).
    pub extra_score: f32,
    /// Extra multiplicative boost from symbol definitions / field matches (default `1.0`).
    pub extra_boost: f32,
    /// High-priority snippets (e.g. exact `fn:` definition line, video timestamp cue, PDF meta, GPU similarity).
    pub meta_snippets: OwnVec<Snippet<'a>, SharedAlloc<'a>>,
}

/// Corpus-wide statistics aggregated across all worker threads for exact BM25F IDF.
#[derive(Clone, Debug)]
pub struct CorpusStats {
    pub total_dirs_scanned: u64,
    pub total_files_scanned: u64,
    pub total_files_read: u64,
    pub total_bytes_read: u64,
    pub total_doc_len_sum: u64,
    /// Per-term exact-word document frequency (files + dirs where term matched as exact word/token).
    pub df_exact: [u64; MAX_TERMS],
    /// Per-term total document frequency (including prefix/substring).
    pub df_any: [u64; MAX_TERMS],
    /// True if any walk bound (`max_dirs`, `max_files`, `timeout`) was reached.
    pub hit_limit: Option<&'static str>,
}

impl Default for CorpusStats {
    fn default() -> Self {
        Self {
            total_dirs_scanned: 0,
            total_files_scanned: 0,
            total_files_read: 0,
            total_bytes_read: 0,
            total_doc_len_sum: 0,
            df_exact: [0; MAX_TERMS],
            df_any: [0; MAX_TERMS],
            hit_limit: None,
        }
    }
}

impl CorpusStats {
    pub fn merge(&mut self, other: &CorpusStats) {
        self.total_dirs_scanned += other.total_dirs_scanned;
        self.total_files_scanned += other.total_files_scanned;
        self.total_files_read += other.total_files_read;
        self.total_bytes_read += other.total_bytes_read;
        self.total_doc_len_sum += other.total_doc_len_sum;
        for i in 0..MAX_TERMS {
            self.df_exact[i] += other.df_exact[i];
            self.df_any[i] += other.df_any[i];
        }
        if self.hit_limit.is_none() {
            self.hit_limit = other.hit_limit;
        }
    }
}

/// Compact match provenance tags shown alongside each result.
#[derive(Clone, Copy, Debug, Default)]
pub struct MatchTags {
    pub matched_dir: bool,
    pub matched_name: bool,
    pub matched_path: bool,
    pub matched_content: bool,
    pub matched_navboost: bool,
    pub has_exact_token: bool,
    pub has_phrase: bool,
    pub prefix_only: bool,
    pub is_project_root: bool,
}

/// Transparent 5-signal additive score breakdown explaining why a hit ranked where it did.
///
/// Every component (`lexical`, `frecency`, `navboost_vote`, `authority`, `rrf`) is the exact
/// contribution fused into `total`.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct ScoreBreakdown {
    pub lexical: f32,
    pub frecency: f32,
    pub navboost_vote: f32,
    pub authority: f32,
    pub rrf: f32,
    pub total: f32,
}

/// Optional external behavioral + graph ranking signals injected into [`rank_and_diversify_with_signals`].
#[derive(Default)]
pub struct RankSignals<'a> {
    /// Persistent `BSG1` behavioral signal ledger (frecency + Navboost votes).
    pub ledger: Option<&'a SignalLedger<SharedAlloc<'a>>>,
    /// Order-independent query signature(s) for Navboost lookup (main query + RRF branches).
    pub query_sigs: &'a [u64],
    /// Canonical root prefix joined with `rel_path` when hashing into [`DocId`] (empty => hash `rel_path`).
    pub root_prefix: &'a str,
    /// Current wall clock Unix time in milliseconds (0 => `cfg.now_secs * 1000`).
    pub now_ms: u64,
    /// Optional git co-change groups (each group is a slice of [`DocId`]s modified together).
    pub cochange_groups: &'a [&'a [DocId]],
}

/// A fully scored result ready for display or overflow spill output.
#[derive(Debug)]
pub struct RankedHit<'a> {
    pub kind: EntryKind,
    pub rel_path: OwnString<SharedAlloc<'a>>,
    pub project_bucket: OwnString<SharedAlloc<'a>>,
    pub canonical_stem: OwnString<SharedAlloc<'a>>,
    pub depth: u16,
    pub file_size: u64,
    pub score: f32,
    pub breakdown: ScoreBreakdown,
    pub script: ScriptKind,
    pub tags: MatchTags,
    pub snippets: OwnVec<Snippet<'a>, SharedAlloc<'a>>,
    /// Number of similar stem/project hits folded underneath this representative in the top view.
    pub folded_similar: u32,
}

/// Summary of a collapsed spam cluster (e.g. `install*` or `os/`).
#[derive(Debug)]
pub struct FoldedCluster<'a> {
    pub label: OwnString<SharedAlloc<'a>>,
    pub kind: ClusterKind,
    pub omitted_count: u32,
    pub shown_count: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClusterKind {
    Stem,
    Project,
}

/// Ranking & diversification policy knobs.
#[derive(Clone, Copy, Debug)]
pub struct RankConfig {
    /// Maximum results displayed in the main terminal view (default: 20).
    pub display_limit: usize,
    /// Maximum matching directories shown in the dedicated top `DIRS` section (default: 5).
    pub max_top_dirs: usize,
    /// Max hits sharing the same canonical basename stem when matched only by prefix (default: 1 —
    /// fixes 20x `install.sh`!).
    pub max_per_prefix_stem: u32,
    /// Max hits sharing the same canonical basename stem when matched by exact token (default: 3).
    pub max_per_exact_stem: u32,
    /// Max hits from any single project bucket in the diversified top view (default: 3 —
    /// fixes 20x `os/`!).
    pub max_per_project: u32,
    /// Current wall clock Unix seconds for recency tie-breaking (injected from driver; 0 disables).
    pub now_secs: u64,
}

impl Default for RankConfig {
    fn default() -> Self {
        Self {
            display_limit: 20,
            max_top_dirs: 5,
            max_per_prefix_stem: 1,
            max_per_exact_stem: 3,
            max_per_project: 3,
            now_secs: 0,
        }
    }
}

/// Final ranked output split into the diversified top view, folded cluster hints, and the full
/// ranked list (used to write the overflow spill file when `total_matches > shown`).
#[derive(Debug)]
pub struct SearchOutcome<'a> {
    /// Top matching directories (shown first so project/folder names like `andrewgazelka/insta-story/`
    /// are spotted immediately!).
    pub top_dirs: OwnVec<RankedHit<'a>, SharedAlloc<'a>>,
    /// Top diversified file/content results.
    pub top_results: OwnVec<RankedHit<'a>, SharedAlloc<'a>>,
    /// Complete ranked list of ALL matches (for overflow spill file or `--all`).
    pub all_ranked: OwnVec<RankedHit<'a>, SharedAlloc<'a>>,
    /// Collapsed stem/project clusters omitted from the top view.
    pub folded_clusters: OwnVec<FoldedCluster<'a>, SharedAlloc<'a>>,
    /// Total distinct projects represented across all matches.
    pub total_projects: usize,
}

/// Scores every [`Candidate`] with corpus-wide BM25F + structural priors + graph authority,
/// sorts deterministically, and applies Google-style anti-spam stem folding + project diversification (MMR).
pub fn rank_and_diversify<'a>(
    candidates: OwnVec<Candidate<'a>, SharedAlloc<'a>>,
    stats: &CorpusStats,
    query: &Query<'_>,
    cfg: RankConfig,
    alloc: SharedAlloc<'a>,
) -> SearchOutcome<'a> {
    rank_and_diversify_with_signals(candidates, stats, query, &RankSignals::default(), cfg, alloc)
}

/// Scores every [`Candidate`] fusing all 5 signals:
/// 1. Corpus-wide BM25F + path/directory/proximity/recency (`lexical`)
/// 2. Persistent `BSG1` behavioral frecency (`frecency`)
/// 3. Query-scoped Navboost voting (`navboost_vote`, including OOV voted codenames!)
/// 4. `blaze_search::graph::EntityGraph` PageRank authority (directory/project hubs + git co-change)
/// 5. Optional multi-branch RRF (`rrf`, populated by [`fuse_branches_rrf`])
pub fn rank_and_diversify_with_signals<'a>(
    candidates: OwnVec<Candidate<'a>, SharedAlloc<'a>>,
    stats: &CorpusStats,
    query: &Query<'_>,
    signals: &RankSignals<'_>,
    cfg: RankConfig,
    alloc: SharedAlloc<'a>,
) -> SearchOutcome<'a> {
    let total_docs = (stats.total_files_scanned + stats.total_dirs_scanned).max(1) as f32;
    let avg_dl = if stats.total_files_read > 0 {
        (stats.total_doc_len_sum as f32 / stats.total_files_read as f32).max(20.0)
    } else {
        120.0
    };

    // Precompute corpus-wide exact & any IDF per query term!
    // Exact-token IDF is what separates rare `insta` (df_exact = 3 -> IDF ~ 9.7)
    // from ubiquitous `install*` (df_any = 400 -> IDF ~ 5.0)!
    let term_count = query.terms.len().min(MAX_TERMS);
    let mut idf_exact = [1.0f32; MAX_TERMS];
    let mut idf_any = [1.0f32; MAX_TERMS];
    for i in 0..term_count {
        let de = stats.df_exact[i] as f32;
        let da = stats.df_any[i] as f32;
        idf_exact[i] = bm25_idf(total_docs, de);
        idf_any[i] = bm25_idf(total_docs, da);
    }

    let sig_clauses = query.significant_clause_count().max(1) as f32;
    let now_ms = if signals.now_ms > 0 {
        signals.now_ms
    } else {
        cfg.now_secs.saturating_mul(1000)
    };

    let has_ledger = signals.ledger.is_some_and(|l| !l.is_empty());

    let mut scored = OwnVec::new_in(alloc);
    let _ = scored.try_reserve(candidates.len());

    for cand in candidates.into_iter() {
        let mut score_res =
            score_one(&cand, query, &idf_exact, &idf_any, avg_dl, sig_clauses, cfg.now_secs);
        let (frecency, navboost_vote) = if has_ledger {
            let doc_id = doc_id_for_rel_path(signals.root_prefix, cand.rel_path.as_str());
            compute_behavioral_signals(signals, doc_id, now_ms)
        } else {
            (0.0, 0.0)
        };

        // Keep candidate if lexically matched OR explicitly boosted by a positive Navboost vote (OOV alias!).
        if score_res.score <= 0.0 && navboost_vote <= 0.0 {
            continue;
        }
        if navboost_vote > 0.0 {
            score_res.tags.matched_navboost = true;
            if score_res.score <= 0.0 {
                score_res.tags.prefix_only = false;
            }
        }

        let content_script = cand.content.as_ref().map(|c| c.script).unwrap_or(ScriptKind::Other);
        let script = if content_script != ScriptKind::Other {
            content_script
        } else {
            let ps = dominant_script(cand.rel_path.as_str());
            if ps != ScriptKind::Other { ps } else { ScriptKind::Latin }
        };

        let (_, basename) = split_path(cand.rel_path.as_str());
        let mut stem = OwnString::new_in(alloc);
        canonical_stem_into(basename, &mut stem);

        let project_bucket = if !cand.project_bucket.is_empty() {
            cand.project_bucket
        } else {
            let mut pb = OwnString::new_in(alloc);
            let _ = pb.try_push_str(default_project_bucket(cand.rel_path.as_str()));
            pb
        };

        let mut snippets = cand.meta_snippets;
        if let Some(c) = cand.content {
            for snip in c.snippets.into_iter() {
                if snippets.len() >= 3 {
                    break;
                }
                let _ = snippets.try_push(snip);
            }
        }

        let lexical = score_res.score;
        let prelim_total = combine_signal_total(lexical, frecency, navboost_vote, 0.0, 0.0);
        let breakdown = ScoreBreakdown {
            lexical,
            frecency,
            navboost_vote,
            authority: 0.0,
            rrf: 0.0,
            total: prelim_total,
        };

        let _ = scored.try_push(RankedHit {
            kind: cand.kind,
            rel_path: cand.rel_path,
            project_bucket,
            canonical_stem: stem,
            depth: cand.depth,
            file_size: cand.file_size,
            score: prelim_total,
            breakdown,
            script,
            tags: score_res.tags,
            snippets,
            folded_similar: 0,
        });
    }

    // Fuse `blaze_search::graph::EntityGraph` PageRank authority (directory/project hubs + git co-change)!
    apply_graph_authority(scored.as_mut_slice(), signals, alloc);

    diversify_ranked_hits(scored, cfg, alloc)
}

/// Fuses multiple cross-language / expanded query branches via Reciprocal Rank Fusion
/// (`weight / (rrf_k + rank)`), then fuses behavioral frecency, Navboost votes, and
/// `EntityGraph` PageRank authority with deterministic diversification.
pub fn fuse_branches_rrf<'a>(
    branch_results: &[(f32, SearchOutcome<'a>)],
    rrf_k: f32,
    signals: &RankSignals<'_>,
    cfg: RankConfig,
    alloc: SharedAlloc<'a>,
) -> SearchOutcome<'a> {
    let k = if rrf_k.is_finite() && rrf_k > 0.0 { rrf_k } else { 60.0 };
    let now_ms = if signals.now_ms > 0 {
        signals.now_ms
    } else {
        cfg.now_secs.saturating_mul(1000)
    };

    // Deduplicate hits across branches by `(kind_byte, rel_path)` preserving best metadata/snippets.
    let mut index_by_key: Map<OwnString<SharedAlloc<'a>>, usize, FixedState, SharedAlloc<'a>> =
        Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(64) });
    let mut fused: OwnVec<RankedHit<'a>, SharedAlloc<'a>> = OwnVec::new_in(alloc);
    let mut raw_lexical_best: OwnVec<f32, SharedAlloc<'a>> = OwnVec::new_in(alloc);

    for (branch_weight, outcome) in branch_results.iter() {
        let w = if branch_weight.is_finite() && *branch_weight > 0.0 { *branch_weight } else { 1.0 };
        for (rank_zero, hit) in outcome.all_ranked.iter().enumerate() {
            let rank_one = (rank_zero + 1) as f32;
            let rrf_contrib = (w / (k + rank_one)) * RRF_SCALE;

            let mut key = OwnString::new_in(alloc);
            let _ = key.try_push(if hit.kind == EntryKind::Dir { 'D' } else { 'F' });
            let _ = key.try_push(':');
            let _ = key.try_push_str(hit.rel_path.as_str());

            if let Some(&idx) = index_by_key.get(&key) {
                let slot = &mut fused.as_mut_slice()[idx];
                slot.breakdown.rrf += rrf_contrib;
                if hit.breakdown.lexical > raw_lexical_best.as_slice()[idx] {
                    raw_lexical_best.as_mut_slice()[idx] = hit.breakdown.lexical;
                }
                if slot.script == ScriptKind::Other && hit.script != ScriptKind::Other {
                    slot.script = hit.script;
                }
                slot.tags = merge_tags(slot.tags, hit.tags);
                for snip in hit.snippets.iter() {
                    if slot.snippets.len() >= 3 {
                        break;
                    }
                    let already = slot.snippets.iter().any(|s| s.line_no == snip.line_no);
                    if !already {
                        let mut text = OwnString::new_in(alloc);
                        let _ = text.try_push_str(snip.text.as_str());
                        let _ = slot.snippets.try_push(Snippet {
                            line_no: snip.line_no,
                            text,
                            distinct_clauses: snip.distinct_clauses,
                            has_phrase: snip.has_phrase,
                        });
                    }
                }
            } else {
                let idx = fused.len();
                let mut cloned = clone_hit(hit, alloc);
                cloned.breakdown.rrf = rrf_contrib;
                let _ = raw_lexical_best.try_push(hit.breakdown.lexical);
                let _ = fused.try_push(cloned);
                let _ = index_by_key.insert(key, idx);
            }
        }
    }

    // Recompute compressed lexical tie-breaker + behavioral signals across all fused candidates so
    // RRF genuinely governs cross-language fusion regardless of per-branch BM25 scale differences!
    for (idx, hit) in fused.as_mut_slice().iter_mut().enumerate() {
        let best_lex = raw_lexical_best.as_slice()[idx];
        let lexical_norm = if best_lex > 0.0 { 0.5 * ln_f32(1.0 + best_lex) } else { 0.0 };
        let doc_id = doc_id_for_rel_path(signals.root_prefix, hit.rel_path.as_str());
        let (frecency, navboost_vote) = compute_behavioral_signals(signals, doc_id, now_ms);
        let rrf = hit.breakdown.rrf;
        let total = combine_signal_total(lexical_norm, frecency, navboost_vote, 0.0, rrf);
        hit.breakdown = ScoreBreakdown {
            lexical: lexical_norm,
            frecency,
            navboost_vote,
            authority: 0.0,
            rrf,
            total,
        };
        hit.score = total;
    }

    apply_graph_authority(fused.as_mut_slice(), signals, alloc);
    diversify_ranked_hits(fused, cfg, alloc)
}

#[inline]
fn signed_log1p(x: f32) -> f32 {
    if !x.is_finite() || x == 0.0 {
        return 0.0;
    }
    let mag = if x < 0.0 { ln_f32(1.0 - x) } else { ln_f32(1.0 + x) };
    if x < 0.0 { -mag } else { mag }
}

fn compute_behavioral_signals(signals: &RankSignals<'_>, doc_id: DocId, now_ms: u64) -> (f32, f32) {
    let Some(ledger) = signals.ledger else {
        return (0.0, 0.0);
    };
    if ledger.is_empty() {
        return (0.0, 0.0);
    }
    let frec_raw = ledger.frecency_score(doc_id, now_ms, DEFAULT_FRECENCY_HALF_LIFE_MS);
    let frecency = signed_log1p(frec_raw) * FRECENCY_SCALE;

    let mut nav_raw = 0.0f32;
    for &sig in signals.query_sigs {
        if sig != 0 {
            nav_raw += ledger.navboost_score(sig, doc_id, now_ms, DEFAULT_NAVBOOST_HALF_LIFE_MS);
        }
    }
    let navboost_vote = nav_raw.clamp(-5.0, 5.0) * NAVBOOST_SCALE;
    (frecency, navboost_vote)
}

#[inline]
fn combine_signal_total(
    lexical: f32,
    frecency: f32,
    navboost_vote: f32,
    authority: f32,
    rrf: f32,
) -> f32 {
    let raw = lexical + frecency + navboost_vote + authority + rrf;
    if raw > 0.0 {
        raw
    } else if lexical > 0.0 || rrf > 0.0 {
        0.01
    } else {
        0.0
    }
}

/// Builds a bounded `blaze_search::graph::EntityGraph` over the top `MAX_GRAPH_NODES` candidates
/// (parent directory / project-root hubs + sibling directory references + git co-change groups),
/// runs deterministic PageRank, and adds `authority_boost(pr) * AUTHORITY_SCALE` to each candidate!
fn apply_graph_authority<'a>(
    scored: &mut [RankedHit<'a>],
    signals: &RankSignals<'_>,
    alloc: SharedAlloc<'a>,
) {
    if scored.len() < 2 {
        return;
    }

    // Sort preliminarily so if `scored.len() > MAX_GRAPH_NODES`, PageRank runs over the top candidates.
    scored.sort_unstable_by(|a, b| {
        b.score
            .total_cmp(&a.score)
            .then_with(|| a.depth.cmp(&b.depth))
            .then_with(|| a.rel_path.as_bytes().cmp(b.rel_path.as_bytes()))
    });

    let n = scored.len().min(MAX_GRAPH_NODES);
    let mut graph = EntityGraph::new_in(alloc);

    // Map directory path -> node index, and DocId -> node index (for co-change edges).
    let mut dir_to_idx: Map<OwnString<SharedAlloc<'a>>, u32, FixedState, SharedAlloc<'a>> =
        Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(64) });
    let mut doc_to_idx: Map<DocId, u32, FixedState, SharedAlloc<'a>> =
        Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(n.min(512)) });
    // Track first representative per parent directory to form bounded hub cliques without O(N^2).
    let mut parent_hub: Map<OwnString<SharedAlloc<'a>>, u32, FixedState, SharedAlloc<'a>> =
        Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(64) });

    let has_cochange = !signals.cochange_groups.is_empty();
    for (i, hit) in scored.iter().take(n).enumerate() {
        let idx = i as u32;
        if hit.kind == EntryKind::Dir {
            let mut k = OwnString::new_in(alloc);
            let _ = k.try_push_str(hit.rel_path.as_str());
            let _ = dir_to_idx.insert(k, idx);
        }
        if has_cochange {
            let doc_id = doc_id_for_rel_path(signals.root_prefix, hit.rel_path.as_str());
            let _ = doc_to_idx.insert(doc_id, idx);
        }
    }

    // 1. Directory & project-hub edges (`EdgeKind::Parent` + sibling hub links).
    for (i, hit) in scored.iter().take(n).enumerate() {
        let src = DocId(i as u32);
        let (parent, _) = split_path(hit.rel_path.as_str());
        if !parent.is_empty() {
            let mut pk = OwnString::new_in(alloc);
            let _ = pk.try_push_str(parent);
            if let Some(&dir_idx) = dir_to_idx.get(&pk) {
                if dir_idx != i as u32 {
                    graph.add_edge(Edge {
                        src,
                        dst: DocId(dir_idx),
                        kind: EdgeKind::Parent,
                        weight: 1.0,
                    });
                }
            }
            if let Some(&hub_idx) = parent_hub.get(&pk) {
                if hub_idx != i as u32 {
                    graph.add_edge(Edge {
                        src,
                        dst: DocId(hub_idx),
                        kind: EdgeKind::Reference,
                        weight: 0.4,
                    });
                    graph.add_edge(Edge {
                        src: DocId(hub_idx),
                        dst: src,
                        kind: EdgeKind::Reference,
                        weight: 0.4,
                    });
                }
            } else {
                let _ = parent_hub.insert(pk, i as u32);
            }
        }
        if !hit.project_bucket.is_empty() && hit.project_bucket.as_str() != "." {
            let mut pb = OwnString::new_in(alloc);
            let _ = pb.try_push_str(hit.project_bucket.as_str());
            if let Some(&proj_idx) = dir_to_idx.get(&pb) {
                if proj_idx != i as u32 {
                    graph.add_edge(Edge {
                        src,
                        dst: DocId(proj_idx),
                        kind: EdgeKind::Parent,
                        weight: 0.75,
                    });
                }
            }
        }
    }

    // 2. Git co-change edges (`EntityGraph::add_cochange_group`).
    let mut local_group: OwnVec<DocId, SharedAlloc<'a>> = OwnVec::new_in(alloc);
    for group in signals.cochange_groups.iter() {
        local_group.clear();
        for &doc_id in group.iter() {
            if let Some(&node_idx) = doc_to_idx.get(&doc_id) {
                let local_id = DocId(node_idx);
                if !local_group.as_slice().contains(&local_id) {
                    let _ = local_group.try_push(local_id);
                }
            }
        }
        if local_group.len() >= 2 {
            graph.add_cochange_group(local_group.as_slice(), 1.2);
        }
    }

    if graph.edge_count() == 0 {
        return;
    }

    let pr = graph.compute_pagerank(n, 0.85, 20, 1e-4);
    for (i, hit) in scored.iter_mut().take(n).enumerate() {
        let auth = authority_boost(pr.as_slice()[i]) * AUTHORITY_SCALE;
        hit.breakdown.authority = auth;
        let total = combine_signal_total(
            hit.breakdown.lexical,
            hit.breakdown.frecency,
            hit.breakdown.navboost_vote,
            auth,
            hit.breakdown.rrf,
        );
        hit.breakdown.total = total;
        hit.score = total;
    }
}

fn merge_tags(a: MatchTags, b: MatchTags) -> MatchTags {
    MatchTags {
        matched_dir: a.matched_dir || b.matched_dir,
        matched_name: a.matched_name || b.matched_name,
        matched_path: a.matched_path || b.matched_path,
        matched_content: a.matched_content || b.matched_content,
        matched_navboost: a.matched_navboost || b.matched_navboost,
        has_exact_token: a.has_exact_token || b.has_exact_token,
        has_phrase: a.has_phrase || b.has_phrase,
        prefix_only: a.prefix_only && b.prefix_only,
        is_project_root: a.is_project_root || b.is_project_root,
    }
}

fn diversify_ranked_hits<'a>(
    mut scored: OwnVec<RankedHit<'a>, SharedAlloc<'a>>,
    cfg: RankConfig,
    alloc: SharedAlloc<'a>,
) -> SearchOutcome<'a> {
    // Track distinct projects across all matches.
    let mut all_projects: Map<OwnString<SharedAlloc<'a>>, u32, FixedState, SharedAlloc<'a>> =
        Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(64) });
    for hit in scored.iter() {
        increment_map(&mut all_projects, hit.project_bucket.as_str(), alloc);
    }

    // 100% deterministic total order: score desc -> depth asc -> rel_path bytes asc!
    scored.as_mut_slice().sort_unstable_by(|a, b| {
        b.score
            .total_cmp(&a.score)
            .then_with(|| a.depth.cmp(&b.depth))
            .then_with(|| a.rel_path.as_bytes().cmp(b.rel_path.as_bytes()))
    });

    // 1. Select top matching directories (dedicated DIRS section) with stem & project diversity!
    let mut top_dirs = OwnVec::new_in(alloc);
    let mut dir_stem_counts: Map<OwnString<SharedAlloc<'a>>, u32, FixedState, SharedAlloc<'a>> =
        Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(16) });
    for hit in scored.iter() {
        if top_dirs.len() >= cfg.max_top_dirs {
            break;
        }
        if hit.kind != EntryKind::Dir {
            continue;
        }
        let stem_cap = if hit.tags.prefix_only { 1 } else { 2 };
        let sc = dir_stem_counts.get(&hit.canonical_stem).copied().unwrap_or(0);
        if sc >= stem_cap {
            continue;
        }
        let mut sk = OwnString::new_in(alloc);
        let _ = sk.try_push_str(hit.canonical_stem.as_str());
        let _ = dir_stem_counts.insert(sk, sc + 1);
        let _ = top_dirs.try_push(clone_hit(hit, alloc));
    }

    // 2. Select diversified top results (files + directories not already shown, or files primarily)
    //    using anti-spam stem folding + per-project cap!
    let mut top_results: OwnVec<RankedHit<'a>, SharedAlloc<'a>> = OwnVec::new_in(alloc);
    let mut stem_shown: Map<OwnString<SharedAlloc<'a>>, u32, FixedState, SharedAlloc<'a>> =
        Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(64) });
    let mut stem_omitted: Map<OwnString<SharedAlloc<'a>>, u32, FixedState, SharedAlloc<'a>> =
        Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(64) });
    let mut proj_shown: Map<OwnString<SharedAlloc<'a>>, u32, FixedState, SharedAlloc<'a>> =
        Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(64) });
    let mut proj_omitted: Map<OwnString<SharedAlloc<'a>>, u32, FixedState, SharedAlloc<'a>> =
        Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(64) });
    // Map stem -> index in `top_results` of its first representative so we can increment `folded_similar`.
    let mut stem_first_idx: Map<OwnString<SharedAlloc<'a>>, usize, FixedState, SharedAlloc<'a>> =
        Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(64) });

    // Track indices skipped in pass 1 (in case total distinct items < display_limit, we can backfill cleanly).
    let mut deferred_indices = OwnVec::new_in(alloc);

    for (idx, hit) in scored.iter().enumerate() {
        // Don't duplicate directories already featured in `top_dirs`.
        if hit.kind == EntryKind::Dir
            && top_dirs.iter().any(|d| d.rel_path.as_str() == hit.rel_path.as_str())
        {
            continue;
        }

        let sc = stem_shown.get(&hit.canonical_stem).copied().unwrap_or(0);
        let stem_cap = if hit.tags.prefix_only {
            cfg.max_per_prefix_stem
        } else {
            cfg.max_per_exact_stem
        };
        let pc = proj_shown.get(&hit.project_bucket).copied().unwrap_or(0);

        if top_results.len() < cfg.display_limit {
            if sc >= stem_cap {
                increment_map(&mut stem_omitted, hit.canonical_stem.as_str(), alloc);
                if let Some(&first_i) = stem_first_idx.get(&hit.canonical_stem) {
                    if first_i < top_results.len() {
                        top_results.as_mut_slice()[first_i].folded_similar += 1;
                    }
                }
                let _ = deferred_indices.try_push(idx);
                continue;
            }
            if pc >= cfg.max_per_project {
                increment_map(&mut proj_omitted, hit.project_bucket.as_str(), alloc);
                let _ = deferred_indices.try_push(idx);
                continue;
            }

            let pos = top_results.len();
            let _ = top_results.try_push(clone_hit(hit, alloc));
            increment_map(&mut stem_shown, hit.canonical_stem.as_str(), alloc);
            increment_map(&mut proj_shown, hit.project_bucket.as_str(), alloc);
            if sc == 0 {
                let mut sk = OwnString::new_in(alloc);
                let _ = sk.try_push_str(hit.canonical_stem.as_str());
                let _ = stem_first_idx.insert(sk, pos);
            }
        } else {
            // Past display_limit: record cluster stats so the summary shows why items were folded.
            if sc >= stem_cap {
                increment_map(&mut stem_omitted, hit.canonical_stem.as_str(), alloc);
            } else if pc >= cfg.max_per_project {
                increment_map(&mut proj_omitted, hit.project_bucket.as_str(), alloc);
            }
        }
    }

    // Build deterministic sorted list of folded clusters (largest omitted count first).
    let mut folded_clusters = OwnVec::new_in(alloc);
    for (stem, &omitted) in stem_omitted.iter() {
        if omitted > 0 {
            let shown = stem_shown.get(stem).copied().unwrap_or(0);
            let mut label = OwnString::new_in(alloc);
            let _ = label.try_push_str(stem.as_str());
            let _ = folded_clusters.try_push(FoldedCluster {
                label,
                kind: ClusterKind::Stem,
                omitted_count: omitted,
                shown_count: shown,
            });
        }
    }
    for (proj, &omitted) in proj_omitted.iter() {
        if omitted > 0 {
            let shown = proj_shown.get(proj).copied().unwrap_or(0);
            let mut label = OwnString::new_in(alloc);
            let _ = label.try_push_str(proj.as_str());
            let _ = folded_clusters.try_push(FoldedCluster {
                label,
                kind: ClusterKind::Project,
                omitted_count: omitted,
                shown_count: shown,
            });
        }
    }
    folded_clusters.as_mut_slice().sort_unstable_by(|a, b| {
        b.omitted_count
            .cmp(&a.omitted_count)
            .then_with(|| a.label.as_bytes().cmp(b.label.as_bytes()))
    });

    SearchOutcome {
        top_dirs,
        top_results,
        all_ranked: scored,
        folded_clusters,
        total_projects: all_projects.len(),
    }
}

struct ScoreResult {
    score: f32,
    tags: MatchTags,
}

fn score_one(
    cand: &Candidate<'_>,
    query: &Query<'_>,
    idf_exact: &[f32; MAX_TERMS],
    idf_any: &[f32; MAX_TERMS],
    avg_dl: f32,
    sig_clauses: f32,
    now_secs: u64,
) -> ScoreResult {
    let pm = cand.path_match;
    if pm.excluded {
        return ScoreResult { score: 0.0, tags: MatchTags::default() };
    }

    let term_count = query.terms.len().min(MAX_TERMS);
    let mut tags = MatchTags {
        matched_dir: cand.kind == EntryKind::Dir && pm.any_hit(),
        matched_name: pm.distinct_basename_terms > 0,
        matched_path: pm.any_hit(),
        matched_content: cand.content.is_some(),
        matched_navboost: false,
        has_exact_token: pm.best_path_kind >= MatchKind::ExactToken,
        has_phrase: false,
        prefix_only: false,
        is_project_root: cand.is_project_root,
    };

    // --- 1. Path & Directory Field Score (IDF-weighted BM25F field!) ---
    let mut path_score = 0.0f32;
    if pm.any_hit() {
        // Compute average IDF of matched path terms (exact hits use high `idf_exact`,
        // prefix hits use lower `idf_any`!).
        let mut idf_sum = 0.0f32;
        let mut idf_cnt = 0u32;
        for i in 0..term_count {
            let bit = 1u64 << i;
            if (pm.exact_term_mask & bit) != 0 {
                idf_sum += idf_exact[i];
                idf_cnt += 1;
            } else if (pm.non_exact_term_mask & bit) != 0 {
                idf_sum += idf_any[i] * 0.65;
                idf_cnt += 1;
            }
        }
        let mean_idf = if idf_cnt > 0 { (idf_sum / idf_cnt as f32).max(0.8) } else { 1.0 };

        // Basename matches strongly dominate deep parent-only path matches.
        let bh = query.hints.boost;
        let field_raw = pm.basename_weight * 3.2 * bh.name + pm.parent_weight * 1.15 * bh.path;
        // Multi-term / multi-alternative reinforcement in the same basename (e.g. `insta-story`
        // matching BOTH `insta` and `story` in `insta|story|stories`!).
        let multi_term_bonus = if pm.distinct_basename_terms >= 2 {
            1.0 + 0.65 * (pm.distinct_basename_terms - 1) as f32
        } else {
            1.0
        };
        path_score = field_raw * mean_idf * multi_term_bonus;

        // Directory & shallow project prioritization (Andrew's #1 insight!).
        if cand.kind == EntryKind::Dir {
            // Shallow directories (depth 1-3) get a major boost; project roots get an extra 1.65x!
            let depth_factor = 1.0 / (1.0 + 0.28 * (cand.depth.saturating_sub(1) as f32));
            let root_boost = if cand.is_project_root { 1.65 } else { 1.0 };
            path_score *= 2.1 * depth_factor * root_boost * bh.dir;
        } else {
            // Files at shallower depth get a gentle tie-breaking boost.
            let depth_factor = 1.0 / (1.0 + 0.08 * (cand.depth.saturating_sub(1) as f32));
            path_score *= depth_factor;
        }

        if pm.phrase_hits > 0 {
            tags.has_phrase = true;
            path_score += 25.0 * (pm.phrase_hits as f32) * bh.phrase;
        }
    }

    // --- 2. Content BM25F + Proximity + Phrase + Early-Line Score ---
    let mut content_score = 0.0f32;
    let mut combined_clause_mask = pm.path_clause_mask;
    let mut any_content_exact = false;

    if let Some(ref c) = cand.content {
        combined_clause_mask |= c.matched_clause_mask;
        let k1 = 1.2f32;
        let b = 0.75f32;
        let dl_norm = 1.0 - b + b * (c.doc_len_approx as f32 / avg_dl);

        for (i, hits) in c.term_hits.iter().take(term_count).enumerate() {
            if hits.total() == 0 {
                continue;
            }
            let stop_scale = (if query.terms[i].is_stopword { 0.25 } else { 1.0 }) * query.terms[i].boost;
            let tf = hits.weighted_tf();
            let idf = if hits.exact_word > 0 {
                any_content_exact = true;
                idf_exact[i]
            } else {
                idf_any[i] * 0.65
            };
            let bm25 = idf * (tf * (k1 + 1.0)) / (tf + k1 * dl_norm);
            content_score += bm25 * stop_scale;
        }

        // Line-level multi-term proximity boost (e.g. "Post an Instagram story" all on line 1!).
        if c.best_line_clauses >= 2 {
            let prox = 1.0 + 0.85 * (c.best_line_clauses - 1) as f32;
            content_score *= prox;
        }
        // Quoted phrase boost.
        if c.phrase_hits > 0 {
            tags.has_phrase = true;
            content_score += 25.0 * (c.phrase_hits as f32) * query.hints.boost.phrase;
        }
        // Early-in-file boost (title / header / docstring in first 20 lines!).
        if c.earliest_line <= 20 {
            let early = 1.0 + 0.35 * (1.0 - (c.earliest_line.saturating_sub(1) as f32 / 20.0));
            content_score *= early;
        }
        content_score *= query.hints.boost.content;
    }

    if any_content_exact {
        tags.has_exact_token = true;
    }

    // Determine whether this hit is prefix/substring-ONLY (no exact word/token match anywhere!).
    // Prefix-only hits (like `install.sh` for query `insta`) get strict folding (`max_per_prefix_stem = 1`).
    tags.prefix_only = !tags.has_exact_token && !tags.has_phrase && cand.extra_score <= 0.0;

    let mut total = path_score + content_score + cand.extra_score;
    if total <= 0.0 {
        return ScoreResult { score: 0.0, tags };
    }
    if cand.extra_boost > 0.0 && cand.extra_boost.is_finite() {
        total *= cand.extra_boost;
    }

    // --- 3. Path + Content Synergy Bonus ---
    // A file that matches BOTH in its path/filename AND in its content (e.g. `insta-story/story.mjs`!)
    // is vastly more likely to be the canonical answer than a random mention in an unrelated file.
    if pm.any_hit() && cand.content.is_some() {
        total *= 1.45;
    }

    // --- 4. Multi-Clause Quorum Coverage Multiplier ---
    // Count how many significant (non-stopword) query clauses were satisfied across path + content.
    let mut sig_matched_mask = 0u64;
    for t in query.terms.iter().take(term_count) {
        if !t.is_stopword && (t.clause_id as usize) < 64 {
            let bit = 1u64 << t.clause_id;
            if (combined_clause_mask & bit) != 0 {
                sig_matched_mask |= bit;
            }
        }
    }
    let matched_sig = sig_matched_mask.count_ones() as f32;
    let coverage = (matched_sig / sig_clauses).clamp(0.0, 1.0);
    if sig_clauses > 1.0 {
        // Quadratic quorum boost: matching 3/3 terms gives 5.0x vs 1/3 giving 1.44x!
        total *= 1.0 + 4.0 * coverage * coverage;
    }

    // --- 5. File Class Prior + Gentle Recency Tie-Breaker ---
    if cand.kind == EntryKind::File {
        total *= cand.file_class.rank_prior();
    }
    if now_secs > 0 && cand.mtime_secs > 0 && now_secs >= cand.mtime_secs {
        let age_days = (now_secs - cand.mtime_secs) as f32 / 86_400.0;
        let recency = 1.0 + (0.15 * query.hints.boost.recency) / (1.0 + age_days / 30.0);
        total *= recency;
    }

    // Prefix-only dampening so exact token hits ALWAYS outrank prefix spam on equal terms.
    if tags.prefix_only {
        total *= 0.65;
    }

    ScoreResult { score: total, tags }
}

/// Standard Okapi BM25 smoothed IDF: `ln(1 + (N - df + 0.5) / (df + 0.5))`.
#[inline]
pub fn bm25_idf(total_docs: f32, df: f32) -> f32 {
    let ratio = (total_docs - df + 0.5).max(0.5) / (df + 0.5);
    ln_f32(1.0 + ratio).max(0.25)
}

/// Fast, zero-`std`, zero-`unsafe` IEEE-754 natural logarithm accurate to `< 1e-4` for all `x > 0`.
#[inline]
pub fn ln_f32(x: f32) -> f32 {
    if x <= 0.0 || !x.is_finite() {
        return 0.0;
    }
    let bits = x.to_bits();
    let exp = ((bits >> 23) & 0xff) as i32 - 127;
    // Normalize mantissa m into [1.0, 2.0).
    let m = f32::from_bits((bits & 0x007f_ffff) | (127 << 23));
    // Transform t = (m - 1) / (m + 1) in [0, 1/3) so ln(m) = 2 * (t + t^3/3 + t^5/5 + t^7/7).
    let t = (m - 1.0) / (m + 1.0);
    let t2 = t * t;
    let poly = t * (2.0 + t2 * (2.0 / 3.0 + t2 * (2.0 / 5.0 + t2 * (2.0 / 7.0))));
    (exp as f32) * core::f32::consts::LN_2 + poly
}

fn increment_map<'a>(
    map: &mut Map<OwnString<SharedAlloc<'a>>, u32, FixedState, SharedAlloc<'a>>,
    key: &str,
    alloc: SharedAlloc<'a>,
) {
    let mut probe = OwnString::new_in(alloc);
    let _ = probe.try_push_str(key);
    if let Some(v) = map.get_mut(&probe) {
        *v += 1;
    } else {
        let _ = map.insert(probe, 1);
    }
}

fn clone_hit<'a>(hit: &RankedHit<'a>, alloc: SharedAlloc<'a>) -> RankedHit<'a> {
    let mut rel_path = OwnString::new_in(alloc);
    let _ = rel_path.try_push_str(hit.rel_path.as_str());
    let mut project_bucket = OwnString::new_in(alloc);
    let _ = project_bucket.try_push_str(hit.project_bucket.as_str());
    let mut canonical_stem = OwnString::new_in(alloc);
    let _ = canonical_stem.try_push_str(hit.canonical_stem.as_str());
    let mut snippets = OwnVec::new_in(alloc);
    for s in hit.snippets.iter() {
        let mut t = OwnString::new_in(alloc);
        let _ = t.try_push_str(s.text.as_str());
        let _ = snippets.try_push(Snippet {
            line_no: s.line_no,
            text: t,
            distinct_clauses: s.distinct_clauses,
            has_phrase: s.has_phrase,
        });
    }
    RankedHit {
        kind: hit.kind,
        rel_path,
        project_bucket,
        canonical_stem,
        depth: hit.depth,
        file_size: hit.file_size,
        score: hit.score,
        breakdown: hit.breakdown,
        script: hit.script,
        tags: hit.tags,
        snippets,
        folded_similar: hit.folded_similar,
    }
}
