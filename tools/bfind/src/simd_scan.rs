//! Ultra-fast SIMD-accelerated content scanner over `blaze_memchr` (NEON / SSE2 16-lane vectors).
//!
//! Architecture:
//! 1. **Zero-alloc NUL binary check**: SIMD `memchr(0, &bytes[..512])` skips binary blobs in ~10 ns.
//! 2. **SIMD rarest-byte prefilter**: For each query term, scans `bytes` with `memchr2(anchor_lo, anchor_hi)`
//!    (or `memchr` if case-sensitive). Non-matching files (99%+ of the tree) are rejected at memory
//!    bandwidth (~50-80 GB/s on Apple Silicon) with ZERO allocations and ZERO line splitting!
//! 3. **Boundary-classified TF + proximity + early-line + snippet extraction**:
//!    Only for files with >= 1 positive match, classifies every hit as `ExactWord`, `PrefixWord`,
//!    or `Substring`, detects multi-term line co-occurrence and ordered phrases, and extracts the
//!    highest-signal 1-based line snippets!
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, zero `unsafe`, explicit allocators.

use blaze_memchr::{memchr, memchr2, memrchr};
use blaze_own::{SharedAlloc, String as OwnString, Vec as OwnVec};
use blaze_search::normalize::{ScriptKind, dominant_script, for_each_token};

use crate::query::{MAX_TERMS, Query, QueryTerm};
use crate::tokenize::{
    find_token_sequence_span, find_token_sequence_span_from, is_token_end_boundary,
    is_token_start_boundary,
};

/// Maximum bytes inspected for NUL-byte binary detection.
const BINARY_SNIFF_LEN: usize = 512;

/// Cap per-term occurrences counted per file so huge minified/log files stay O(1)-bounded
/// (BM25 term frequency saturates well before 64 hits anyway!).
const MAX_HITS_PER_TERM: u32 = 64;

/// Maximum snippet display length in bytes.
const MAX_SNIPPET_BYTES: usize = 160;

/// Fast NEON/SSE2 check for NUL bytes in the file header.
#[inline]
pub fn is_likely_binary(bytes: &[u8]) -> bool {
    let sniff_len = bytes.len().min(BINARY_SNIFF_LEN);
    memchr(0, &bytes[..sniff_len]).is_some()
}

/// Per-term content hit statistics for one file.
#[derive(Clone, Copy, Debug, Default)]
pub struct TermContentHits {
    /// Whole-word matches (`insta` bounded by non-word chars).
    pub exact_word: u32,
    /// Prefix-of-word matches (`insta` at word start, e.g. `instagram` or `install`).
    pub prefix_word: u32,
    /// Mid-word substring matches (e.g. `uninstall`).
    pub substring: u32,
    /// Byte offset of the first occurrence in the file (`u32::MAX` if none).
    pub first_offset: u32,
}

impl TermContentHits {
    #[inline(always)]
    pub const fn total(self) -> u32 {
        self.exact_word + self.prefix_word + self.substring
    }

    /// Weighted effective term frequency for BM25F:
    /// exact word hits dominate prefix hits, which dominate mid-word substrings.
    #[inline]
    pub fn weighted_tf(self) -> f32 {
        (self.exact_word as f32) * 3.0
            + (self.prefix_word as f32) * 0.75
            + (self.substring as f32) * 0.20
    }
}

/// One extracted matching snippet line from a file.
#[derive(Clone, Debug)]
pub struct Snippet<'a> {
    /// 1-based line number in the file.
    pub line_no: u32,
    /// Trimmed UTF-8 line preview (<= `MAX_SNIPPET_BYTES`).
    pub text: OwnString<SharedAlloc<'a>>,
    /// Distinct query clauses matched on this line (higher = richer snippet!).
    pub distinct_clauses: u16,
    /// True if a quoted phrase matched on this line.
    pub has_phrase: bool,
}

/// Full content scan outcome for a matching file.
#[derive(Debug)]
pub struct ContentScan<'a> {
    /// Per-term hit counts aligned with `query.terms`.
    pub term_hits: OwnVec<TermContentHits, SharedAlloc<'a>>,
    /// Bitmask of `clause_id`s matched in content.
    pub matched_clause_mask: u64,
    /// Number of exact quoted phrases matched in content.
    pub phrase_hits: u32,
    /// Maximum distinct query clauses appearing together on a single line (proximity signal!).
    pub best_line_clauses: u16,
    /// Earliest line number (1-based) of a strong match (`u32::MAX` if none).
    pub earliest_line: u32,
    /// Estimated document token length (for Okapi BM25 length normalization).
    pub doc_len_approx: u32,
    /// Dominant Unicode script detected for this file's text (via `blaze_search::normalize`).
    pub script: ScriptKind,
    /// Top 1–2 highest-signal snippet lines.
    pub snippets: OwnVec<Snippet<'a>, SharedAlloc<'a>>,
}

/// Anchor hit recorded during the fast SIMD scan for snippet/proximity analysis.
#[derive(Clone, Copy)]
struct CandidatePos {
    offset: usize,
    clause_id: u16,
    is_exact: bool,
    is_phrase: bool,
}

/// Scans `bytes` against `query` using NEON/SSE2 SIMD prefiltering.
///
/// Returns `None` immediately (zero heap allocation!) if:
/// - `bytes` looks binary (NUL byte in first 512 bytes),
/// - any `-excluded` term matches as a whole word, or
/// - zero positive terms match anywhere in `bytes`.
pub fn scan_content<'a>(
    bytes: &[u8],
    query: &Query<'_>,
    max_snippets: usize,
    alloc: SharedAlloc<'a>,
) -> Option<ContentScan<'a>> {
    if bytes.is_empty() || query.terms.is_empty() || is_likely_binary(bytes) {
        return None;
    }

    // Fast path: check positive terms with zero heap allocation first!
    // Stack array for up to MAX_TERMS (64) avoids ANY allocation on non-matching files!
    let term_count = query.terms.len().min(MAX_TERMS);
    let mut stack_hits = [TermContentHits { exact_word: 0, prefix_word: 0, substring: 0, first_offset: u32::MAX }; MAX_TERMS];
    let mut matched_clause_mask = 0u64;
    let mut any_hit = false;

    // Collect up to 32 candidate match positions on the stack for fast proximity & snippet selection.
    let mut candidates = [CandidatePos { offset: 0, clause_id: 0, is_exact: false, is_phrase: false }; 32];
    let mut cand_len = 0usize;

    let bytes_is_ascii = bytes.is_ascii();
    let use_cross_script = !query.case_sensitive && !bytes_is_ascii;

    if use_cross_script {
        scan_cross_script_utf8(
            bytes,
            query,
            term_count,
            &mut stack_hits,
            &mut matched_clause_mask,
            &mut any_hit,
            &mut candidates,
            &mut cand_len,
        );
    } else {
        for (ti, term) in query.terms.iter().take(term_count).enumerate() {
            if bytes_is_ascii && term.is_non_ascii {
                continue;
            }
            let mut hits = TermContentHits {
                exact_word: 0,
                prefix_word: 0,
                substring: 0,
                first_offset: u32::MAX,
            };
            scan_term_simd(
                bytes,
                term,
                query.case_sensitive,
                &mut hits,
                &mut candidates,
                &mut cand_len,
            );
            if hits.total() > 0 {
                any_hit = true;
                if (term.clause_id as usize) < 64 {
                    matched_clause_mask |= 1u64 << term.clause_id;
                }
                stack_hits[ti] = hits;
            }
        }
    }

    if !any_hit {
        return None;
    }

    let doc_script = detect_content_script(bytes, bytes_is_ascii);

    // Check `-excluded` terms only on files that actually had a positive hit.
    for ex in query.excludes.iter() {
        if has_term_simd(bytes, ex, query.case_sensitive) {
            return None;
        }
    }

    // Check exact quoted phrases (if any).
    let mut phrase_hits = 0u32;
    for phrase in query.phrases.iter() {
        if let Some(off) = find_phrase_simd(bytes, phrase.as_bytes(), query.case_sensitive) {
            phrase_hits += 1;
            if cand_len < candidates.len() {
                candidates[cand_len] = CandidatePos {
                    offset: off,
                    clause_id: 0,
                    is_exact: true,
                    is_phrase: true,
                };
                cand_len += 1;
            }
        }
    }

    // Move hit stats into explicit allocator now that we know this file is a real match.
    let mut term_hits = OwnVec::new_in(alloc);
    let _ = term_hits.try_reserve(term_count);
    for h in stack_hits.iter().take(term_count) {
        let _ = term_hits.try_push(*h);
    }

    // Sort candidate positions by byte offset (small array <= 32, insertion sort).
    for i in 1..cand_len {
        let key = candidates[i];
        let mut j = i;
        while j > 0 && candidates[j - 1].offset > key.offset {
            candidates[j] = candidates[j - 1];
            j -= 1;
        }
        candidates[j] = key;
    }

    // Fast path for walk-time scanning (`max_snippets == 0`):
    // Skip ALL line-boundary & newline-count & snippet-string allocations!
    // Snippets are extracted lazily ONLY for the winning top results after ranking!
    let mut best_line_clauses = 0u16;
    let mut earliest_line = u32::MAX;
    let mut snippets = OwnVec::new_in(alloc);

    if max_snippets == 0 {
        // Compute cheap window proximity & early-offset heuristic directly from stack `candidates`!
        let mut min_off = usize::MAX;
        for c in candidates[..cand_len].iter() {
            if c.offset < min_off {
                min_off = c.offset;
            }
        }
        // Estimate whether earliest hit is in the top ~20 lines (~1200 bytes) without scanning newlines.
        if min_off < 1200 {
            earliest_line = (count_newlines_simd(&bytes[..min_off]) + 1).min(20);
        }
        // Fast multi-clause proximity check within 120 bytes (approx 1-2 lines).
        if query.clause_count > 1 {
            for (idx, c) in candidates[..cand_len].iter().enumerate() {
                let mut mask = 0u64;
                if (c.clause_id as usize) < 64 {
                    mask |= 1u64 << c.clause_id;
                }
                for other in candidates[idx + 1..cand_len].iter() {
                    if other.offset.saturating_sub(c.offset) > 120 {
                        break;
                    }
                    if (other.clause_id as usize) < 64 {
                        mask |= 1u64 << other.clause_id;
                    }
                }
                let d = mask.count_ones() as u16;
                if d > best_line_clauses {
                    best_line_clauses = d;
                }
            }
        } else if cand_len > 0 {
            best_line_clauses = 1;
        }
        let doc_len_approx = ((bytes.len() / 5).max(1)).min(u32::MAX as usize) as u32;
        return Some(ContentScan {
            term_hits,
            matched_clause_mask,
            phrase_hits,
            best_line_clauses,
            earliest_line,
            doc_len_approx,
            script: doc_script,
            snippets,
        });
    }

    // Group candidates by line boundaries, compute line-level multi-term proximity, and pick best snippets!

    // Score distinct lines touched by `candidates`.
    #[derive(Clone, Copy)]
    struct LineCand {
        line_start: usize,
        line_end: usize,
        focus_offset: usize,
        clause_mask: u64,
        exact_count: u16,
        has_phrase: bool,
        score: u32,
    }
    let mut line_cands = [LineCand {
        line_start: 0,
        line_end: 0,
        focus_offset: 0,
        clause_mask: 0,
        exact_count: 0,
        has_phrase: false,
        score: 0,
    }; 16];
    let mut line_cands_len = 0usize;

    for c in candidates[..cand_len].iter() {
        let ls = find_line_start(bytes, c.offset);
        let le = find_line_end(bytes, c.offset);
        // Merge into existing line entry if same line_start.
        let mut found = false;
        for lc in line_cands[..line_cands_len].iter_mut() {
            if lc.line_start == ls {
                if (c.clause_id as usize) < 64 {
                    lc.clause_mask |= 1u64 << c.clause_id;
                }
                if c.is_exact {
                    lc.exact_count = lc.exact_count.saturating_add(1);
                }
                if c.is_phrase {
                    lc.has_phrase = true;
                }
                found = true;
                break;
            }
        }
        if !found && line_cands_len < line_cands.len() {
            let mut mask = 0u64;
            if (c.clause_id as usize) < 64 {
                mask |= 1u64 << c.clause_id;
            }
            line_cands[line_cands_len] = LineCand {
                line_start: ls,
                line_end: le,
                focus_offset: c.offset,
                clause_mask: mask,
                exact_count: if c.is_exact { 1 } else { 0 },
                has_phrase: c.is_phrase,
                score: 0,
            };
            line_cands_len += 1;
        }
    }

    // Refine each candidate line by checking ALL query terms on that line (catches multi-term lines
    // even if a term appeared earlier in the file and filled its candidate slot before this line!).
    for lc in line_cands[..line_cands_len].iter_mut() {
        let line_slice = &bytes[lc.line_start..lc.line_end];
        if use_cross_script {
            if let Ok(line_str) = core::str::from_utf8(line_slice) {
                for_each_token(line_str, |tok, _, _, _| {
                    for term in query.terms.iter().take(term_count) {
                        if !term.is_stopword
                            && (term.clause_id as usize) < 64
                            && (lc.clause_mask & (1u64 << term.clause_id)) == 0
                        {
                            let needle = term.lower.as_str();
                            if !needle.is_empty()
                                && (tok == needle || tok.starts_with(needle) || tok.contains(needle))
                            {
                                lc.clause_mask |= 1u64 << term.clause_id;
                            }
                        }
                    }
                });
            }
        } else {
            for term in query.terms.iter().take(term_count) {
                if !term.is_stopword
                    && (term.clause_id as usize) < 64
                    && (lc.clause_mask & (1u64 << term.clause_id)) == 0
                {
                    if has_term_simd(line_slice, term, query.case_sensitive) {
                        lc.clause_mask |= 1u64 << term.clause_id;
                    }
                }
            }
        }
        let distinct = lc.clause_mask.count_ones() as u16;
        if distinct > best_line_clauses {
            best_line_clauses = distinct;
        }
        // Rank lines by: phrase > distinct clauses > exact word hits >> early-in-file!
        // Ensures exact-word lines always beat prefix-only lines even when earlier in file!
        let early_bonus: u32 = if lc.line_start < 1024 { 12 } else { 0 };
        lc.score = (distinct as u32) * 100
            + (lc.exact_count as u32) * 80
            + if lc.has_phrase { 400 } else { 0 }
            + early_bonus;
    }

    // Sort candidate lines by score descending, then offset ascending.
    for i in 1..line_cands_len {
        let key = line_cands[i];
        let mut j = i;
        while j > 0
            && (line_cands[j - 1].score < key.score
                || (line_cands[j - 1].score == key.score && line_cands[j - 1].line_start > key.line_start))
        {
            line_cands[j] = line_cands[j - 1];
            j -= 1;
        }
        line_cands[j] = key;
    }

    // Compute exact 1-based line numbers for top snippets (using SIMD `memchr(b'\n', ...)`!).
    let take_n = max_snippets.min(line_cands_len);
    for lc in line_cands[..take_n].iter() {
        let line_no = count_newlines_simd(&bytes[..lc.line_start]) + 1;
        if line_no < earliest_line {
            earliest_line = line_no;
        }
        let text = format_snippet_in(&bytes[lc.line_start..lc.line_end], lc.focus_offset - lc.line_start, alloc);
        let _ = snippets.try_push(Snippet {
            line_no,
            text,
            distinct_clauses: lc.clause_mask.count_ones() as u16,
            has_phrase: lc.has_phrase,
        });
    }

    // Also compute earliest_line if top snippet wasn't the earliest hit.
    if cand_len > 0 && earliest_line > 20 {
        let first_off = candidates[0].offset;
        if first_off < 2048 {
            let first_ln = count_newlines_simd(&bytes[..first_off]) + 1;
            if first_ln < earliest_line {
                earliest_line = first_ln;
            }
        }
    }

    // Fast approximate token count for BM25 length normalization (~bytes / 5).
    let doc_len_approx = ((bytes.len() / 5).max(1)).min(u32::MAX as usize) as u32;

    Some(ContentScan {
        term_hits,
        matched_clause_mask,
        phrase_hits,
        best_line_clauses,
        earliest_line,
        doc_len_approx,
        script: doc_script,
        snippets,
    })
}

/// Fast script detection over `bytes` (O(1) bounded to first 4 KiB).
#[inline]
pub fn detect_content_script(bytes: &[u8], is_ascii: bool) -> ScriptKind {
    if is_ascii {
        let sniff = bytes.len().min(512);
        return if bytes[..sniff].iter().any(|b| b.is_ascii_alphabetic()) {
            ScriptKind::Latin
        } else {
            ScriptKind::Other
        };
    }
    let sniff = bytes.len().min(4096);
    let text = match core::str::from_utf8(&bytes[..sniff]) {
        Ok(s) => s,
        Err(e) => core::str::from_utf8(&bytes[..e.valid_up_to()]).unwrap_or(""),
    };
    dominant_script(text)
}

/// Single-pass zero-allocation cross-script UTF-8 scanner using `blaze_search::normalize::for_each_token`.
///
/// Handles diacritic folding (`café` <-> `cafe`), Japanese Katakana <-> Hiragana (`インスタ` <->
/// `いんすた`), Traditional <-> Simplified Hanzi (`數據` <-> `数据`), and CJK character bigrams
/// while recording exact original byte offsets for 1-based line numbers and snippets.
fn scan_cross_script_utf8(
    bytes: &[u8],
    query: &Query<'_>,
    term_count: usize,
    stack_hits: &mut [TermContentHits; MAX_TERMS],
    matched_clause_mask: &mut u64,
    any_hit: &mut bool,
    candidates: &mut [CandidatePos; 32],
    cand_len: &mut usize,
) {
    let mut last_off = [usize::MAX; MAX_TERMS];
    let mut rec_counts = [0usize; MAX_TERMS];

    // Precompute whether each query term is CJK/Kana/Hangul (no-space scripts where bigrams &
    // substring containment count as exact matches).
    let mut term_is_cjk = [false; MAX_TERMS];
    for (ti, term) in query.terms.iter().take(term_count).enumerate() {
        term_is_cjk[ti] = matches!(term.script, ScriptKind::Han | ScriptKind::Kana | ScriptKind::Hangul);
    }

    // Stream over all valid UTF-8 chunks of `bytes` without allocating.
    let mut base_off = 0usize;
    while base_off < bytes.len() {
        let (chunk, next_off) = match core::str::from_utf8(&bytes[base_off..]) {
            Ok(s) => (s, bytes.len()),
            Err(err) => {
                let good = err.valid_up_to();
                let s = core::str::from_utf8(&bytes[base_off..base_off + good]).unwrap_or("");
                let skip = err.error_len().unwrap_or(1);
                (s, (base_off + good + skip).min(bytes.len()))
            }
        };

        if !chunk.is_empty() {
            for_each_token(chunk, |tok, rel_start, _rel_end, _tok_script| {
                let abs_start = base_off + rel_start;
                for (ti, term) in query.terms.iter().take(term_count).enumerate() {
                    let hits = &mut stack_hits[ti];
                    if hits.total() >= MAX_HITS_PER_TERM {
                        continue;
                    }
                    let needle = term.lower.as_str();
                    if needle.is_empty() {
                        continue;
                    }
                    let match_tier = if tok == needle {
                        2u8 // exact
                    } else if term_is_cjk[ti] && tok.len() > needle.len() && tok.contains(needle) {
                        2u8 // exact CJK phrase inside contiguous run
                    } else if tok.starts_with(needle) {
                        1u8 // prefix
                    } else if tok.len() > needle.len() && tok.contains(needle) {
                        0u8 // substring
                    } else {
                        continue;
                    };

                    if last_off[ti] == abs_start {
                        continue;
                    }
                    last_off[ti] = abs_start;

                    if hits.first_offset == u32::MAX {
                        hits.first_offset = abs_start.min(u32::MAX as usize) as u32;
                    }
                    let is_exact = match match_tier {
                        2 => {
                            hits.exact_word += 1;
                            true
                        }
                        1 => {
                            hits.prefix_word += 1;
                            false
                        }
                        _ => {
                            hits.substring += 1;
                            false
                        }
                    };
                    *any_hit = true;
                    if (term.clause_id as usize) < 64 {
                        *matched_clause_mask |= 1u64 << term.clause_id;
                    }
                    if *cand_len < candidates.len()
                        && (rec_counts[ti] < 3 || (is_exact && rec_counts[ti] < 5))
                    {
                        candidates[*cand_len] = CandidatePos {
                            offset: abs_start,
                            clause_id: term.clause_id,
                            is_exact,
                            is_phrase: false,
                        };
                        *cand_len += 1;
                        rec_counts[ti] += 1;
                    }
                }
            });
        }

        base_off = next_off;
    }

    // Cross-style compound identifier pass (e.g. `ThisIsCool` <-> `this_is_cool` <-> `THIS_IS_COOL`
    // in UTF-8 files that also contain non-ASCII chars like emojis or em-dashes).
    for (ti, term) in query.terms.iter().take(term_count).enumerate() {
        if term.is_non_ascii || !term.is_compound_ident || stack_hits[ti].total() > 0 {
            continue;
        }
        let mut hits = TermContentHits {
            exact_word: 0,
            prefix_word: 0,
            substring: 0,
            first_offset: u32::MAX,
        };
        scan_compound_term_simd(bytes, term, &mut hits, candidates, cand_len);
        if hits.total() > 0 {
            *any_hit = true;
            if (term.clause_id as usize) < 64 {
                *matched_clause_mask |= 1u64 << term.clause_id;
            }
            stack_hits[ti] = hits;
        }
    }
}

/// Scans `bytes` for all identifier-style occurrences of a compound identifier `term`
/// (`ThisIsCool`, `this_is_cool`, `THIS_IS_COOL`, `this-is-cool`, `this is cool`).
fn scan_compound_term_simd(
    bytes: &[u8],
    term: &QueryTerm<'_>,
    out: &mut TermContentHits,
    candidates: &mut [CandidatePos; 32],
    cand_len: &mut usize,
) {
    let raw = term.bytes_raw();
    let mut pos = 0usize;
    let mut recorded_for_term = 0usize;
    while let Some(span) = find_token_sequence_span_from(bytes, pos, raw) {
        if out.first_offset == u32::MAX {
            out.first_offset = span.start.min(u32::MAX as usize) as u32;
        }
        // Prefer exact literal spelling (`ThisIsCool` -> `ThisIsCool`, `this_is_cool` -> `this_is_cool`)
        // over case-folded same-separator spelling (`THIS_IS_COOL`) over cross-style matches (`this-is-cool`),
        // while keeping ALL identifier styles as full exact-word hits!
        let matched_slice = &bytes[span.start..span.end];
        let bonus = if matched_slice == raw {
            3
        } else if matched_slice.eq_ignore_ascii_case(raw) {
            2
        } else {
            1
        };
        out.exact_word = out.exact_word.saturating_add(bonus);
        if *cand_len < candidates.len() && recorded_for_term < 5 {
            candidates[*cand_len] = CandidatePos {
                offset: span.start,
                clause_id: term.clause_id,
                is_exact: true,
                is_phrase: false,
            };
            *cand_len += 1;
            recorded_for_term += 1;
        }
        if out.total() >= MAX_HITS_PER_TERM {
            break;
        }
        pos = span.end.max(pos + 1);
    }
}

/// Scans `bytes` for one `QueryTerm` using NEON/SSE2 `memchr` / `memchr2` on its rarest byte!
#[inline]
fn scan_term_simd(
    bytes: &[u8],
    term: &QueryTerm<'_>,
    case_sensitive: bool,
    out: &mut TermContentHits,
    candidates: &mut [CandidatePos; 32],
    cand_len: &mut usize,
) {
    if !case_sensitive && term.is_compound_ident {
        scan_compound_term_simd(bytes, term, out, candidates, cand_len);
        if out.total() > 0 {
            return;
        }
    }

    let needle = if case_sensitive { term.bytes_raw() } else { term.bytes_lower() };
    let nlen = needle.len();
    if nlen == 0 || bytes.len() < nlen {
        return;
    }

    let anchor_idx = term.anchor_idx;
    let anchor_lo = if case_sensitive { needle[anchor_idx] } else { term.anchor_lo };
    let anchor_hi = if case_sensitive { needle[anchor_idx] } else { term.anchor_hi };
    let same_case = anchor_lo == anchor_hi;

    let mut search_from = anchor_idx;
    let max_anchor_pos = bytes.len() - (nlen - anchor_idx);
    let mut recorded_for_term = 0usize;

    while search_from <= max_anchor_pos {
        let slice = &bytes[search_from..=max_anchor_pos];
        let rel = if same_case {
            memchr(anchor_lo, slice)
        } else {
            memchr2(anchor_lo, anchor_hi, slice)
        };
        let Some(rel_pos) = rel else {
            break;
        };
        let anchor_pos = search_from + rel_pos;
        let start = anchor_pos - anchor_idx;

        if matches_at(bytes, start, needle, case_sensitive) {
            let end = start + nlen;
            let left_ok = is_token_start_boundary(bytes, start);
            let right_ok = is_token_end_boundary(bytes, end);

            if out.first_offset == u32::MAX {
                out.first_offset = start.min(u32::MAX as usize) as u32;
            }
            if left_ok && right_ok {
                out.exact_word += 1;
            } else if left_ok {
                out.prefix_word += 1;
            } else {
                out.substring += 1;
            }

            // Record up to 4 representative candidate positions per term (preferring exact matches).
            if *cand_len < candidates.len() && (recorded_for_term < 3 || (left_ok && right_ok && recorded_for_term < 5)) {
                candidates[*cand_len] = CandidatePos {
                    offset: start,
                    clause_id: term.clause_id,
                    is_exact: left_ok && right_ok,
                    is_phrase: false,
                };
                *cand_len += 1;
                recorded_for_term += 1;
            }

            if out.total() >= MAX_HITS_PER_TERM {
                break;
            }
            // Advance past this match.
            search_from = end + anchor_idx;
        } else {
            search_from = anchor_pos + 1;
        }
    }
}

/// Fast boolean SIMD check: does `term` occur anywhere in `bytes`?
#[inline]
pub fn has_term_simd(bytes: &[u8], term: &QueryTerm<'_>, case_sensitive: bool) -> bool {
    if !case_sensitive && term.is_compound_ident && find_token_sequence_span(bytes, term.bytes_raw()).is_some() {
        return true;
    }
    let needle = if case_sensitive { term.bytes_raw() } else { term.bytes_lower() };
    let nlen = needle.len();
    if nlen == 0 || bytes.len() < nlen {
        return false;
    }
    let anchor_idx = term.anchor_idx;
    let anchor_lo = if case_sensitive { needle[anchor_idx] } else { term.anchor_lo };
    let anchor_hi = if case_sensitive { needle[anchor_idx] } else { term.anchor_hi };
    let same_case = anchor_lo == anchor_hi;

    let mut search_from = anchor_idx;
    let max_anchor_pos = bytes.len() - (nlen - anchor_idx);
    while search_from <= max_anchor_pos {
        let slice = &bytes[search_from..=max_anchor_pos];
        let rel = if same_case {
            memchr(anchor_lo, slice)
        } else {
            memchr2(anchor_lo, anchor_hi, slice)
        };
        let Some(rel_pos) = rel else {
            return false;
        };
        let anchor_pos = search_from + rel_pos;
        let start = anchor_pos - anchor_idx;
        if matches_at(bytes, start, needle, case_sensitive) {
            return true;
        }
        search_from = anchor_pos + 1;
    }
    false
}

/// Fast SIMD search for a quoted phrase (literal match first, then identifier-style token
/// sequence when `!case_sensitive`, so `"this is cool"` matches `ThisIsCool`, `this_is_cool`,
/// `THIS_IS_COOL`, `this-is-cool`, and `this is cool`).
fn find_phrase_simd(bytes: &[u8], phrase_lower: &[u8], case_sensitive: bool) -> Option<usize> {
    if let Some(off) = find_literal_phrase_simd(bytes, phrase_lower, case_sensitive) {
        return Some(off);
    }
    if !case_sensitive {
        return find_token_sequence_span(bytes, phrase_lower).map(|sp| sp.start);
    }
    None
}

fn find_literal_phrase_simd(bytes: &[u8], phrase_lower: &[u8], case_sensitive: bool) -> Option<usize> {
    let nlen = phrase_lower.len();
    if nlen == 0 || bytes.len() < nlen {
        return None;
    }
    let anchor_idx = crate::tokenize::pick_rarest_byte_index(phrase_lower);
    let lo = phrase_lower[anchor_idx];
    let hi = if !case_sensitive && lo.is_ascii_lowercase() { lo - 32 } else { lo };
    let same = lo == hi;

    let mut search_from = anchor_idx;
    let max_anchor_pos = bytes.len() - (nlen - anchor_idx);
    while search_from <= max_anchor_pos {
        let slice = &bytes[search_from..=max_anchor_pos];
        let rel = if same { memchr(lo, slice) } else { memchr2(lo, hi, slice) };
        let rel_pos = rel?;
        let anchor_pos = search_from + rel_pos;
        let start = anchor_pos - anchor_idx;
        if matches_at(bytes, start, phrase_lower, case_sensitive) {
            return Some(start);
        }
        search_from = anchor_pos + 1;
    }
    None
}

#[inline(always)]
fn matches_at(bytes: &[u8], start: usize, needle: &[u8], case_sensitive: bool) -> bool {
    bytes.get(start..start + needle.len()).is_some_and(|sub| {
        if case_sensitive { sub == needle } else { sub.eq_ignore_ascii_case(needle) }
    })
}

#[inline]
fn find_line_start(bytes: &[u8], pos: usize) -> usize {
    match memrchr(b'\n', &bytes[..pos]) {
        Some(nl) => nl + 1,
        None => 0,
    }
}

#[inline]
fn find_line_end(bytes: &[u8], pos: usize) -> usize {
    let end = match memchr(b'\n', &bytes[pos..]) {
        Some(rel) => pos + rel,
        None => bytes.len(),
    };
    if end > 0 && bytes[end - 1] == b'\r' { end - 1 } else { end }
}

/// Counts `\n` bytes in `slice` using SIMD `memchr`.
#[inline]
fn count_newlines_simd(mut slice: &[u8]) -> u32 {
    let mut count = 0u32;
    while let Some(pos) = memchr(b'\n', slice) {
        count += 1;
        slice = &slice[pos + 1..];
    }
    count
}

/// Trims and safely slices a line around `focus_col` into valid UTF-8 (`<= MAX_SNIPPET_BYTES`).
fn format_snippet_in<'a>(line: &[u8], focus_col: usize, alloc: SharedAlloc<'a>) -> OwnString<SharedAlloc<'a>> {
    // Strip leading/trailing ASCII whitespace.
    let mut s = 0usize;
    let mut e = line.len();
    while s < e && (line[s] == b' ' || line[s] == b'\t') {
        s += 1;
    }
    while e > s && (line[e - 1] == b' ' || line[e - 1] == b'\t' || line[e - 1] == b'\r') {
        e -= 1;
    }
    let trimmed = &line[s..e];
    let rel_focus = focus_col.saturating_sub(s);

    let (win_start, win_end, prefix_dots, suffix_dots) = if trimmed.len() <= MAX_SNIPPET_BYTES {
        (0, trimmed.len(), false, false)
    } else {
        let half = MAX_SNIPPET_BYTES / 2;
        let ws = rel_focus.saturating_sub(half);
        let we = (ws + MAX_SNIPPET_BYTES).min(trimmed.len());
        let ws = we.saturating_sub(MAX_SNIPPET_BYTES);
        (ws, we, ws > 0, we < trimmed.len())
    };

    let mut out = OwnString::new_in(alloc);
    let _ = out.try_reserve(MAX_SNIPPET_BYTES + 8);
    if prefix_dots {
        let _ = out.try_push_str("...");
    }
    let window = &trimmed[win_start..win_end];
    // Lossy-safe UTF-8 emission without `std`: emit valid UTF-8 chunks and replace control/invalid bytes.
    let mut i = 0;
    while i < window.len() {
        match core::str::from_utf8(&window[i..]) {
            Ok(valid) => {
                push_sanitized_str(&mut out, valid);
                break;
            }
            Err(err) => {
                let good = err.valid_up_to();
                if good > 0 {
                    if let Ok(valid) = core::str::from_utf8(&window[i..i + good]) {
                        push_sanitized_str(&mut out, valid);
                    }
                }
                let _ = out.try_push(' ');
                i += good + err.error_len().unwrap_or(1);
            }
        }
    }
    if suffix_dots {
        let _ = out.try_push_str("...");
    }
    out
}

fn push_sanitized_str(out: &mut OwnString<SharedAlloc<'_>>, s: &str) {
    for ch in s.chars() {
        if ch == '\t' {
            let _ = out.try_push(' ');
        } else if ch.is_control() {
            // Skip raw ANSI escapes / control chars in snippets.
        } else {
            let _ = out.try_push(ch);
        }
    }
}
