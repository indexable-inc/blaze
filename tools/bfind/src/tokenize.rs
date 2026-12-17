//! Identifier-aware tokenization, ASCII case folding, path stem extraction, and
//! boundary-aware match classification (`ExactName` > `ExactToken` > `PrefixToken` > `Substring`).
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, zero `unsafe`, explicit allocators.

use bfind_expr::GuardedVec;
use blaze_own::{AllocFailure, SharedAlloc, String as OwnString};

use crate::usize_to_f32;

pub use bfind_expr::{byte_rarity, fold_ascii, pick_rarest_byte_index, to_ascii_lowercase_in};

/// Returns true if `b` is an ASCII alphanumeric byte (word character for identifiers).
#[inline(always)]
pub const fn is_word_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric()
}

/// Returns true if `a` and `b` are equal modulo ASCII case (zero bounds checks via `core` slice comparator).
#[inline(always)]
pub fn eq_ignore_ascii_case(a: &[u8], b: &[u8]) -> bool {
    a.eq_ignore_ascii_case(b)
}

/// Returns true if `haystack` starts with `prefix` modulo ASCII case.
#[inline(always)]
pub fn starts_with_ignore_ascii_case(haystack: &[u8], prefix: &[u8]) -> bool {
    haystack
        .get(..prefix.len())
        .is_some_and(|head| eq_ignore_ascii_case(head, prefix))
}

/// Byte span `(start, end)` of one identifier-aware token inside a slice.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TokenSpan {
    pub start: usize,
    pub end: usize,
}

impl TokenSpan {
    #[inline(always)]
    pub fn slice<'a>(self, text: &'a [u8]) -> &'a [u8] {
        text.get(self.start..self.end).unwrap_or_default()
    }

    #[inline(always)]
    pub const fn len(self) -> usize {
        self.end.saturating_sub(self.start)
    }

    #[inline(always)]
    pub const fn is_empty(self) -> bool {
        self.start >= self.end
    }
}

/// Returns true if `pos` (`0 < pos < bytes.len()`) is an intra-word CamelCase, PascalCase,
/// digit-to-uppercase, or acronym boundary (`foo|Bar`, `v2|Api`, `HTTP|Server`).
#[inline(always)]
pub fn is_camel_boundary(bytes: &[u8], pos: usize) -> bool {
    let Some(&prev) = bytes.get(..pos).and_then(|head| head.last()) else { return false };
    let Some((&curr, tail)) = bytes.get(pos..).and_then(|tail| tail.split_first()) else { return false };
    if (prev.is_ascii_lowercase() || prev.is_ascii_digit()) && curr.is_ascii_uppercase() {
        return true;
    }
    prev.is_ascii_uppercase()
        && curr.is_ascii_uppercase()
        && tail.first().is_some_and(u8::is_ascii_lowercase)
}

/// Returns true if `pos` is an identifier token start boundary in `bytes`:
/// start of slice, preceded by a non-alphanumeric separator (`_`, `-`, `/`, space, ...),
/// or at a CamelCase / PascalCase / acronym transition (`This|Is|Cool`, `HTTP|Server`, `v2|Api`).
#[inline(always)]
pub fn is_token_start_boundary(bytes: &[u8], pos: usize) -> bool {
    pos == 0 || bytes.get(..pos).and_then(|head| head.last()).is_some_and(|&b| !is_word_byte(b))
        || is_camel_boundary(bytes, pos)
}

/// Returns true if `end` is an identifier token end boundary in `bytes`:
/// end of slice, followed by a non-alphanumeric separator (`_`, `-`, `/`, space, ...),
/// or at a CamelCase / PascalCase / acronym transition (`This|Is|Cool`, `HTTP|Server`, `v2|Api`).
#[inline(always)]
pub fn is_token_end_boundary(bytes: &[u8], end: usize) -> bool {
    end == bytes.len() || bytes.get(end).is_some_and(|&b| !is_word_byte(b)) || is_camel_boundary(bytes, end)
}

/// Returns true if `raw` is an ASCII compound identifier spanning >= 2 identifier tokens
/// using only alphanumeric characters, `_`, or `-` (e.g. `ThisIsCool`, `thisIsCool`,
/// `this_is_cool`, `THIS_IS_COOL`, `this-is-cool`, `HTTPServer`, `v2Api`).
/// Excludes dotted filenames (`story.mjs`), paths (`src/main`), and operators (`std::io`, `+++`).
#[inline]
pub fn is_compound_identifier(raw: &[u8]) -> bool {
    if !raw.is_ascii() || raw.len() < 2 {
        return false;
    }
    for &b in raw {
        if !(b.is_ascii_alphanumeric() || b == b'_' || b == b'-') {
            return false;
        }
    }
    let mut iter = TokenIter::new(raw);
    iter.next().is_some() && iter.next().is_some()
}

/// Keep SIMD candidate verification bounded even on repeated anchor bytes.
const MAX_ANCHORED_BYTES: usize = 64;

// Two-Way string search over cloneable cursors. Each symbol keeps its source byte
// offset so the same search works on literals and on folded identifier streams.
fn maximal_suffix<I>(pattern: I, reverse: bool) -> Option<(usize, usize)>
where
    I: Iterator<Item = (usize, u16)> + Clone,
{
    let mut best = pattern;
    let mut candidate = best.clone();
    candidate.next()?;
    let mut left = best.clone();
    let mut right = candidate.clone();
    let (mut cut, mut j, mut k, mut period) = (0usize, 1usize, 0usize, 1usize);
    while let Some((_, b)) = right.next() {
        let (_, a) = left.next()?;
        if a == b {
            k += 1;
            if k < period {
                continue;
            }
            j += period;
            candidate = right.clone();
        } else if (a > b) != reverse {
            j += k + 1;
            candidate = right.clone();
            period = j - cut;
        } else {
            cut = j;
            best = candidate.clone();
            candidate.next()?;
            j += 1;
            right = candidate.clone();
            period = 1;
        }
        left = best.clone();
        k = 0;
    }
    Some((cut, period))
}

fn two_way<H, N>(mut window: H, pattern: N) -> Option<TokenSpan>
where
    H: Iterator<Item = (usize, u16)> + Clone,
    N: Iterator<Item = (usize, u16)> + Clone,
{
    let a = maximal_suffix(pattern.clone(), false)?;
    let b = maximal_suffix(pattern.clone(), true)?;
    let (cut, period) = if a.0 >= b.0 { a } else { b };
    let len = pattern.clone().count();
    let periodic = pattern.clone().take(cut).map(|(_, s)| s)
        .eq(pattern.clone().skip(period).take(cut).map(|(_, s)| s));
    let shift = if periodic { period } else { cut.max(len.checked_sub(cut)?).checked_add(1)? };
    let mut suffix = pattern.clone();
    let mut right = window.clone();
    if cut != 0 {
        suffix.nth(cut - 1)?;
        right.nth(cut - 1)?;
    }
    // After a periodic shift the suffix overlap is already verified.
    let mut tail = suffix.clone();
    let overlap = if periodic { len.checked_sub(period)? } else { 0 };
    if overlap > cut {
        tail.nth(overlap - cut - 1)?;
    }
    let mut resume = None;
    loop {
        let (mut scan, mut i, needle) = match resume.take() {
            Some(scan) => (scan, overlap, tail.clone()),
            None => (right.clone(), cut, suffix.clone()),
        };
        let mut end = 0;
        for (_, expected) in needle {
            let (at, actual) = scan.next()?;
            if actual != expected {
                break;
            }
            i += 1;
            end = at.checked_add(1)?;
        }
        let step = if i < len {
            i.checked_sub(cut)?.checked_add(1)?
        } else {
            // cut <= shift, so even a full left comparison costs at most
            // the distance advanced on failure.
            if window.clone().take(cut).map(|(_, s)| s)
                .eq(pattern.clone().take(cut).map(|(_, s)| s))
            {
                return Some(TokenSpan { start: window.next()?.0, end });
            }
            if overlap > cut {
                resume = Some(scan);
            }
            shift
        };
        let skip = step.checked_sub(1)?;
        window.nth(skip)?;
        right.nth(skip)?;
    }
}

/// Linear-time byte substring search, optionally folding ASCII case.
pub fn find_literal(haystack: &[u8], needle: &[u8], case_sensitive: bool) -> Option<usize> {
    if needle.is_empty() {
        return Some(0);
    }
    if haystack.len() < needle.len() {
        return None;
    }
    let anchor = if needle.len() <= MAX_ANCHORED_BYTES { pick_rarest_byte_index(needle) } else { 0 };
    find_literal_anchored(haystack, needle, case_sensitive, anchor)
}

pub(crate) fn find_literal_anchored(
    haystack: &[u8],
    needle: &[u8],
    case_sensitive: bool,
    anchor: usize,
) -> Option<usize> {
    if needle.is_empty() {
        return Some(0);
    }
    if haystack.len() < needle.len() {
        return None;
    }
    if needle.len() <= MAX_ANCHORED_BYTES {
        let anchor = anchor.min(needle.len() - 1);
        let b = *needle.get(anchor)?;
        let lo = if case_sensitive { b } else { b.to_ascii_lowercase() };
        let hi = if case_sensitive { b } else { b.to_ascii_uppercase() };
        let last = haystack.len() - (needle.len() - anchor);
        let mut from = anchor;
        while from <= last {
            let rest = haystack.get(from..=last)?;
            let offset = if lo == hi {
                blaze_memchr::memchr(lo, rest)?
            } else {
                blaze_memchr::memchr2(lo, hi, rest)?
            };
            let pos = from.checked_add(offset)?;
            let start = pos.checked_sub(anchor)?;
            let w = haystack.get(start..)?.get(..needle.len())?;
            let matches = if case_sensitive { w == needle } else { w.eq_ignore_ascii_case(needle) };
            if matches {
                return Some(start);
            }
            from = pos + 1;
        }
        return None;
    }
    let symbol = |&b: &u8| u16::from(if case_sensitive { b } else { fold_ascii(b) });
    two_way(haystack.iter().map(symbol).enumerate(), needle.iter().map(symbol).enumerate())
        .map(|span| span.start)
}

/// Maximum separator bytes permitted between adjacent tokens in a phrase / compound match
/// (covers `""` in `ThisIsCool`, `"_"` in `this_is_cool`, `"-"` in `this-is-cool`, `" "` /
/// `"  "` in prose, `"::"`, `", "`, `"/"`, `"."`, while blocking cross-statement / multi-line gaps).
const MAX_PHRASE_SEP_BYTES: usize = 4;
const MAX_SEQ_TOKENS: usize = 16;

#[inline(always)]
const fn is_phrase_sep_byte(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'_' | b'-' | b'.' | b'/' | b':' | b',')
}

// Encode both boundaries so matching cannot start or end inside a token.
// A barrier interrupts adjacency and bounds work per cursor step, including
// on long runs of punctuation. Query separators may differ from source ones.
fn identifier_symbols(
    bytes: &[u8],
    start: usize,
    query: bool,
) -> impl Iterator<Item = (usize, u16)> + Clone + '_ {
    let mut gap = 0usize;
    bytes.iter().enumerate().skip(start).filter_map(move |(i, &b)| {
        if !is_word_byte(b) {
            gap += 1;
            if query {
                return (gap > MAX_ANCHORED_BYTES).then_some((i, 0x8000));
            }
            return (gap > MAX_PHRASE_SEP_BYTES || !is_phrase_sep_byte(b)).then_some((i, 0x4000));
        }
        gap = 0;
        let left = u16::from(is_token_start_boundary(bytes, i));
        let right = u16::from(is_token_end_boundary(bytes, i + 1));
        Some((i, u16::from(fold_ascii(b)) | (left << 8) | (right << 9)))
    })
}

/// Returns the next identifier token starting at or after `cur` provided every intervening byte
/// is an allowed phrase/identifier separator (`<= MAX_PHRASE_SEP_BYTES`).
#[inline]
fn next_adjacent_token(bytes: &[u8], cur: usize) -> Option<TokenSpan> {
    let n = bytes.len();
    let mut pos = cur;
    let sep_limit = cur.saturating_add(MAX_PHRASE_SEP_BYTES).min(n);
    while let Some(&byte) = bytes.get(pos) {
        if is_word_byte(byte) {
            break;
        }
        if pos >= sep_limit || !is_phrase_sep_byte(byte) {
            return None;
        }
        pos += 1;
    }
    if pos >= n {
        return None;
    }
    let start = pos;
    pos += 1;
    while bytes.get(pos).is_some_and(|&b| is_word_byte(b)) {
        if is_camel_boundary(bytes, pos) {
            break;
        }
        pos += 1;
    }
    Some(TokenSpan { start, end: pos })
}

/// Returns the immediately preceding identifier token ending at or before `cur` provided every
/// intervening byte is an allowed phrase/identifier separator (`<= MAX_PHRASE_SEP_BYTES`).
#[inline]
fn prev_adjacent_token(bytes: &[u8], cur: usize) -> Option<TokenSpan> {
    let mut pos = cur;
    let sep_min = cur.saturating_sub(MAX_PHRASE_SEP_BYTES);
    while pos > 0 {
        let byte = *bytes.get(pos - 1)?;
        if is_word_byte(byte) {
            break;
        }
        if pos <= sep_min || !is_phrase_sep_byte(byte) {
            return None;
        }
        pos -= 1;
    }
    if pos == 0 {
        return None;
    }
    let end = pos;
    pos -= 1;
    while pos > 0 && is_word_byte(*bytes.get(pos - 1)?) && !is_camel_boundary(bytes, pos) {
        pos -= 1;
    }
    Some(TokenSpan { start: pos, end })
}

/// Finds the first contiguous identifier-token sequence in `haystack` (starting at byte offset
/// `>= start_at`) matching every identifier token of `query_bytes` (case-insensitively).
///
/// Short queries use a SIMD anchor. Longer ones use a linear search on folded
/// symbols. Runs of more than 64 query separator bytes require literal matching.
///
/// Matches across all identifier conventions:
/// `"this is cool"`, `ThisIsCool`, `thisIsCool`, `this_is_cool`, `THIS_IS_COOL`, `this-is-cool`.
pub fn find_token_sequence_span_from(
    haystack: &[u8],
    start_at: usize,
    query_bytes: &[u8],
) -> Option<TokenSpan> {
    if start_at >= haystack.len() || query_bytes.is_empty() {
        return None;
    }
    if query_bytes.len() > MAX_ANCHORED_BYTES {
        let mut spans = TokenIter::new(query_bytes);
        let first = spans.next()?;
        let last = spans.last()?;
        return two_way(
            identifier_symbols(haystack, start_at, false),
            identifier_symbols(query_bytes.get(first.start..last.end)?, 0, true),
        );
    }

    let mut q_toks: [&[u8]; MAX_SEQ_TOKENS] = [&[]; MAX_SEQ_TOKENS];
    let mut tok_count = 0usize;
    let mut query_tokens = TokenIter::new(query_bytes);
    for sp in query_tokens.by_ref().take(MAX_SEQ_TOKENS) {
        *q_toks.get_mut(tok_count)? = sp.slice(query_bytes);
        tok_count += 1;
    }
    if tok_count < 2 {
        return None;
    }
    let uncached = query_bytes.get(query_tokens.pos..)?;

    // Pick the strongest SIMD anchor token (longest + rarest byte) so we skip 99.9%+ of bytes!
    let mut anchor_ti = 0usize;
    let mut best_score = 0usize;
    let tokens = q_toks.get(..tok_count)?;
    for (ti, tok) in tokens.iter().enumerate() {
        let bi = pick_rarest_byte_index(tok);
        let r = usize::from(byte_rarity(*tok.get(bi)?));
        let score = tok.len().min(16) * 32 + r;
        if score > best_score {
            best_score = score;
            anchor_ti = ti;
        }
    }

    let prefix = tokens.get(..anchor_ti)?;
    let (&anchor_tok, suffix) = tokens.get(anchor_ti..)?.split_first()?;
    let anchor_len = anchor_tok.len();
    let anchor_byte_idx = pick_rarest_byte_index(anchor_tok);
    let anchor_lo = fold_ascii(*anchor_tok.get(anchor_byte_idx)?);
    let anchor_hi = anchor_lo.to_ascii_uppercase();
    let same_case = anchor_lo == anchor_hi;

    let mut search_from = prefix.iter().try_fold(start_at, |pos, tok| pos.checked_add(tok.len()))?
        .checked_add(anchor_byte_idx)?;
    let max_anchor_pos = suffix.iter().try_fold(haystack.len(), |pos, tok| pos.checked_sub(tok.len()))?
        .checked_sub(anchor_len.checked_sub(anchor_byte_idx)?)?;

    while search_from <= max_anchor_pos {
        let slice = haystack.get(search_from..=max_anchor_pos)?;
        let rel = if same_case {
            blaze_memchr::memchr(anchor_lo, slice)
        } else {
            blaze_memchr::memchr2(anchor_lo, anchor_hi, slice)
        };
        let rel_pos = rel?;
        let anchor_pos = search_from.checked_add(rel_pos)?;
        let cand_start = anchor_pos.checked_sub(anchor_byte_idx)?;
        let cand_end = cand_start.checked_add(anchor_len)?;

        if haystack.get(cand_start..cand_end)?.eq_ignore_ascii_case(anchor_tok)
            && is_token_start_boundary(haystack, cand_start)
            && is_token_end_boundary(haystack, cand_end)
        {
            // Verify preceding tokens backwards from `cand_start`.
            let mut seq_start = cand_start;
            let mut matched = true;
            for &q_tok in prefix.iter().rev() {
                match prev_adjacent_token(haystack, seq_start) {
                    Some(prev_sp) if prev_sp.slice(haystack).eq_ignore_ascii_case(q_tok) => {
                        seq_start = prev_sp.start;
                    }
                    Some(_) | None => {
                        matched = false;
                        break;
                    }
                }
            }

            if matched && seq_start >= start_at {
                // Verify following tokens forwards from `cand_end`.
                let mut seq_end = cand_end;
                let tail = TokenIter::new(uncached).map(|sp| sp.slice(uncached));
                for q_tok in suffix.iter().copied().chain(tail) {
                    match next_adjacent_token(haystack, seq_end) {
                        Some(next_sp) if next_sp.slice(haystack).eq_ignore_ascii_case(q_tok) => {
                            seq_end = next_sp.end;
                        }
                        Some(_) | None => {
                            matched = false;
                            break;
                        }
                    }
                }
                if matched {
                    return Some(TokenSpan { start: seq_start, end: seq_end });
                }
            }
        }

        search_from = anchor_pos.checked_add(1)?;
    }

    None
}

/// Convenience wrapper for [`find_token_sequence_span_from`] starting at byte offset 0.
#[inline]
pub fn find_token_sequence_span(haystack: &[u8], query_bytes: &[u8]) -> Option<TokenSpan> {
    find_token_sequence_span_from(haystack, 0, query_bytes)
}

#[test]
fn two_way_agrees_with_direct_search() {
    // Cover periodic suffixes, overlaps, and mismatches on either side of the cut.
    for h in 0..=255u8 {
        let text = core::array::from_fn::<_, 8, _>(|i| (h >> i) & 1);
        for len in 1..=6 {
            for p in 0..(1u8 << len) {
                let pat = core::array::from_fn::<_, 6, _>(|i| (p >> i) & 1);
                let needle = &pat[..len];
                let expected = text.windows(len).position(|w| w == needle);
                let found = two_way(
                    text.iter().copied().map(u16::from).enumerate(),
                    needle.iter().copied().map(u16::from).enumerate(),
                );
                assert_eq!(found, expected.map(|start| TokenSpan { start, end: start + len }));
            }
        }
    }
}

#[test]
fn long_compounds_preserve_offsets_and_boundaries() {
    let q = b"alpha_beta_gamma_delta_epsilon_zeta_eta_theta_iota_kappa_lambda_mu";
    let text = b"!AlphaBetaGammaDeltaEpsilonZetaEtaThetaIotaKappaLambdaMu.";
    assert_eq!(find_token_sequence_span(text, q), Some(TokenSpan { start: 1, end: text.len() - 1 }));
    assert_eq!(find_token_sequence_span_from(text, 2, q), None);
    assert_eq!(find_token_sequence_span(b"AlphaBetaGammaDeltaEpsilonZetaEtaThetaIotaKappaLambdaMux", q), None);
    assert_eq!(find_token_sequence_span(b"AlphaBetaGammaDeltaEpsilon\nZetaEtaThetaIotaKappaLambdaMu", q), None);
}

#[test]
fn sequence_checks_tokens_beyond_the_anchor_cache() {
    let query = b"a b c d e f g h i j k l m n o p q";
    let text = b"a_b_c_d_e_f_g_h_i_j_k_l_m_n_o_p_q";
    let Some(span) = find_token_sequence_span(text, query) else {
        panic!("full sequence");
    };
    assert_eq!(span.slice(text), text);
    assert!(find_token_sequence_span(b"a_b_c_d_e_f_g_h_i_j_k_l_m_n_o_p_x", query).is_none());
}

/// Iterator yielding identifier-aware tokens from `bytes`:
/// splits on non-alphanumeric separators (`/`, `-`, `_`, `.`, space, punctuation)
/// AND camelCase / PascalCase / acronym boundaries (`instaStory` -> `insta`, `Story`;
/// `HTTPServer` -> `HTTP`, `Server`; `v2Api` -> `v2`, `Api`).
pub struct TokenIter<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> TokenIter<'a> {
    #[inline]
    pub const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }
}

impl<'a> Iterator for TokenIter<'a> {
    type Item = TokenSpan;

    #[inline]
    fn next(&mut self) -> Option<TokenSpan> {
        let b = self.bytes;
        let n = b.len();
        while b.get(self.pos).is_some_and(|&byte| !is_word_byte(byte)) {
            self.pos += 1;
        }
        if self.pos >= n {
            return None;
        }
        let start = self.pos;
        self.pos += 1;
        while b.get(self.pos).is_some_and(|&byte| is_word_byte(byte)) {
            if is_camel_boundary(b, self.pos) {
                break;
            }
            self.pos += 1;
        }
        Some(TokenSpan { start, end: self.pos })
    }
}

/// Strict match quality hierarchy for a query term against a name or path segment.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum MatchKind {
    None = 0,
    /// Ordered subsequence / fuzzy match (e.g. `ist` in `insta-story`).
    Subsequence = 1,
    /// Mid-word substring (e.g. `insta` in `uninstall`).
    Substring = 2,
    /// Prefix of a longer word token (e.g. `insta` in `install` or `instagram`).
    PrefixToken = 3,
    /// Exact whole identifier token (e.g. `insta` in `insta-story`, `insta_post`, `instaStory`).
    ExactToken = 4,
    /// Exact match of the entire basename / directory name (e.g. `insta-story` == `insta-story`
    /// or `story` == stem of `story.mjs`).
    ExactName = 5,
}

/// Result of matching a single lowercase query term against a path component or basename.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct TokenMatch {
    pub kind: MatchKind,
    /// Ratio `term.len() / matched_token.len()` in `(0.0, 1.0]`, rewarding tight matches.
    pub coverage: f32,
}

impl TokenMatch {
    pub const NONE: Self = Self { kind: MatchKind::None, coverage: 0.0 };

    #[inline(always)]
    pub const fn is_hit(self) -> bool {
        !matches!(self.kind, MatchKind::None)
    }

    /// Numeric weight reflecting Google-style boundary priority:
    /// ExactName >> ExactToken >> PrefixToken (scaled by coverage) >> Substring >> Subsequence.
    #[inline]
    pub fn weight(self) -> f32 {
        match self.kind {
            MatchKind::None => 0.0,
            MatchKind::Subsequence => 0.20 * self.coverage,
            MatchKind::Substring => 0.45 * self.coverage,
            // Prefix match (e.g. `insta` in `install`): meaningfully below ExactToken!
            MatchKind::PrefixToken => 1.35 * (0.45 + 0.55 * self.coverage),
            // Exact token match (e.g. `insta` in `insta-story`): dominates `install*`!
            MatchKind::ExactToken => 4.8,
            // Whole basename / stem / folder name match: top priority.
            MatchKind::ExactName => 7.5,
        }
    }
}

/// Returns the filename stem without its final extension (e.g. `story.mjs` -> `story`,
/// `.gitignore` -> `.gitignore`, `insta-story` -> `insta-story`).
#[inline]
pub fn basename_stem(basename: &str) -> &str {
    basename.rsplit_once('.').filter(|(stem, _)| !stem.is_empty())
        .map_or(basename, |(stem, _)| stem)
}

/// Returns the lowercase canonical stem used for anti-spam clustering:
/// e.g. `install.sh`, `install.md`, `INSTALL.txt` -> `"install"`;
/// `install_deps.sh`, `install-mac.sh` -> `"install"` (first identifier token when it is a
/// common repeated prefix, or full lowercase stem for short names).
pub fn canonical_stem_into(basename: &str, out: &mut OwnString<SharedAlloc<'_>>) -> Result<(), AllocFailure> {
    out.clear();
    let stem = basename_stem(basename);
    let mut iter = TokenIter::new(stem.as_bytes());
    let src = match (iter.next(), iter.next()) {
        (Some(first), Some(_)) if first.len() >= 4 => stem.get(first.start..first.end).unwrap_or(stem),
        (Some(_), Some(_)) | (Some(_), None) | (None, Some(_)) | (None, None) => stem,
    };
    out.try_push_str(src)?;
    out.as_mut_str().make_ascii_lowercase();
    Ok(())
}

/// Returns the file extension (without the leading dot), if any.
#[inline]
pub fn file_extension(basename: &str) -> Option<&str> {
    let (stem, ext) = basename.rsplit_once('.')?;
    (!stem.is_empty() && !ext.is_empty()).then_some(ext)
}

/// Splits `rel_path` into `(parent_dir, basename)`.
#[inline]
pub fn split_path(rel_path: &str) -> (&str, &str) {
    rel_path.rsplit_once('/').unwrap_or(("", rel_path))
}

/// Extracts the project bucket for diversification (fixes the "20 results all from `os/`" problem).
#[inline]
pub fn default_project_bucket(rel_path: &str) -> &str {
    let mut slashes = rel_path.match_indices('/').map(|(i, _)| i);
    let first = slashes.next();
    slashes.next().or(first).and_then(|end| rel_path.get(..end)).unwrap_or(".")
}

/// Matches a lowercase `term` against a single path segment / basename with boundary awareness.
///
/// `allow_fuzzy`: if true, permits ordered subsequence match when term >= 3 bytes.
pub fn match_name_term(name: &str, term_lower: &[u8], allow_fuzzy: bool) -> TokenMatch {
    match_name_term_cased(name, term_lower, false, allow_fuzzy)
}

/// Matches `term` against a single path segment / basename with boundary awareness, honoring
/// `case_sensitive` when requested.
pub fn match_name_term_cased(
    name: &str,
    term: &[u8],
    case_sensitive: bool,
    allow_fuzzy: bool,
) -> TokenMatch {
    if term.is_empty() || name.is_empty() {
        return TokenMatch::NONE;
    }
    let name_bytes = name.as_bytes();
    let stem = basename_stem(name).as_bytes();

    let eq = |a: &[u8], b: &[u8]| -> bool {
        if case_sensitive { a == b } else { eq_ignore_ascii_case(a, b) }
    };
    let starts_with = |hay: &[u8], prefix: &[u8]| -> bool {
        if case_sensitive {
            hay.starts_with(prefix)
        } else {
            starts_with_ignore_ascii_case(hay, prefix)
        }
    };
    let find_sub = |hay: &[u8], needle: &[u8]| find_literal(hay, needle, case_sensitive);

    // 1. Exact whole name or stem match (e.g., `story` matching `story.mjs`, `insta-story` == `insta-story`).
    if eq(name_bytes, term) || eq(stem, term) {
        return TokenMatch { kind: MatchKind::ExactName, coverage: 1.0 };
    }

    // 2. Check every identifier-aware token in `name`.
    let mut best = TokenMatch::NONE;
    for tok in TokenIter::new(name_bytes) {
        let slice = tok.slice(name_bytes);
        if eq(slice, term) {
            return TokenMatch { kind: MatchKind::ExactToken, coverage: 1.0 };
        }
        if slice.len() > term.len() && starts_with(slice, term) {
            let cov = usize_to_f32(term.len()) / usize_to_f32(slice.len());
            if best.kind < MatchKind::PrefixToken || (best.kind == MatchKind::PrefixToken && cov > best.coverage) {
                best = TokenMatch { kind: MatchKind::PrefixToken, coverage: cov };
            }
        } else if slice.len() > term.len() && find_sub(slice, term).is_some() {
            let cov = usize_to_f32(term.len()) / usize_to_f32(slice.len());
            if best.kind < MatchKind::Substring || (best.kind == MatchKind::Substring && cov > best.coverage) {
                best = TokenMatch { kind: MatchKind::Substring, coverage: cov };
            }
        }
    }

    // 3. Also check multi-token substring across separators (e.g., query `insta-story` or `instastory`)
    //    AND cross-style compound identifiers (`ThisIsCool` <-> `this_is_cool` <-> `THIS_IS_COOL` <-> `this-is-cool`).
    if best.kind < MatchKind::ExactToken && term.len() >= 2 {
        if let Some(pos) = find_sub(name_bytes, term) {
            let cov = (usize_to_f32(term.len()) / usize_to_f32(name_bytes.len().max(1))).min(1.0);
            let left_ok = is_token_start_boundary(name_bytes, pos);
            let Some(right_end) = pos.checked_add(term.len()) else { return best };
            let right_ok = is_token_end_boundary(name_bytes, right_end);
            let kind = if left_ok && right_ok {
                MatchKind::ExactToken
            } else if left_ok {
                MatchKind::PrefixToken
            } else {
                MatchKind::Substring
            };
            if kind > best.kind || (kind == best.kind && cov > best.coverage) {
                best = TokenMatch { kind, coverage: cov };
            }
        }
        if !case_sensitive && is_compound_identifier(term) {
            if let Some(span) = find_token_sequence_span(name_bytes, term) {
                let covers_whole =
                    (span.start == 0 && span.end == name_bytes.len()) || (span.start == 0 && span.end == stem.len());
                let kind = if covers_whole {
                    MatchKind::ExactName
                } else {
                    MatchKind::ExactToken
                };
                let cov = (usize_to_f32(span.len()) / usize_to_f32(stem.len().max(1))).min(1.0);
                if kind > best.kind || (kind == best.kind && cov > best.coverage) {
                    best = TokenMatch { kind, coverage: cov };
                }
            }
        }
    }

    // 4. Optional fuzzy ordered subsequence match (only if nothing stronger matched and term >= 3).
    if !best.is_hit() && allow_fuzzy && term.len() >= 3 {
        if let Some(cov) = subsequence_coverage_cased(name_bytes, term, case_sensitive) {
            best = TokenMatch { kind: MatchKind::Subsequence, coverage: cov };
        }
    }

    best
}

/// Case-insensitive substring search.
#[inline]
pub fn find_ignore_ascii_case(haystack: &[u8], needle_lower: &[u8]) -> Option<usize> {
    find_literal(haystack, needle_lower, false)
}

#[inline]
pub fn contains_ignore_ascii_case(haystack: &[u8], needle_lower: &[u8]) -> bool {
    find_ignore_ascii_case(haystack, needle_lower).is_some()
}

/// Checks if `needle` is an ordered subsequence of `haystack` with compact span.
/// Returns coverage in `(0.0, 1.0]` if matched and reasonably compact (span <= 3 * needle_len + 4).
fn subsequence_coverage_cased(haystack: &[u8], needle: &[u8], case_sensitive: bool) -> Option<f32> {
    let mut ni = 0usize;
    let mut first_pos = 0usize;
    for (hi, &hb) in haystack.iter().enumerate() {
        let wanted = *needle.get(ni)?;
        let matched = if case_sensitive { hb == wanted } else { fold_ascii(hb) == wanted };
        if matched {
            if ni == 0 {
                first_pos = hi;
            }
            ni += 1;
            if ni == needle.len() {
                let span = hi.checked_sub(first_pos)?.checked_add(1)?;
                if span <= needle.len().saturating_mul(3).saturating_add(4) {
                    return Some((usize_to_f32(needle.len()) / usize_to_f32(span)).min(1.0));
                }
                return None;
            }
        }
    }
    None
}

/// Collects lowercase identifier tokens of `text` into an allocator-backed `Vec`.
pub fn collect_tokens_in<'a>(
    text: &str,
    alloc: SharedAlloc<'a>,
) -> Result<GuardedVec<'a, OwnString<SharedAlloc<'a>>>, AllocFailure> {
    let mut out = GuardedVec::new_in(alloc);
    for span in TokenIter::new(text.as_bytes()) {
        let mut s = OwnString::new_in(alloc);
        for &b in span.slice(text.as_bytes()) {
            s.try_push(char::from(fold_ascii(b)))?;
        }
        out.try_push(s).map_err(|e| e.why)?;
    }
    Ok(out)
}
