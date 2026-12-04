//! Identifier-aware tokenization, ASCII case folding, path stem extraction, and
//! boundary-aware match classification (`ExactName` > `ExactToken` > `PrefixToken` > `Substring`).
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, zero `unsafe`, explicit allocators.

use blaze_own::{SharedAlloc, String as OwnString, Vec as OwnVec};

/// ASCII lowercase fold for a single byte.
#[inline(always)]
pub const fn fold_ascii(b: u8) -> u8 {
    if b >= b'A' && b <= b'Z' { b + 32 } else { b }
}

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
        &text[self.start..self.end]
    }

    #[inline(always)]
    pub const fn len(self) -> usize {
        self.end - self.start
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
    if pos == 0 || pos >= bytes.len() {
        return false;
    }
    let prev = bytes[pos - 1];
    let curr = bytes[pos];
    if (prev.is_ascii_lowercase() || prev.is_ascii_digit()) && curr.is_ascii_uppercase() {
        return true;
    }
    prev.is_ascii_uppercase()
        && curr.is_ascii_uppercase()
        && pos + 1 < bytes.len()
        && bytes[pos + 1].is_ascii_lowercase()
}

/// Returns true if `pos` is an identifier token start boundary in `bytes`:
/// start of slice, preceded by a non-alphanumeric separator (`_`, `-`, `/`, space, ...),
/// or at a CamelCase / PascalCase / acronym transition (`This|Is|Cool`, `HTTP|Server`, `v2|Api`).
#[inline(always)]
pub fn is_token_start_boundary(bytes: &[u8], pos: usize) -> bool {
    pos == 0 || !is_word_byte(bytes[pos - 1]) || is_camel_boundary(bytes, pos)
}

/// Returns true if `end` is an identifier token end boundary in `bytes`:
/// end of slice, followed by a non-alphanumeric separator (`_`, `-`, `/`, space, ...),
/// or at a CamelCase / PascalCase / acronym transition (`This|Is|Cool`, `HTTP|Server`, `v2|Api`).
#[inline(always)]
pub fn is_token_end_boundary(bytes: &[u8], end: usize) -> bool {
    end >= bytes.len() || !is_word_byte(bytes[end]) || is_camel_boundary(bytes, end)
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

/// Maximum identifier tokens matched in a single contiguous phrase / compound sequence.
const MAX_SEQ_TOKENS: usize = 16;

/// Maximum separator bytes permitted between adjacent tokens in a phrase / compound match
/// (covers `""` in `ThisIsCool`, `"_"` in `this_is_cool`, `"-"` in `this-is-cool`, `" "` /
/// `"  "` in prose, `"::"`, `", "`, `"/"`, `"."`, while blocking cross-statement / multi-line gaps).
const MAX_PHRASE_SEP_BYTES: usize = 4;

#[inline(always)]
const fn is_phrase_sep_byte(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'_' | b'-' | b'.' | b'/' | b':' | b',')
}

/// Returns the next identifier token starting at or after `cur` provided every intervening byte
/// is an allowed phrase/identifier separator (`<= MAX_PHRASE_SEP_BYTES`).
#[inline]
fn next_adjacent_token(bytes: &[u8], cur: usize) -> Option<TokenSpan> {
    let n = bytes.len();
    let mut pos = cur;
    let sep_limit = cur.saturating_add(MAX_PHRASE_SEP_BYTES).min(n);
    while pos < n && !is_word_byte(bytes[pos]) {
        if pos >= sep_limit || !is_phrase_sep_byte(bytes[pos]) {
            return None;
        }
        pos += 1;
    }
    if pos >= n {
        return None;
    }
    let start = pos;
    pos += 1;
    while pos < n && is_word_byte(bytes[pos]) {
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
    while pos > 0 && !is_word_byte(bytes[pos - 1]) {
        if pos <= sep_min || !is_phrase_sep_byte(bytes[pos - 1]) {
            return None;
        }
        pos -= 1;
    }
    if pos == 0 {
        return None;
    }
    let end = pos;
    pos -= 1;
    while pos > 0 && is_word_byte(bytes[pos - 1]) && !is_camel_boundary(bytes, pos) {
        pos -= 1;
    }
    Some(TokenSpan { start: pos, end })
}

/// Finds the first contiguous identifier-token sequence in `haystack` (starting at byte offset
/// `>= start_at`) matching every identifier token of `query_bytes` (case-insensitively).
///
/// Anchored via SIMD `blaze_memchr::memchr2` on the rarest byte of the longest/rarest query token
/// so non-matching buffers reject at memory bandwidth with zero heap allocations.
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

    let mut q_toks: [&[u8]; MAX_SEQ_TOKENS] = [&[]; MAX_SEQ_TOKENS];
    let mut tok_count = 0usize;
    for sp in TokenIter::new(query_bytes) {
        if tok_count >= MAX_SEQ_TOKENS {
            break;
        }
        q_toks[tok_count] = sp.slice(query_bytes);
        tok_count += 1;
    }
    if tok_count < 2 {
        return None;
    }

    // Pick the strongest SIMD anchor token (longest + rarest byte) so we skip 99.9%+ of bytes!
    let mut anchor_ti = 0usize;
    let mut best_score = 0u32;
    for (ti, tok) in q_toks[..tok_count].iter().enumerate() {
        let bi = pick_rarest_byte_index(tok);
        let r = byte_rarity(tok[bi]) as u32;
        let score = (tok.len().min(16) as u32) * 32 + r;
        if score > best_score {
            best_score = score;
            anchor_ti = ti;
        }
    }

    let anchor_tok = q_toks[anchor_ti];
    let anchor_len = anchor_tok.len();
    let anchor_byte_idx = pick_rarest_byte_index(anchor_tok);
    let anchor_lo = fold_ascii(anchor_tok[anchor_byte_idx]);
    let anchor_hi = if anchor_lo.is_ascii_lowercase() { anchor_lo - 32 } else { anchor_lo };
    let same_case = anchor_lo == anchor_hi;

    let mut min_prefix_len = 0usize;
    for tok in q_toks[..anchor_ti].iter() {
        min_prefix_len += tok.len();
    }
    let mut min_suffix_len = 0usize;
    for tok in q_toks[anchor_ti + 1..tok_count].iter() {
        min_suffix_len += tok.len();
    }
    if haystack.len() < start_at + min_prefix_len + anchor_len + min_suffix_len {
        return None;
    }

    let mut search_from = start_at + min_prefix_len + anchor_byte_idx;
    let max_anchor_pos = haystack.len() - min_suffix_len - (anchor_len - anchor_byte_idx);

    while search_from <= max_anchor_pos {
        let slice = &haystack[search_from..=max_anchor_pos];
        let rel = if same_case {
            blaze_memchr::memchr(anchor_lo, slice)
        } else {
            blaze_memchr::memchr2(anchor_lo, anchor_hi, slice)
        };
        let rel_pos = rel?;
        let anchor_pos = search_from + rel_pos;
        let cand_start = anchor_pos - anchor_byte_idx;
        let cand_end = cand_start + anchor_len;

        if haystack[cand_start..cand_end].eq_ignore_ascii_case(anchor_tok)
            && is_token_start_boundary(haystack, cand_start)
            && is_token_end_boundary(haystack, cand_end)
        {
            // Verify preceding tokens backwards from `cand_start`.
            let mut seq_start = cand_start;
            let mut matched = true;
            for ti in (0..anchor_ti).rev() {
                match prev_adjacent_token(haystack, seq_start) {
                    Some(prev_sp) if prev_sp.slice(haystack).eq_ignore_ascii_case(q_toks[ti]) => {
                        seq_start = prev_sp.start;
                    }
                    _ => {
                        matched = false;
                        break;
                    }
                }
            }

            if matched && seq_start >= start_at {
                // Verify following tokens forwards from `cand_end`.
                let mut seq_end = cand_end;
                for &q_tok in q_toks[anchor_ti + 1..tok_count].iter() {
                    match next_adjacent_token(haystack, seq_end) {
                        Some(next_sp) if next_sp.slice(haystack).eq_ignore_ascii_case(q_tok) => {
                            seq_end = next_sp.end;
                        }
                        _ => {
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

        search_from = anchor_pos + 1;
    }

    None
}

/// Convenience wrapper for [`find_token_sequence_span_from`] starting at byte offset 0.
#[inline]
pub fn find_token_sequence_span(haystack: &[u8], query_bytes: &[u8]) -> Option<TokenSpan> {
    find_token_sequence_span_from(haystack, 0, query_bytes)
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
        while self.pos < n && !is_word_byte(b[self.pos]) {
            self.pos += 1;
        }
        if self.pos >= n {
            return None;
        }
        let start = self.pos;
        self.pos += 1;
        while self.pos < n && is_word_byte(b[self.pos]) {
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
    basename
        .as_bytes()
        .iter()
        .rposition(|&b| b == b'.')
        .filter(|&dot| dot > 0)
        .map_or(basename, |dot| &basename[..dot])
}

/// Returns the lowercase canonical stem used for anti-spam clustering:
/// e.g. `install.sh`, `install.md`, `INSTALL.txt` -> `"install"`;
/// `install_deps.sh`, `install-mac.sh` -> `"install"` (first identifier token when it is a
/// common repeated prefix, or full lowercase stem for short names).
pub fn canonical_stem_into(basename: &str, out: &mut OwnString<SharedAlloc<'_>>) {
    out.clear();
    let stem = basename_stem(basename);
    let mut iter = TokenIter::new(stem.as_bytes());
    let src = match (iter.next(), iter.next()) {
        (Some(first), Some(_)) if first.len() >= 4 => first.slice(stem.as_bytes()),
        _ => stem.as_bytes(),
    };
    src.iter().for_each(|&b| {
        let _ = out.try_push(fold_ascii(b) as char);
    });
}

/// Returns the file extension (without the leading dot), if any.
#[inline]
pub fn file_extension(basename: &str) -> Option<&str> {
    let dot = basename.as_bytes().iter().rposition(|&b| b == b'.')?;
    (dot > 0 && dot + 1 < basename.len()).then(|| &basename[dot + 1..])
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
    match (slashes.next(), slashes.next()) {
        (_, Some(second)) => &rel_path[..second],
        (Some(first), None) => &rel_path[..first],
        (None, None) => ".",
    }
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
    let find_sub = |hay: &[u8], needle: &[u8]| -> Option<usize> {
        if case_sensitive {
            if needle.is_empty() {
                Some(0)
            } else {
                hay.windows(needle.len()).position(|w| w == needle)
            }
        } else {
            find_ignore_ascii_case(hay, needle)
        }
    };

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
            let cov = term.len() as f32 / slice.len() as f32;
            if best.kind < MatchKind::PrefixToken || (best.kind == MatchKind::PrefixToken && cov > best.coverage) {
                best = TokenMatch { kind: MatchKind::PrefixToken, coverage: cov };
            }
        } else if slice.len() > term.len() && find_sub(slice, term).is_some() {
            let cov = term.len() as f32 / slice.len() as f32;
            if best.kind < MatchKind::Substring || (best.kind == MatchKind::Substring && cov > best.coverage) {
                best = TokenMatch { kind: MatchKind::Substring, coverage: cov };
            }
        }
    }

    // 3. Also check multi-token substring across separators (e.g., query `insta-story` or `instastory`)
    //    AND cross-style compound identifiers (`ThisIsCool` <-> `this_is_cool` <-> `THIS_IS_COOL` <-> `this-is-cool`).
    if best.kind < MatchKind::ExactToken && term.len() >= 2 {
        if let Some(pos) = find_sub(name_bytes, term) {
            let cov = (term.len() as f32 / name_bytes.len().max(1) as f32).min(1.0);
            let left_ok = is_token_start_boundary(name_bytes, pos);
            let right_end = pos + term.len();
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
                let cov = (span.len() as f32 / stem.len().max(1) as f32).min(1.0);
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

/// Case-insensitive substring search in a small slice using bounds-check-free `windows`.
#[inline]
pub fn find_ignore_ascii_case(haystack: &[u8], needle_lower: &[u8]) -> Option<usize> {
    if needle_lower.is_empty() {
        return Some(0);
    }
    haystack
        .windows(needle_lower.len())
        .position(|w| w.eq_ignore_ascii_case(needle_lower))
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
    let mut last_pos = 0usize;
    for (hi, &hb) in haystack.iter().enumerate() {
        let matched = if case_sensitive { hb == needle[ni] } else { fold_ascii(hb) == needle[ni] };
        if matched {
            if ni == 0 {
                first_pos = hi;
            }
            last_pos = hi;
            ni += 1;
            if ni == needle.len() {
                let span = last_pos - first_pos + 1;
                if span <= needle.len() * 3 + 4 {
                    return Some((needle.len() as f32 / span as f32).min(1.0));
                }
                return None;
            }
        }
    }
    None
}

/// Lowers `text` into a caller-allocated ASCII-folded string.
pub fn to_ascii_lowercase_in<'a>(text: &str, alloc: SharedAlloc<'a>) -> OwnString<SharedAlloc<'a>> {
    let mut out = OwnString::new_in(alloc);
    let _ = out.try_reserve(text.len());
    for &b in text.as_bytes() {
        let _ = out.try_push(fold_ascii(b) as char);
    }
    out
}

/// Collects lowercase identifier tokens of `text` into an allocator-backed `Vec`.
pub fn collect_tokens_in<'a>(text: &str, alloc: SharedAlloc<'a>) -> OwnVec<OwnString<SharedAlloc<'a>>, SharedAlloc<'a>> {
    let mut out = OwnVec::new_in(alloc);
    for span in TokenIter::new(text.as_bytes()) {
        let mut s = OwnString::new_in(alloc);
        for &b in span.slice(text.as_bytes()) {
            let _ = s.try_push(fold_ascii(b) as char);
        }
        let _ = out.try_push(s);
    }
    out
}

/// Approximate rarity rank of ASCII lowercase bytes in English + source code.
/// Higher value = rarer byte -> better anchor for SIMD `memchr2` prefiltering!
#[inline(always)]
pub const fn byte_rarity(b: u8) -> u8 {
    match fold_ascii(b) {
        b'z' | b'q' | b'x' | b'j' => 250,
        b'k' | b'v' | b'w' | b'y' => 220,
        b'b' | b'g' | b'p' | b'f' => 190,
        b'm' | b'h' | b'c' | b'u' => 155,
        b'd' | b'l' | b'r' => 120,
        b'n' | b's' | b'i' | b'o' => 85,
        b't' | b'a' | b'e' => 50,
        b'0'..=b'9' => 175,
        b' ' | b'\n' | b'\t' => 5,
        _ => 210, // punctuation / non-ASCII bytes are very rare
    }
}

/// Picks the index of the rarest byte in `needle` for SIMD anchor scanning.
#[inline]
pub fn pick_rarest_byte_index(needle: &[u8]) -> usize {
    needle
        .iter()
        .enumerate()
        .fold((0usize, 0u8), |(best_i, best_r), (i, &b)| {
            let r = byte_rarity(b);
            if r > best_r { (i, r) } else { (best_i, best_r) }
        })
        .0
}
