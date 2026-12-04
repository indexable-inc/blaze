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
            let prev = b[self.pos - 1];
            let curr = b[self.pos];
            // Split `fooBar` -> `foo` | `Bar`, `v2Bar` -> `v2` | `Bar`.
            if (prev.is_ascii_lowercase() || prev.is_ascii_digit()) && curr.is_ascii_uppercase() {
                break;
            }
            // Split `HTTPServer` -> `HTTP` | `Server` when uppercase is followed by lowercase.
            if prev.is_ascii_uppercase()
                && curr.is_ascii_uppercase()
                && self.pos + 1 < n
                && b[self.pos + 1].is_ascii_lowercase()
            {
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

    // 3. Also check multi-token substring across separators (e.g., query `insta-story` or `instastory`).
    if best.kind < MatchKind::ExactToken && term.len() >= 2 {
        if let Some(pos) = find_sub(name_bytes, term) {
            let cov = (term.len() as f32 / name_bytes.len().max(1) as f32).min(1.0);
            // Check if bounded on both sides by start/end or non-word char.
            let left_ok = pos == 0 || !is_word_byte(name_bytes[pos - 1]);
            let right_end = pos + term.len();
            let right_ok = right_end == name_bytes.len() || !is_word_byte(name_bytes[right_end]);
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
