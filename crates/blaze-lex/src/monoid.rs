//! Ordered summaries of delimiters after cancelling matching open/close pairs.

use blaze_int::{Cast, idx};

use crate::lexer::{Cursor, Plant};
use crate::{Cpu, TokenKind};

/// A summary count or resulting depth would exceed its representation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StackOverflow;

/// Unmatched closes followed by unmatched opens for one delimiter kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StackMonoid {
    pub close: u32,
    pub open: u32,
}

impl StackMonoid {
    pub const IDENTITY: Self = Self { close: 0, open: 0 };
    pub const OPEN: Self = Self { close: 0, open: 1 };
    pub const CLOSE: Self = Self { close: 1, open: 0 };

    pub const fn checked_combine(self, rhs: Self) -> Result<Self, StackOverflow> {
        let cancelled = if self.open < rhs.close { self.open } else { rhs.close };
        let Some(close) = self.close.checked_add(rhs.close - cancelled) else {
            return Err(StackOverflow);
        };
        let Some(open) = rhs.open.checked_add(self.open - cancelled) else {
            return Err(StackOverflow);
        };
        Ok(Self { close, open })
    }

    /// Saturate unmatched counts. Use checked_combine when composing
    /// unbounded inputs, since saturation loses associativity.
    pub const fn combine(self, rhs: Self) -> Self {
        Self {
            close: self.close.saturating_add(rhs.close.saturating_sub(self.open)),
            open: rhs.open.saturating_add(self.open.saturating_sub(rhs.close)),
        }
    }

    pub const fn from_byte(byte: u8, open: u8, close: u8) -> Self {
        Self {
            close: if byte != open && byte == close { 1 } else { 0 },
            open: if byte == open { 1 } else { 0 },
        }
    }

    /// A close reaches depth zero exactly when the result is Ok(None).
    pub const fn checked_apply_depth(self, depth: usize) -> Result<Option<usize>, StackOverflow> {
        if depth <= idx(self.close) {
            return Ok(None);
        }
        match (depth - idx(self.close)).checked_add(idx(self.open)) {
            Some(after) => Ok(Some(after)),
            None => Err(StackOverflow),
        }
    }

    /// Saturate positive depth at usize::MAX. None still means a close reached zero.
    pub const fn apply_depth(self, depth: usize) -> Option<usize> {
        match self.checked_apply_depth(depth) {
            Ok(after) => after,
            Err(StackOverflow) => Some(usize::MAX),
        }
    }

    pub const fn net_delta(self) -> i64 {
        Cast::<u32, i64>::widen(self.open) - Cast::<u32, i64>::widen(self.close)
    }
}

/// Independent cancellation summaries for the three Rust delimiter kinds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MultiStackMonoid {
    pub brace: StackMonoid,
    pub paren: StackMonoid,
    pub bracket: StackMonoid,
}

impl MultiStackMonoid {
    pub const IDENTITY: Self = Self {
        brace: StackMonoid::IDENTITY,
        paren: StackMonoid::IDENTITY,
        bracket: StackMonoid::IDENTITY,
    };

    pub const fn combine(self, rhs: Self) -> Self {
        Self {
            brace: self.brace.combine(rhs.brace),
            paren: self.paren.combine(rhs.paren),
            bracket: self.bracket.combine(rhs.bracket),
        }
    }

    fn from_byte(byte: u8) -> Self {
        Self {
            brace: StackMonoid::from_byte(byte, b'{', b'}'),
            paren: StackMonoid::from_byte(byte, b'(', b')'),
            bracket: StackMonoid::from_byte(byte, b'[', b']'),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChunkBraceSummary {
    pub hazard: bool,
    pub braces: StackMonoid,
}

#[inline(always)]
fn hazard(byte: u8) -> bool {
    (byte == b'/') | (byte == b'"') | (byte == b'\'') | (byte == b'#')
}

/// Counts opens, closes and lexical hazards in the low three bytes, respectively.
/// The byte fields cannot carry into one another in a 16-lane reduction.
#[inline(never)]
pub fn classify_brace_lanes_16(chunk: &[u8; 16]) -> u32 {
    let (opens, closes, hazards) = chunk
        .iter()
        .map(|&byte| (u8::from(byte == b'{'), u8::from(byte == b'}'), u8::from(hazard(byte))))
        .fold((0u8, 0u8, 0u8), |(opens, closes, hazards), (open, close, hazard)| {
            (opens.wrapping_add(open), closes.wrapping_add(close), hazards.wrapping_add(hazard))
        });
    u32::from(opens) | (u32::from(closes) << 8) | (u32::from(hazards) << 16)
}

/// Classify each byte independently into open, close and lexical hazard masks.
/// Each mask stores one byte per lane, with values of zero or one.
pub fn classify_brace_masks_16(chunk: &[u8; 16]) -> ([u8; 16], [u8; 16], [u8; 16]) {
    (
        chunk.map(|byte| u8::from(byte == b'{')),
        chunk.map(|byte| u8::from(byte == b'}')),
        chunk.map(|byte| u8::from(hazard(byte))),
    )
}

/// Summarize the raw brace prefix ending at each lane, including that lane.
pub fn prefix_scan_braces_16(chunk: &[u8; 16]) -> [StackMonoid; 16] {
    let lanes = chunk.map(|byte| StackMonoid::from_byte(byte, b'{', b'}'));

    // Each Hillis–Steele stage reads only the previous stage. Combine earlier
    // lanes first because delimiter cancellation depends on order.
    fn stage<const STRIDE: usize>(previous: [StackMonoid; 16]) -> [StackMonoid; 16] {
        let mut next = previous;
        for (lane, &earlier) in next.iter_mut().skip(STRIDE).zip(&previous) {
            *lane = earlier.combine(*lane);
        }
        next
    }

    stage::<8>(stage::<4>(stage::<2>(stage::<1>(lanes))))
}

pub fn classify_hazard_and_braces_16(chunk: &[u8; 16]) -> ChunkBraceSummary {
    summarize_braces(chunk).0
}

fn summarize_braces(chunk: &[u8; 16]) -> (ChunkBraceSummary, bool) {
    let counts = classify_brace_lanes_16(chunk);
    let hazard = counts >> 16 != 0;
    let open = counts & 0xff;
    let close = (counts >> 8) & 0xff;
    let has_braces = counts & 0xffff != 0;
    let braces = if hazard {
        StackMonoid::IDENTITY
    } else if open == 0 || close == 0 {
        // Without both kinds there is no cancellation to resolve in byte order.
        StackMonoid { open, close }
    } else {
        fold_braces(chunk)
    };
    (ChunkBraceSummary { hazard, braces }, has_braces)
}

fn fold_braces(bytes: &[u8]) -> StackMonoid {
    bytes
        .iter()
        .map(|&byte| StackMonoid::from_byte(byte, b'{', b'}'))
        .fold(StackMonoid::IDENTITY, StackMonoid::combine)
}

/// Summarize raw bytes, failing if an intermediate summary is too large.
pub fn checked_reduce_braces_chunks(bytes: &[u8]) -> Result<StackMonoid, StackOverflow> {
    // Only the outer fold can overflow. Each inner fold counts at most 16 bytes.
    bytes.chunks(16).map(fold_braces).try_fold(StackMonoid::IDENTITY, StackMonoid::checked_combine)
}

/// Summarize raw bytes, including delimiters inside literals or comments.
/// Saturate only the final unmatched counts. Use checked_reduce_braces_chunks
/// to detect overflow of any intermediate summary.
pub fn reduce_braces_chunks(bytes: &[u8]) -> StackMonoid {
    // Both counters are bounded by the number of bytes consumed. A later
    // close can still cancel an open beyond u32::MAX.
    let mut open = 0usize;
    let mut close = 0usize;
    for chunk in bytes.chunks(16) {
        let summary = fold_braces(chunk);
        let closes = idx(summary.close);
        close += closes.saturating_sub(open);
        open = open.saturating_sub(closes) + idx(summary.open);
    }
    StackMonoid {
        close: u32::try_from(close).unwrap_or(u32::MAX),
        open: u32::try_from(open).unwrap_or(u32::MAX),
    }
}

/// The summary is meaningful when the chunk has no lexical hazard.
pub fn classify_all_brackets_16(chunk: &[u8; 16]) -> (bool, MultiStackMonoid) {
    summarize_brackets(chunk, |_, _, _| true)
}

fn summarize_brackets(
    chunk: &[u8; 16],
    mut accept: impl FnMut(usize, BracketKind, bool) -> bool,
) -> (bool, MultiStackMonoid) {
    let (hazard, brackets) = classify_bracket_lanes(chunk);
    let mut summary = MultiStackMonoid::IDENTITY;
    if !hazard && brackets {
        for (index, &byte) in chunk.iter().enumerate() {
            if let Some((kind, open)) = delimiter(byte) {
                if !accept(index, kind, open) {
                    break;
                }
                summary = summary.combine(MultiStackMonoid::from_byte(byte));
            }
        }
    }
    (hazard, summary)
}

fn classify_bracket_lanes(chunk: &[u8; 16]) -> (bool, bool) {
    chunk
        .iter()
        .map(|&byte| {
            let bracket = (byte == b'{') | (byte == b'}') | (byte == b'(') | (byte == b')')
                | (byte == b'[') | (byte == b']');
            (hazard(byte), bracket)
        })
        .fold((false, false), |(hazard, brackets), (next_hazard, next_bracket)| {
            (hazard | next_hazard, brackets | next_bracket)
        })
}

/// Return the scan cursor, or the exact closing byte with `depth == 0`.
/// Keep the lexer restart at a proven boundary so a prefix split across chunks
/// (even across a UTF-8 character) remains intact.
pub(crate) fn advance_brace_chunks(bytes: &[u8], boundary: &mut usize, depth: &mut usize) -> usize {
    let mut at = *boundary;
    // Track the last chunk that contains braces. Net cancellation can make
    // a pair's summary the identity, so use the classification counts.
    let mut last_brace_chunk = None;
    while let Some(chunk) = crate::vector::block_at::<16>(bytes, at) {
        let (summary, has_braces) = summarize_braces(chunk);
        if summary.hazard {
            break;
        }
        if has_braces {
            if let Some(after) = summary.braces.apply_depth(*depth) {
                *depth = after;
                last_brace_chunk = Some((at, chunk));
            } else {
                let Some(index) = prefix_scan_braces_16(chunk)
                    .iter()
                    .position(|prefix| *depth <= idx(prefix.close))
                else {
                    // Leave this chunk for the exact scanner.
                    break;
                };
                *depth = 0;
                return at + index;
            }
        }
        at += 16;
    }
    if let Some((start, chunk)) = last_brace_chunk {
        if let Some(index) = chunk.iter().rposition(|&byte| matches!(byte, b'{' | b'}')) {
            *boundary = start + index + 1;
        }
    }
    at
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BracketKind {
    Brace,
    Paren,
    Bracket,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BracketScanError {
    SourceTooLong,
    NestingLimit { at: usize },
}

/// Delimiter statistics for the accepted input. On `NestingLimit { at }`,
/// the summary, matches, first mismatch and peak depths cover `text[..at]`,
/// excluding the opener that exceeded the limit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BracketScanResult {
    /// Matching closes. A wrong-kind close consumes the top opener for recovery.
    pub matched: usize,
    /// First unmatched or wrong-kind close, in byte offsets.
    pub first_mismatch: Option<usize>,
    /// Whether all delimiters match, including their nesting order.
    pub balanced: bool,
    /// Independent peak depths in brace, parenthesis, square bracket order.
    pub max_depths: [usize; 3],
    pub summary: MultiStackMonoid,
    /// Number of complete 16-byte chunks accepted by the fast path.
    pub fast_chunks: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CheckedBracketScan {
    pub result: BracketScanResult,
    /// On failure the scan is incomplete and `result.balanced` is false.
    pub error: Option<BracketScanError>,
}

fn delimiter(byte: u8) -> Option<(BracketKind, bool)> {
    use BracketKind::{Brace, Bracket, Paren};
    match byte {
        b'{' => Some((Brace, true)),
        b'}' => Some((Brace, false)),
        b'(' => Some((Paren, true)),
        b')' => Some((Paren, false)),
        b'[' => Some((Bracket, true)),
        b']' => Some((Bracket, false)),
        _ => None,
    }
}

// Four two-bit kinds per byte keep 4096 levels in 1 KiB. Each live depth
// owns its slot until popped, even when crossing a byte boundary repeatedly.
const STACK_CAPACITY: usize = 4096;

struct Nesting {
    depth: u32,
    // Mismatched closes can leave a kind deeper than the mixed stack.
    // Each increment still consumes one byte of the u32-checked source.
    depths: [u32; 3],
    stack: [u8; STACK_CAPACITY / 4],
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Nesting>() == 1040);

impl Nesting {
    fn observe(
        &mut self,
        scan: &mut CheckedBracketScan,
        at: usize,
        kind: BracketKind,
        open: bool,
    ) {
        let result = &mut scan.result;
        let [brace, paren, bracket] = &mut self.depths;
        let [max_brace, max_paren, max_bracket] = &mut result.max_depths;
        let (code, depth, peak) = match kind {
            BracketKind::Brace => (0u8, brace, max_brace),
            BracketKind::Paren => (1, paren, max_paren),
            BracketKind::Bracket => (2, bracket, max_bracket),
        };
        if open {
            let Some(slot) = self.stack.get_mut(idx(self.depth) / 4) else {
                scan.error = Some(BracketScanError::NestingLimit { at });
                return;
            };
            let shift = (self.depth % 4) * 2;
            *slot = (*slot & !(3 << shift)) | (code << shift);
            *depth += 1;
            *peak = (*peak).max(idx(*depth));
            self.depth += 1;
            return;
        }
        *depth = depth.saturating_sub(1);
        if self.depth != 0 {
            self.depth -= 1;
            let shift = (self.depth % 4) * 2;
            if self.stack.get(idx(self.depth) / 4).is_some_and(|&slot| (slot >> shift) & 3 == code) {
                result.matched += 1;
                return;
            }
        }
        if result.first_mismatch.is_none() {
            result.first_mismatch = Some(at);
        }
    }
}

/// Scan Rust delimiters, with the exact lexer's handling of literals and comments.
pub fn scan_brackets(cpu: Cpu, text: &str) -> BracketScanResult {
    scan_brackets_checked(cpu, text).result
}

/// Report source and nesting limits separately from delimiter mismatches.
pub fn scan_brackets_checked(cpu: Cpu, text: &str) -> CheckedBracketScan {
    let bytes = text.as_bytes();
    let mut scan = CheckedBracketScan {
        error: None,
        result: BracketScanResult {
            matched: 0,
            first_mismatch: None,
            balanced: false,
            max_depths: [0; 3],
            summary: MultiStackMonoid::IDENTITY,
            fast_chunks: 0,
        },
    };
    // Each token length and each per-kind summary is bounded by the source.
    if u32::try_from(bytes.len()).is_err() {
        scan.error = Some(BracketScanError::SourceTooLong);
        return scan;
    }
    let mut nesting = Nesting { stack: [0; STACK_CAPACITY / 4], depth: 0, depths: [0; 3] };
    let mut at = 0;
    let mut boundary = 0;
    while at < bytes.len() {
        if let Some(chunk) = crate::vector::block_at::<16>(bytes, at) {
            let (hazard, summary) = summarize_brackets(chunk, |index, kind, open| {
                nesting.observe(&mut scan, at + index, kind, open);
                boundary = at + index + 1;
                scan.error.is_none()
            });
            if !hazard {
                // Even on overflow the accepted lanes precede the failing opener.
                scan.result.summary = scan.result.summary.combine(summary);
                if scan.error.is_some() {
                    return scan;
                }
                scan.result.fast_chunks += 1;
                at += 16;
                continue;
            }
        }
        let start = crate::skip::resync(bytes, boundary, at);
        let mut cursor = Cursor::new(text, start, false, cpu, Plant::Clean);
        loop {
            let offset = cursor.pos();
            let token = cursor.advance_token();
            if cursor.pos() > at {
                if matches!(token.kind, TokenKind::OpenBrace | TokenKind::CloseBrace | TokenKind::OpenParen
                    | TokenKind::CloseParen | TokenKind::OpenBracket | TokenKind::CloseBracket)
                {
                    if let Some((byte, (kind, open))) = bytes
                        .get(offset)
                        .copied()
                        .and_then(|byte| delimiter(byte).map(|pair| (byte, pair)))
                    {
                        nesting.observe(&mut scan, offset, kind, open);
                        if scan.error.is_some() {
                            return scan;
                        }
                        scan.result.summary = scan.result.summary.combine(MultiStackMonoid::from_byte(byte));
                    }
                }
                at = cursor.pos();
                boundary = at;
                break;
            }
        }
    }
    scan.result.balanced = nesting.depth == 0 && scan.result.first_mismatch.is_none();
    scan
}

#[cfg(test)]
mod tests {
    use super::{
        BracketScanError, BracketScanResult, CheckedBracketScan, MultiStackMonoid, STACK_CAPACITY,
        StackMonoid, StackOverflow, checked_reduce_braces_chunks, classify_all_brackets_16,
        classify_brace_lanes_16, classify_brace_masks_16, classify_hazard_and_braces_16, fold_braces,
        prefix_scan_braces_16, reduce_braces_chunks, scan_brackets, scan_brackets_checked,
    };
    use crate::classify::{Structure, select_at};
    use crate::{Cpu, SkipError, skip_body};
    use blaze_int::idx;
    use rustc_lexer::FrontmatterAllowed as ReferenceFrontmatter;

    fn fixture_text(bytes: &[u8]) -> &str {
        match core::str::from_utf8(bytes) {
            Ok(text) => text,
            Err(error) => panic!("invalid UTF-8 fixture: {error}"),
        }
    }

    #[test]
    fn checked_counts_distinguish_overflow_from_cancellation_and_closure() {
        let mut s = StackMonoid::OPEN;
        for _ in 0..31 {
            let Ok(doubled) = s.checked_combine(s) else {
                panic!("up to 2^31 opens must fit");
            };
            s = doubled;
        }
        assert_eq!(s.checked_combine(s), Err(StackOverflow));
        let closes = StackMonoid { close: u32::MAX, open: 0 };
        assert_eq!(closes.checked_combine(StackMonoid::CLOSE), Err(StackOverflow));
        assert_eq!(StackMonoid::OPEN.checked_combine(closes), Ok(StackMonoid { close: u32::MAX - 1, open: 0 }));
        assert_eq!(StackMonoid::OPEN.checked_apply_depth(usize::MAX), Err(StackOverflow));
        assert_eq!(StackMonoid::CLOSE.checked_apply_depth(1), Ok(None));
        assert_eq!(checked_reduce_braces_chunks(&[b'{'; 17]), Ok(StackMonoid { close: 0, open: 17 }));
    }

    #[test]
    fn nesting_overflow_keeps_the_accepted_prefix_in_every_lane() {
        for lane in 0..16 {
            let mut bytes = [b' '; STACK_CAPACITY + 16 + 32];
            let end = lane + STACK_CAPACITY + 1;
            bytes[lane..end].fill(b'(');
            let text = fixture_text(&bytes);
            let short = scan_brackets_checked(Cpu::SCALAR, &text[..end]);
            assert_eq!(short.error, Some(BracketScanError::NestingLimit { at: end - 1 }));
            assert_eq!(idx(short.result.summary.paren.open), STACK_CAPACITY);
            assert_eq!(short.result.max_depths, [0, STACK_CAPACITY, 0]);
            assert_eq!(short, scan_brackets_checked(Cpu::SCALAR, &text[..end + 32]));
        }
    }

    #[test]
    fn mixed_stack_reuses_depth_slots_until_the_explicit_limit() {
        let mut fixture = [b'('; 64 + 4 * 256 + 64];
        for group in fixture[64..64 + 4 * 256].chunks_exact_mut(4) {
            group.copy_from_slice(b"())(");
        }
        fixture[64 + 4 * 256..].fill(b')');
        let CheckedBracketScan { result, error } = scan_brackets_checked(Cpu::SCALAR, fixture_text(&fixture));
        assert_eq!(error, None);
        assert!(result.balanced);
        assert_eq!(result.matched, 64 + 2 * 256);
        assert_eq!(result.max_depths, [0, 65, 0]);

        let opens = [b'['; STACK_CAPACITY + 16];
        let text = fixture_text(&opens);
        assert_eq!(scan_brackets_checked(Cpu::SCALAR, &text[..STACK_CAPACITY]).error, None);
        for extra in [1, 16] {
            let scan = scan_brackets_checked(Cpu::SCALAR, &text[..STACK_CAPACITY + extra]);
            assert_eq!(scan.error, Some(BracketScanError::NestingLimit { at: STACK_CAPACITY }));
            assert!(!scan.result.balanced);
        }
    }

    #[test]
    fn monoid_laws_and_ordered_chunk_reduction() {
        let bytes = b"}{a}{}{{{}}}a}{}}{}}}}}{a{{a}}}}{}a";
        let full = fold_braces(bytes);
        assert_eq!(reduce_braces_chunks(bytes), full);
        assert_eq!(full.combine(StackMonoid::IDENTITY), full);
        assert_eq!(StackMonoid::IDENTITY.combine(full), full);
        assert_eq!(
            full.net_delta(),
            bytes.iter().map(|&b| i64::from(b == b'{') - i64::from(b == b'}')).sum::<i64>()
        );
        for i in 0..=bytes.len() {
            for j in i..=bytes.len() {
                let a = fold_braces(&bytes[..i]);
                let b = fold_braces(&bytes[i..j]);
                let c = fold_braces(&bytes[j..]);
                assert_eq!(a.combine(b).combine(c), a.combine(b.combine(c)));
                assert_eq!(a.combine(b.combine(c)), full);
            }
        }
        assert_eq!(StackMonoid::CLOSE.combine(StackMonoid::OPEN).apply_depth(1), None);
        assert_eq!(StackMonoid::OPEN.combine(StackMonoid::CLOSE).apply_depth(1), Some(1));
    }

    #[test]
    fn lane_counts_and_chunk_summaries() {
        for byte in 0..=u8::MAX {
            for lane in 0..16 {
                let mut chunk = *b" neutral bytes  ";
                chunk[lane] = byte;
                let counts = classify_brace_lanes_16(&chunk);
                let hazardous = matches!(byte, b'/' | b'"' | b'\'' | b'#');
                assert_eq!(counts, match byte {
                    b'{' => 1,
                    b'}' => 256,
                    _ if hazardous => 65536,
                    _ => 0,
                });
                assert_eq!(classify_hazard_and_braces_16(&chunk).hazard, hazardous);
                let (hazard, summary) = classify_all_brackets_16(&chunk);
                assert_eq!(hazard, hazardous);
                assert_eq!(summary.brace, classify_hazard_and_braces_16(&chunk).braces);
            }
        }
        assert_eq!(classify_brace_lanes_16(&[b'{'; 16]), 16);
        assert_eq!(classify_brace_lanes_16(&[b'}'; 16]), 16 << 8);
        assert_eq!(classify_brace_lanes_16(&[b'#'; 16]), 16 << 16);
    }

    #[test]
    fn parallel_prefix_scan_matches_sequential_and_simd_classify() {
        fn check_masks(bytes: &[u8]) {
            for block in (0..bytes.len()).step_by(64) {
                let [expected] = select_at::<Structure, 1>(Cpu::BASELINE, bytes, block);
                let end = (block + 64).min(bytes.len());
                let mut actual = 0u64;
                for (index, part) in bytes[block..end].chunks(16).enumerate() {
                    let mut chunk = [0; 16];
                    chunk[..part.len()].copy_from_slice(part);
                    let (opens, closes, hazards) = classify_brace_masks_16(&chunk);
                    for (lane, &byte) in chunk.iter().enumerate() {
                        assert_eq!(opens[lane], u8::from(byte == b'{'));
                        assert_eq!(closes[lane], u8::from(byte == b'}'));
                        assert_eq!(hazards[lane], u8::from(matches!(byte, b'/' | b'"' | b'\'' | b'#')));
                        actual |= u64::from(opens[lane] | closes[lane] | hazards[lane]) << (16 * index + lane);
                    }
                }
                assert_eq!(actual, expected, "structural mask at byte {block}");
            }
        }

        for byte in 0..=u8::MAX {
            for lane in 0..16 {
                let mut chunk = [b' '; 16];
                chunk[lane] = byte;
                check_masks(&chunk);
            }
        }
        for text in [
            r###"fn nested() { let raw = r#"}{"#; if raw.is_empty() { /* } */ call(); } }"###,
            "fn quoted() { let letter = '}'; let text = \"{\u{E9}}\"; // }\n consume(letter, text); }",
        ] {
            check_masks(text.as_bytes());
        }

        for chunk in [
            b"{{{{{{{{}}}}}}}}",
            b"}}}}{{{{}}}}{{{{",
            b"{x}{{x}}}{x{{}}}",
            b"{              }",
            b"}              {",
            &[b'}'; 16],
        ] {
            let prefixes = prefix_scan_braces_16(chunk);
            for (lane, prefix) in prefixes.iter().enumerate() {
                assert_eq!(*prefix, fold_braces(&chunk[..=lane]), "prefix through lane {lane} of {chunk:?}");
            }
        }
        for lane in 0..16 {
            let mut source = [b' '; 34];
            source[0] = b'{';
            source[1 + lane] = b'}';
            source[17 + lane] = b'}';
            let text = fixture_text(&source);
            assert_eq!(skip_body(Cpu::BASELINE, text), Ok(1 + lane));
        }
    }

    fn reference(text: &str) -> (BracketScanResult, Result<usize, SkipError>) {
        let mut stack = [0; 240];
        let mut depth = 0;
        let mut matched = 0;
        let mut first_mismatch = None;
        let mut max_depths = [0; 3];
        let mut opens = [0u32; 3];
        let mut closes = [0u32; 3];
        let mut skip = if text.starts_with('{') { Err(SkipError::Unclosed) } else { Err(SkipError::NotAtBrace) };
        let mut at = 0;
        for token in rustc_lexer::tokenize(text, ReferenceFrontmatter::No) {
            let offset = at;
            at += idx(token.len);
            let (index, open) = match &text[offset..at] {
                "{" => (0, true),
                "}" => (0, false),
                "(" => (1, true),
                ")" => (1, false),
                "[" => (2, true),
                "]" => (2, false),
                _ => continue,
            };
            if open {
                stack[depth] = index;
                depth += 1;
                opens[index] += 1;
                max_depths[index] = max_depths[index].max(idx(opens[index]));
            } else {
                let top = if depth == 0 {
                    None
                } else {
                    depth -= 1;
                    Some(stack[depth])
                };
                if top == Some(index) {
                    matched += 1;
                } else if first_mismatch.is_none() {
                    first_mismatch = Some(offset);
                }
                if opens[index] == 0 {
                    closes[index] += 1;
                } else {
                    opens[index] -= 1;
                }
                if index == 0 && opens[0] == 0 && skip == Err(SkipError::Unclosed) {
                    skip = Ok(offset);
                }
            }
        }
        let [brace, paren, bracket] = core::array::from_fn(|i| StackMonoid { close: closes[i], open: opens[i] });
        (BracketScanResult {
            matched,
            first_mismatch,
            balanced: depth == 0 && first_mismatch.is_none(),
            max_depths,
            summary: MultiStackMonoid { brace, paren, bracket },
            fast_chunks: 0,
        }, skip)
    }

    fn assert_parity(text: &str) -> usize {
        let (expected, skip) = reference(text);
        let mut actual = scan_brackets(Cpu::SCALAR, text);
        let fast_chunks = actual.fast_chunks;
        actual.fast_chunks = 0;
        assert_eq!(actual, expected, "{text:?}");
        // The token oracle keeps guarded prefixes, C strings and raw lifetimes whole.
        assert_eq!(skip_body(Cpu::SCALAR, text), skip, "{text:?}");
        fast_chunks
    }

    #[test]
    fn lexical_boundaries_match_the_token_oracle() {
        let pieces = [
            r###"r#" } }) ] " "#; {([])}"###,
            r###"r" } }) ] "; {([])}"###,
            r###"br#" } }) ] "#; {([])}"###,
            r###"cr#" } }) ] "#; {([])}"###,
            r###"" ) [ } \" "; b" } "; c" } "; {([])}"###,
            r###"b'}'; '\''; '}'; 'a: loop { break 'a; }"###,
            r###"k#"}]}"; r#name; 'r#lifetime: {([])}"###,
            "/* [ /* } ( */ } ] */ // } [\n {([])}",
            "érr\" } \"; 🦀r#\" }\"#; {([])}",
            r###"r#"unterminated } ]"###,
        ];
        for padding in 0..48 {
            for piece in pieces {
                let mut fixture = [b' '; 128];
                fixture[0] = b'{';
                let start = 2 + padding;
                let end = start + piece.len();
                fixture[start..end].copy_from_slice(piece.as_bytes());
                let suffix = b" } } ([)]";
                fixture[end..end + suffix.len()].copy_from_slice(suffix);
                assert_parity(fixture_text(&fixture[..end + suffix.len()]));
            }
        }
    }

    #[test]
    fn fast_chunks_and_exact_mixed_nesting() {
        let text = "{ let accumulator = input.iter().map(|value| [value, value + 1]);\n\
                    match accumulator.next() { Some([first, second]) => { first + second } None => 0 } }";
        assert!(assert_parity(text) > 0);
        assert_parity("([)]");
        for suffix in [b"])}", b")}]"] {
            let mut fixture = [0; 480];
            let (opening, closing) = fixture.split_at_mut(240);
            for chunk in opening.chunks_exact_mut(3) {
                chunk.copy_from_slice(b"{([");
            }
            for chunk in closing.chunks_exact_mut(3) {
                chunk.copy_from_slice(suffix);
            }
            assert_parity(fixture_text(&fixture));
        }
    }
}
