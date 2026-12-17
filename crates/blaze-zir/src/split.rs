//! A file cut into top-level parts, after an edit from the cut before it, or on many threads at once.
//!
//! # The scan, and why a cut is a place to resume it
//!
//! One scan ([`scan`]) makes every cut: a token scan outside top-level brace groups, whose ends
//! `blaze_lex::skip_body_with` finds. Its state tracks bracket depth, a possible macro path and a cut it may
//! make once it reads the next token or two ([`Pending`]). A cut is made only when that pending cut is
//! decided, and a pending cut is only ever set at depth 0; so right after a cut is made, the
//! state is the same however the scan got there: depth 0 (moved only by the tokens that decided
//! the cut, which are the text's), nothing pending, at a token boundary of the text. Two scans
//! of one text that both cut at `c` make the same cuts after `c`. And a scan started at a cut
//! `b` with that state, its first token lexed from `b`, makes the cuts a scan from the start
//! makes after `b`, when the cut at `b` is decided by tokens of the text after `b` that it
//! reads too: [`resplit`] and [`join`] rest on these two facts.

use blaze_ids::{ContentId, Domain};
use blaze_lex::{Cpu, DocStyle, FrontmatterAllowed, SkipOptions, TokenKind, skip_body_with, tokenize};
use blaze_memchr::simd::try_for_each_newline;
use blaze_own::{Alloc, cap::Vec};
use blaze_surface::Range;

pub use blaze_memchr::simd::{common_prefix_len as common_prefix, common_suffix_len as common_suffix};

use crate::nested::HeaderTail;
use crate::parallel::OutlinePar;
use crate::scratch::{Guarded, SharedVec, vector};

/// The domain of [`Part::digest`]: a part's bytes, alone.
pub const PART_DOMAIN: &str = "blaze v2 file part 1";

static PART: Domain = Domain::new(PART_DOMAIN);
const BATCH: usize = 64;

/// How a batch of inputs is hashed under one context key: side by side, or one at a time. The
/// one seam between the two (AGENTS.md rule 78); every outline is the same bytes under either.
pub trait Compress {
    /// `blaze_blake3::derive_key_with(key, inputs[i])` into `out[i]`, for each `i`.
    fn derive_many(key: &[u8; 32], inputs: &[&[u8]], out: &mut [[u8; 32]]);
}

/// Inputs side by side, one a SIMD lane (`blaze_blake3::derive_key_many`): what an outline
/// runs.
pub struct SideBySide;

/// Each input by itself (`blaze_blake3::derive_key_with`): the twin [`SideBySide`] is tested
/// equal to.
pub struct OneByOne;

/// The fewest inputs [`SideBySide`] hashes side by side: a call takes as many steps as its
/// longest input has blocks whatever number of lanes are busy, so on 8 lanes one input costs
/// about 4 times its one-shot hash (measured on library/'s entries: 88 ns an input side by side
/// in batches of 64, 168 ns one shot each), and fewer than this many go one at a time. A file
/// outlined part by part has many batches of one or two.
const FEWEST_SIDE_BY_SIDE: usize = 4;

impl Compress for SideBySide {
    fn derive_many(key: &[u8; 32], inputs: &[&[u8]], out: &mut [[u8; 32]]) {
        if inputs.len() < FEWEST_SIDE_BY_SIDE || inputs.len() != out.len() {
            return OneByOne::derive_many(key, inputs, out);
        }
        blaze_blake3::derive_key_many(key, inputs, out);
    }
}

impl Compress for OneByOne {
    fn derive_many(key: &[u8; 32], inputs: &[&[u8]], out: &mut [[u8; 32]]) {
        if inputs.len() != out.len() { out.fill([0; 32]); return; }
        for (input, out) in inputs.iter().zip(out) {
            *out = blaze_blake3::derive_key_with(key, input);
        }
    }
}

/// The digest of each of `ranges` of `text` in [`PART_DOMAIN`](crate::PART_DOMAIN), into the
/// same place of `out`, hashed `BATCH` side by side: [`part_digest`](crate::part_digest) of
/// each. Unequal column lengths invalidate all outputs. An out-of-bounds
/// range invalidates its batch. Invalid outputs use the zero digest.
pub fn part_digests<C: Compress>(text: &[u8], ranges: &[Range], out: &mut [ContentId]) {
    if ranges.len() != out.len() { out.fill(ContentId([0; 32])); return; }
    for (ranges, out) in ranges.chunks(BATCH).zip(out.chunks_mut(BATCH)) {
        let digests = digest_batch::<C>(text, ranges.iter().copied());
        for (out, digest) in out.iter_mut().zip(digests) {
            *out = digest;
        }
    }
}

fn digest_batch<C: Compress>(
    text: &[u8],
    ranges: impl ExactSizeIterator<Item = Range>,
) -> [ContentId; BATCH] {
    let len = ranges.len();
    let mut inputs: [&[u8]; BATCH] = [&[]; BATCH];
    for (input, range) in inputs.iter_mut().zip(ranges) {
        let Some(bytes) = text.get(range.to_usize()) else { return [ContentId([0; 32]); BATCH] };
        *input = bytes;
    }
    let mut out = [[0u8; 32]; BATCH];
    if let Some((inputs, slots)) = inputs.get(..len).zip(out.get_mut(..len)) {
        C::derive_many(PART.context_key(), inputs, slots);
    }
    out.map(ContentId)
}

/// A part's byte digest ([`part_digest`]) identifies its text. Outline reuse also requires
/// the file's edition, extensions and verification gate ([`crate::file_items::outline_with_syntax`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Part {
    pub range: Range,
    pub digest: ContentId,
}

/// The digest of a part's bytes in [`PART_DOMAIN`]: computed on any thread, one per part.
pub fn part_digest(bytes: &[u8]) -> ContentId {
    ContentId::of_domain(&PART, bytes)
}

/// The parts of `text` its top-level items are in, in order, contiguous, covering it: each
/// part is one item or more, with the trivia, attributes and doc comments before them.
///
/// The scan lexes only outside top-level brace groups, whose ends `blaze_lex::skip_body_with` finds.
/// It cuts after a `;` outside brackets unless an inner attribute or doc comment follows (that
/// is an error entry, which the walk tells apart only after an item), and after a top-level
/// `}` outside nested macro input and signature clauses when what follows can only start
/// an item: an identifier that cannot continue the header, an outer attribute, or an outer doc comment.
/// Nowhere else: no expression or type at the top level
/// has a `;` outside brackets, or a `}` followed by such a token, inside one item. A brace
/// group with no end (an unclosed `{`) ends the cutting; the rest is one part.
/// Files too large for u32 offsets yield no parts.
pub fn split_top_level<'a>(text: &str) -> crate::Guarded<'a, Vec<Range>> using alloc: Alloc<'a> {
    split_top_level_with(text, SkipOptions::CURRENT)
}

/// Split with the same literal rules inside and outside brace groups.
pub fn split_top_level_with<'a>(
    text: &str,
    options: SkipOptions,
) -> crate::Guarded<'a, Vec<Range>> using alloc: Alloc<'a> {
    let mut parts = vector::<Range>(alloc);
    serial_ranges(text, options, |range| with alloc = alloc { parts.push(range) });
    parts.freeze()
}

fn serial_ranges(text: &str, options: SkipOptions, mut emit: impl FnMut(Range)) {
    if u32::try_from(text.len()).is_err() { return; }
    let mut start = 0;
    scan(text, 0, options, |cut| {
        emit(Range::new(start, cut));
        start = cut;
        true
    });
    emit(Range::new(start, offset(text.len())));
}

/// [`split_top_level`] with speculative scans scheduled by the caller. The
/// calling thread verifies and reconciles the results in source order.
pub fn split_top_level_par<'a>(
    text: &str,
    chunks: usize,
    par: &impl OutlinePar,
) -> crate::Guarded<'a, Vec<Range>> using alloc: Alloc<'a> {
    split_top_level_par_with(text, chunks, SkipOptions::CURRENT, par)
}

/// Parallel [`split_top_level_with`] using the same options for speculation and reconciliation.
pub fn split_top_level_par_with<'a>(
    text: &str,
    chunks: usize,
    options: SkipOptions,
    par: &impl OutlinePar,
) -> crate::Guarded<'a, Vec<Range>> using alloc: Alloc<'a> {
    if let Some(cuts) = parallel_cuts(text, chunks, options, par) {
        return collect_ranges(&cuts, text.len());
    }
    split_top_level_with(text, options)
}

/// Reconcile speculative cuts in shared storage. A single chunk uses the
/// serial scan, which can emit ranges directly into the caller's output.
fn parallel_cuts<'a>(
    text: &str,
    chunks: usize,
    options: SkipOptions,
    par: &'a impl OutlinePar,
) -> Option<Guarded<'a, Vec<u32>>> {
    struct Job<'a> {
        start: u32,
        until: u32,
        scan: Option<(SharedVec<'a, u32>, End)>,
    }

    let end = u32::try_from(text.len()).ok()?;
    let shared = par.shared_alloc();
    let starts = with alloc = shared.local() { chunk_starts(text, chunks) };
    if starts.len() == 1 {
        return None;
    }
    let mut jobs = vector::<Job<'a>>(shared.local());
    with alloc = shared.local() {
        jobs.extend_from_iter(starts.iter().enumerate().map(|(i, &start)| Job {
            start,
            until: starts.get(i + 1).copied().unwrap_or(end),
            scan: None,
        }));
    }
    par.for_each_mut(jobs.as_mut_slice(), |job, _| {
        let mut cuts = SharedVec::copy_from(&[], shared);
        let end = scan_chunk(text, job.start, job.until, options, |cut| cuts.push(cut));
        job.scan = Some((cuts, end));
    });
    with alloc = shared.local() {
        let mut scans = vector::<Speculated<'a>>(shared.local());
        scans.reserve(jobs.len());
        for job in jobs.iter_mut() {
            let (cuts, end) = blaze_own::take_option(&mut job.scan)?;
            scans.push(Speculated { start: job.start, cuts: cuts.into_local(), end, options });
        }
        Some(join_cuts(text, &scans, options).0)
    }
}

/// The parts covering the text, including its tail after the last cut.
fn ranges(cuts: &[u32], len: usize) -> impl Iterator<Item = Range> + '_ {
    let mut start = 0;
    cuts.iter().copied().chain(core::iter::once(offset(len))).map(move |cut| {
        let range = Range::new(start, cut);
        start = cut;
        range
    })
}

fn collect_ranges<'a>(cuts: &[u32], len: usize) -> crate::Guarded<'a, Vec<Range>> using alloc: Alloc<'a> {
    let mut parts = vector::<Range>(alloc);
    if u32::try_from(len).is_err() { return parts.freeze(); }
    parts.reserve_exact(cuts.len().saturating_add(1));
    parts.extend_from_iter(ranges(cuts, len));
    parts.freeze()
}

fn offset(at: usize) -> u32 {
    u32::try_from(at).unwrap_or(u32::MAX)
}

fn wide(at: u32) -> usize {
    usize::try_from(at).unwrap_or(usize::MAX)
}

/// How a scan ended: at the text's end, at a brace group with no end (no cut after it, ever),
/// or because `cut` said stop.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum End {
    Text,
    Unclosed,
    Stopped,
}

/// The scan from `from`, 0 or a cut (module docs), giving each cut to `cut` in order until it
/// returns false.
pub(super) fn scan(text: &str, from: usize, options: SkipOptions, mut cut: impl FnMut(u32) -> bool) -> End {
    if u32::try_from(text.len()).is_err() || !text.is_char_boundary(from) { return End::Unclosed; }
    let cpu = Cpu::BASELINE;
    let bytes = text.as_bytes();
    let (mut pos, mut frontmatter) = match from {
        0 => (bytes.len() - crate::syntax::after_shebang(text).len(), FrontmatterAllowed::Yes),
        from => (from, FrontmatterAllowed::No),
    };
    let mut depth = 0u32;
    let mut pending = Pending::None;
    let mut path_only = true;
    let mut prev_ident = false;
    let mut prev_pound = false;
    let mut header = HeaderTail::START;
    let mut function = false;
    'restart: while pos < bytes.len() {
        let mut at = pos;
        let Some(tail) = text.get(pos..) else { return End::Unclosed };
        let mut tokens = tokenize(tail, frontmatter, cpu);
        while at < bytes.len() {
            let start = at;
            let Some(rest) = text.get(start..) else { return End::Unclosed };
            // Decide before advancing the lexer. An unterminated legacy cr#
            // would otherwise search to EOF at each such prefix.
            let (kind, len, restart) = if let Some(len) = crate::opaque::legacy_c_prefix(rest, options) {
                (TokenKind::Ident, len, true)
            } else if let Some(literal) = crate::opaque::scan(rest, options) {
                // Opaque literals have no structural role, even on errors.
                (TokenKind::Unknown, literal.len, true)
            } else {
                let Some(token) = tokens.next() else { return End::Unclosed };
                if let Some(prefix) = crate::opaque::token_prefix(token.kind, options) {
                    (prefix.kind, wide(prefix.len), true)
                } else {
                    (token.kind, wide(token.len), false)
                }
            };
            let Some(word) = rest.get(..len).filter(|word| !word.is_empty()) else { return End::Unclosed };
            at = start.saturating_add(len);
            if is_trivia(kind) {
                continue;
            }
            let ident = matches!(kind, TokenKind::Ident | TokenKind::RawIdent);
            let (made, still) = match pending {
                Pending::None => (None, Pending::None),
                Pending::Semi(cut) | Pending::Brace(cut) if kind == TokenKind::Pound => {
                    (None, Pending::Pound(cut))
                }
                Pending::Pound(cut) => ((kind != TokenKind::Bang).then_some(cut), Pending::None),
                Pending::Semi(cut) => {
                    ((!is_doc(kind, DocStyle::Inner)).then_some(cut), Pending::None)
                }
                Pending::Brace(cut) if ident && (word == "using" || HeaderTail::is_contract(word)) => {
                    (None, Pending::Contextual(cut))
                }
                Pending::Contextual(cut) => ((kind == TokenKind::Bang).then_some(cut), Pending::None),
                Pending::Brace(cut) => {
                    let item = ident && !matches!(word, "as" | "else" | "where");
                    ((item || is_doc(kind, DocStyle::Outer)).then_some(cut), Pending::None)
                }
            };
            if let Some(at) = made {
                if !cut(at) {
                    return End::Stopped;
                }
                path_only = true;
                // A contextual macro's name has already been consumed before its bang.
                prev_ident = matches!(pending, Pending::Contextual(_));
                prev_pound = false;
                header = HeaderTail::START;
                function = false;
            }
            pending = still;
            // A standalone invocation has only a path before `!`. A type
            // invocation in `fn f() -> ty!{} where ...` continues the item.
            // A bare `!` in `fn f() -> ! {}` denotes the never type.
            let header_group = depth == 0 && kind == TokenKind::OpenBrace
                && header.header_brace(function, text, start);
            // Both doc styles and attribute prefixes leave the item path intact.
            // Only the bang after '#' belongs to an inner attribute. Bracket
            // depth shields the contents of both #[...] and #![...].
            if depth == 0 {
                function |= kind == TokenKind::Ident && word == "fn";
                if kind == TokenKind::Bang && prev_ident {
                    // Edition-dependent keywords can still be macro names.
                    header = if path_only { HeaderTail::START } else { header.macro_bang() };
                } else if !matches!(kind, TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace) {
                    // As in the nested scan, feed a group once, at its closer.
                    header = header.advance(kind, word);
                }
                path_only &= (ident && !prev_ident && word != "impl")
                    || matches!(kind, TokenKind::Colon | TokenKind::Pound | TokenKind::OpenBracket)
                    || (prev_pound && kind == TokenKind::Bang)
                    || is_doc(kind, DocStyle::Outer)
                    || is_doc(kind, DocStyle::Inner);
                prev_ident = ident;
                prev_pound = kind == TokenKind::Pound;
            }
            if restart {
                pos = at;
                frontmatter = FrontmatterAllowed::No;
                continue 'restart;
            }
            if kind == TokenKind::OpenBrace && depth == 0 {
                let Ok(inside) = skip_body_with(cpu, rest, options) else { return End::Unclosed };
                if inside >= rest.len() { return End::Unclosed; }
                pos = start.saturating_add(inside).saturating_add(1);
                header = header.advance(TokenKind::CloseBrace, "}");
                if !header_group {
                    pending = Pending::Brace(offset(pos));
                }
                frontmatter = FrontmatterAllowed::No;
                continue 'restart;
            } else if kind == TokenKind::Semi && depth == 0 {
                pending = Pending::Semi(offset(at));
            } else if matches!(kind, TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace) {
                depth = depth.saturating_add(1);
            } else if matches!(kind, TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace) {
                // An unbalanced closer is an error the parser reports; the scan stays at the top.
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    header = header.advance(kind, word);
                }
            }
        }
        break;
    }
    End::Text
}

/// A possible cut after `;` or a top-level `}`. A following `#` needs one more token
/// to exclude inner attributes. A contextual clause name after `}` needs one more
/// token to distinguish a standalone macro invocation from a signature continuation.
#[derive(Clone, Copy)]
enum Pending {
    None,
    Semi(u32),
    Brace(u32),
    Contextual(u32),
    Pound(u32),
}

fn is_trivia(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Whitespace
            | TokenKind::Frontmatter { .. }
            | TokenKind::LineComment { doc_style: None }
            | TokenKind::BlockComment { doc_style: None, .. }
    )
}

fn is_doc(kind: TokenKind, style: DocStyle) -> bool {
    matches!(kind,
        TokenKind::LineComment { doc_style } | TokenKind::BlockComment { doc_style, .. }
            if doc_style == Some(style)
    )
}

/// What [`resplit`] gives: the parts of the new text, and how much of it was scanned again.
pub struct Resplit<'a> {
    pub parts: crate::Guarded<'a, Vec<Part>>,
    /// The bytes of the new text scanned and digested again: from the start of the last old
    /// part wholly before the first changed byte, to the first cut the scan made in the common
    /// suffix at an old cut (moved by the edit's length), or to the end.
    pub rescanned: Range,
    /// Whether the scan met an old cut in the common suffix; when not, it ran to the end (an
    /// edit that moved every later cut, an unclosed brace, or no old cut after the edit).
    pub synced: bool,
}

/// A planted bug for [`resplit_in`]'s test: when the scan meets no old cut, the old parts after
/// the edit are kept anyway, as a resplit that trusts the suffix would keep them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Plant {
    Clean,
    KeepSuffixUnsynced,
}

/// The parts of `text`, an edit of `prev_text` whose parts were `prev`, equal to
/// [`split_top_level`] of `text` with each part's [`part_digest`]: the old parts before the
/// edit and after it keep their digests (those after move by the edit's length), and only the
/// bytes between are scanned and digested again.
///
/// The common prefix and suffix are found by a vector compare. The scan restarts at the start
/// `b` of the last old part that ends within the common prefix: that part's tokens decide the
/// cut at `b` and are unchanged (module docs). It stops at the first cut it makes in the common
/// suffix that is an old cut moved by the edit's length: both scans cut there, so they agree
/// after it. When it makes none, it runs to the end, which is the bound: never more than one
/// scan of the text after `b`, and [`Resplit::synced`] says so.
///
/// Invalid previous ranges cause a full rescan. A file too large for u32
/// offsets yields no parts.
pub fn resplit<'a>(prev_text: &str, prev: &[Part], text: &str) -> Resplit<'a> using alloc: Alloc<'a> {
    resplit_with(prev_text, prev, text, SkipOptions::CURRENT)
}

/// Rescan an edit using the same literal rules used to produce `prev`.
/// A change of edition requires a fresh [`split_top_level_with`].
pub fn resplit_with<'a>(
    prev_text: &str,
    prev: &[Part],
    text: &str,
    options: SkipOptions,
) -> Resplit<'a> using alloc: Alloc<'a> {
    resplit_in(prev_text, prev, text, options, Plant::Clean)
}

fn resplit_in<'a>(
    prev_text: &str,
    prev: &[Part],
    text: &str,
    options: SkipOptions,
    plant: Plant,
) -> Resplit<'a> using alloc: Alloc<'a> {
    let mut parts = vector::<Part>(alloc);
    let mut cursor = 0;
    let valid = !prev.is_empty() && (!prev_text.is_empty() || prev.len() == 1) && prev.iter().all(|part| {
        let range = part.range;
        if range.start != cursor || (range.start == range.end && !prev_text.is_empty())
            || prev_text.get(range.to_usize()).is_none() { return false; }
        cursor = range.end;
        true
    }) && wide(cursor) == prev_text.len();
    if !valid || u32::try_from(text.len()).is_err() {
        serial_ranges(text, options, |range| {
            if let Some(bytes) = text.as_bytes().get(range.to_usize()) {
                with alloc = alloc { parts.push(Part { range, digest: part_digest(bytes) }); }
            }
        });
        return Resplit { parts: parts.freeze(), rescanned: Range::new(0, u32::try_from(text.len()).unwrap_or(0)), synced: false };
    }
    let (old, new) = (prev_text.as_bytes(), text.as_bytes());
    let prefix = common_prefix(old, new);
    let suffix = common_suffix(old.get(prefix..).unwrap_or_default(), new.get(prefix..).unwrap_or_default());
    let (old_end, new_end) = (offset(old.len().saturating_sub(suffix)), offset(new.len().saturating_sub(suffix)));
    let prefix = offset(prefix);
    // An edit can extend a part's only token and invalidate the cut before it.
    // Rescan its predecessor too, even when the edit is an append.
    let before = prev.partition_point(|part| part.range.end < prefix);
    let from = prev.get(before.saturating_sub(1)).map_or(0, |part| part.range.start);
    // A deletion can leave very few parts. Reserve for the retained prefix
    // and a small edit, then for the suffix only once we know it's reusable.
    parts.reserve(before.saturating_add(4));
    parts.extend_from_slice(prev.get(..before.saturating_sub(1)).unwrap_or_default());
    let retained = parts.len();
    let mut start = from;
    let mut synced = None;
    scan(text, wide(from), options, |cut| {
        if cut >= new_end {
            let old_cut = old_end.saturating_add(cut.saturating_sub(new_end));
            // Offset zero is a file start, not a resumable cut. A prepended
            // item can turn the old frontmatter into ordinary Rust tokens.
            if old_cut != 0 {
                if let Ok(at) = prev.binary_search_by_key(&old_cut, |part| part.range.start) {
                    synced = Some(at);
                    return false;
                }
            }
        }
        with alloc = alloc {
            parts.push(Part { range: Range::new(start, cut), digest: ContentId([0; 32]) });
        }
        start = cut;
        true
    });
    let planted = (synced.is_none() && plant == Plant::KeepSuffixUnsynced)
        .then(|| prev.partition_point(|part| part.range.start < old_end.max(1)))
        .filter(|&at| at < prev.len());
    let kept = synced.or(planted);
    let shift = |at: u32| new_end.saturating_add(at.saturating_sub(old_end));
    let rescanned_end = kept.and_then(|at| prev.get(at)).map_or(offset(new.len()), |part| shift(part.range.start));
    if planted.is_some() {
        let end =
            retained.saturating_add(parts.get(retained..).unwrap_or_default().partition_point(|part| part.range.end < rescanned_end));
        parts.truncate(end);
        start = parts.last().map_or(from, |part| part.range.end);
    }
    parts.push(Part { range: Range::new(start, rescanned_end), digest: ContentId([0; 32]) });
    for batch in parts.get_mut(retained..).unwrap_or_default().chunks_mut(BATCH) {
        let digests = digest_batch::<SideBySide>(new, batch.iter().map(|part| part.range));
        for (part, digest) in batch.iter_mut().zip(digests) {
            part.digest = digest;
        }
    }
    if let Some(at) = kept {
        let suffix = prev.get(at..).unwrap_or_default();
        parts.reserve_exact(suffix.len());
        for part in suffix {
            let range = Range::new(shift(part.range.start), shift(part.range.end));
            parts.push(Part { range, digest: part.digest });
        }
    }
    Resplit { parts: parts.freeze(), rescanned: Range::new(from, rescanned_end), synced: synced.is_some() }
}

/// Where each of `chunks` speculative scans of `text` starts ([`speculate`]): 0, then for each
/// even share of the text, the first line after it that starts with a byte that is no
/// whitespace and no closing bracket (where a top-level item starts in formatted code). A wrong
/// guess costs time, never the answer: [`join`] checks each. Limit speculation
/// to 256 scans since a guess inside a single long item may scan to EOF.
pub fn chunk_starts<'a>(text: &str, chunks: usize) -> crate::Guarded<'a, Vec<u32>> using alloc: Alloc<'a> {
    let bytes = text.as_bytes();
    let chunks = chunks.clamp(1, bytes.len().clamp(1, 256));
    let mut starts = vector::<u32>(alloc);
    if u32::try_from(text.len()).is_err() { return starts.freeze(); }
    starts.push(0);
    for share in 1..chunks {
        let from = bytes.len() / chunks * share;
        if starts.last().is_some_and(|&last| from < wide(last)) {
            continue;
        }
        // Return the chosen line start through the visitor's early-exit value.
        let Some(tail) = bytes.get(from..) else { break };
        let next = try_for_each_newline(tail, |newline| {
            let at = from.saturating_add(newline).saturating_add(1);
            match bytes.get(at) {
                Some(byte)
                    if !byte.is_ascii_whitespace() && !matches!(byte, b'}' | b')' | b']') =>
                {
                    Err(at)
                }
                Some(_) | None => Ok(()),
            }
        });
        match next {
            Err(at) => starts.push(offset(at)),
            Ok(()) => break,
        }
    }
    starts.freeze()
}

/// One chunk's speculative scan: from its start, as if a cut were there, to its first cut at
/// or past `until`.
pub struct Speculated<'a> {
    start: u32,
    cuts: Guarded<'a, Vec<u32>>,
    end: End,
    options: SkipOptions,
}

/// The speculative scan of the chunk of `text` from `start` (one of [`chunk_starts`]) to
/// `until` (the next one, or the text's length): run on any thread, one per chunk, and given to
/// [`join`] in order.
pub fn speculate<'a>(text: &str, start: u32, until: u32) -> Speculated<'a> using alloc: Alloc<'a> {
    speculate_with(text, start, until, SkipOptions::CURRENT)
}

/// Scan one speculative chunk with the literal rules for [`join_with`].
pub fn speculate_with<'a>(
    text: &str,
    start: u32,
    until: u32,
    options: SkipOptions,
) -> Speculated<'a> using alloc: Alloc<'a> {
    let mut cuts = vector::<u32>(alloc);
    let end = scan_chunk(text, start, until, options, |cut| {
        with alloc = alloc { cuts.push(cut) }
    });
    Speculated { start, cuts, end, options }
}

fn scan_chunk(
    text: &str, start: u32, until: u32, options: SkipOptions, mut push: impl FnMut(u32),
) -> End {
    scan(text, wide(start), options, |cut| {
        push(cut);
        cut < until
    })
}

/// The parts of `text` from its chunks' speculative scans, in order: equal to
/// [`split_top_level`]. The first chunk's scan is the true one. Each later chunk's is checked at
/// its seam: the true scan resumes at the last true cut and runs until it makes a cut that a
/// later chunk's scan made too, whose cuts after it are then taken (module docs); a chunk whose
/// guess was wrong is scanned again by the true scan. The second number is how many bytes the
/// true scan went over again.
pub fn join<'a>(
    text: &str,
    chunks: &[Speculated<'_>],
) -> (crate::Guarded<'a, Vec<Range>>, usize) using alloc: Alloc<'a> {
    join_with(text, chunks, SkipOptions::CURRENT)
}

/// Reconcile scans from [`speculate_with`]. Invalid seams or incompatible options trigger a serial scan.
pub fn join_with<'a>(
    text: &str,
    chunks: &[Speculated<'_>],
    options: SkipOptions,
) -> (crate::Guarded<'a, Vec<Range>>, usize) using alloc: Alloc<'a> {
    let (cuts, again) = join_cuts(text, chunks, options);
    (collect_ranges(&cuts, text.len()), again)
}

fn join_cuts<'a>(
    text: &str,
    chunks: &[Speculated<'_>],
    options: SkipOptions,
) -> (Guarded<'a, Vec<u32>>, usize) using alloc: Alloc<'a> {
    let mut cuts = vector::<u32>(alloc);
    let mut again = 0usize;
    if u32::try_from(text.len()).is_err() { return (cuts, 0); }
    let valid = chunks.iter().all(|chunk| {
        let mut prev = chunk.start;
        chunk.options == options && text.is_char_boundary(wide(prev))
            && chunk.cuts.iter().all(|&cut| {
                let good = cut > prev && text.is_char_boundary(wide(cut));
                prev = cut;
                good
            })
    });
    let Some(first) = chunks.first().filter(|chunk| valid && chunk.start == 0) else {
        scan(text, 0, options, |cut| {
            with alloc = alloc { cuts.push(cut) }
            true
        });
        return (cuts, text.len());
    };
    cuts.extend_from_slice(&first.cuts);
    let mut end = first.end;
    let mut next = 1;
    while end == End::Stopped && next < chunks.len() {
        let last = cuts.last().copied().unwrap_or(0);
        // A chunk wholly before the true scan is passed over.
        let covers = |chunk: &Speculated<'_>| {
            chunk.end != End::Stopped || chunk.cuts.last().is_some_and(|cut| *cut > last)
        };
        let Some(candidate) = chunks.get(next) else { break };
        if !covers(candidate) {
            next += 1;
            continue;
        }
        let mut synced = candidate.cuts.binary_search(&last).ok().map(|at| (next, at));
        if synced.is_none() {
            let mut look = next;
            let resumed = wide(last);
            let before = again;
            end = scan(text, resumed, options, |cut| {
                with alloc = alloc { cuts.push(cut) }
                again = before.saturating_add(wide(cut).saturating_sub(resumed));
                while chunks.get(look).is_some_and(|chunk| chunk.end == End::Stopped
                    && chunk.cuts.last().is_some_and(|last| *last < cut))
                {
                    look += 1;
                }
                match chunks.get(look).map(|chunk| chunk.cuts.binary_search(&cut)) {
                    Some(Ok(at)) => {
                        synced = Some((look, at));
                        false
                    }
                    Some(Err(_)) | None => true,
                }
            });
            if synced.is_none() {
                again = before.saturating_add(text.len().saturating_sub(resumed));
                break;
            }
        }
        let Some((chunk, at)) = synced else { break };
        let Some(scan) = chunks.get(chunk) else { break };
        let Some(tail) = scan.cuts.get(at.saturating_add(1)..) else { break };
        cuts.extend_from_slice(tail);
        end = scan.end;
        next = chunk.saturating_add(1);
    }
    // The last chunk's scan stopped at its first cut past `until`, the text's end: it ran out.
    if end == End::Stopped && next >= chunks.len() {
        let resumed = wide(cuts.last().copied().unwrap_or(0));
        scan(text, resumed, options, |cut| {
            with alloc = alloc { cuts.push(cut) }
            true
        });
        again = again.saturating_add(text.len().saturating_sub(resumed));
    }
    (cuts, again)
}

#[cfg(test)]
mod tests;
