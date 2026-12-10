//! 2-threshold SIMD mega-file top-level item chunk splitter.
//!
//! Enforces the Partition-Invariance Law on huge source files without taxing the 99% small-file
//! fast path:
//! - **Fast path (`bytes.len() < MEGA_FILE_THRESHOLD_BYTES`, 64 KiB):** returns a single slice
//!   `[0..len]` in **O(1)** with zero scanning and zero lexer work.
//! - **Mega-file path (`bytes.len() >= MEGA_FILE_THRESHOLD_BYTES`):** performs one SIMD-assisted
//!   top-level scan (`blaze_lex::tokenize` + 3.4 GB/s `blaze_lex::skip_body`) that groups items
//!   into `~target_chunk_bytes` (64 KiB default) chunks cut strictly at top-level item boundaries
//!   (brace/paren/bracket depth 0, outside line comments, nested block comments, strings, char
//!   literals, and raw strings), keeping outer attributes `#[...]` and outer doc comments `///` /
//!   `/** ... */` attached to the following item and never splitting before inner attributes
//!   `#![...]` or inner doc comments `//!` / `/*! ... */`.
//!
//! Because every emitted cut is a confirmed top-level item boundary, outlining each chunk in
//! parallel and assembling them with [`crate::file_items::Assembled`] produces the exact same
//! item sequence, item-relative spans, attributes, surface digest, and `FileItems` bytes as
//! single-pass whole-file outlining.

#![forbid(unsafe_code)]
#![blaze::sans_io]

use blaze_lex::{Cpu, DocStyle, FrontmatterAllowed, TokenKind, skip_body, tokenize, validate};
use blaze_own::{Alloc, DropWith, cap::Vec};
use blaze_surface::Range;

/// Files strictly smaller than 64 KiB take the O(1) whole-file fast path with zero scanning.
pub const MEGA_FILE_THRESHOLD_BYTES: usize = 64 * 1024;

/// Default target byte budget per top-level chunk on mega-files (64 KiB).
pub const DEFAULT_TARGET_CHUNK_BYTES: usize = 64 * 1024;

/// Tunable thresholds for [`split_source_chunks_with`] and [`split_bytes_chunks_with`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct SplitConfig {
    /// Minimum file size in bytes before scanning for top-level chunk boundaries.
    pub threshold_bytes: usize,
    /// Target byte size of each emitted chunk once the mega-file path activates.
    pub target_chunk_bytes: usize,
}

impl SplitConfig {
    /// Shipped 2-threshold defaults: 64 KiB fast-path cutoff and 64 KiB target chunks.
    pub const DEFAULT: Self = Self {
        threshold_bytes: MEGA_FILE_THRESHOLD_BYTES,
        target_chunk_bytes: DEFAULT_TARGET_CHUNK_BYTES,
    };
}

/// Which path [`split_source_chunks_with`] or [`split_bytes_chunks_with`] took.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SplitPath {
    /// Input was strictly below `threshold_bytes`: returned `[0..len]` in O(1) with 0 scan.
    FastWholeFile,
    /// Input was `>= threshold_bytes`: scanned for exact top-level item boundaries.
    MegaFileScanned,
}

/// Typed refusal returned by the mega-file chunk splitter (no panics on untrusted inputs).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ChunkSplitError {
    /// Source exceeds `u32::MAX` bytes and cannot be addressed by `blaze_surface::Range`.
    SourceTooLarge { len: usize },
    /// `SplitConfig::target_chunk_bytes` must be at least 1 byte.
    ZeroTargetChunkBytes,
    /// Mega-file input bytes were not valid UTF-8 starting at `valid_up_to`.
    InvalidUtf8 { valid_up_to: usize },
    /// The caller's allocator refused to allocate or grow the chunk list.
    AllocFailed,
}

/// Result of splitting a source file into partition-invariant top-level chunks.
pub struct ChunkPlan {
    /// Contiguous, non-overlapping byte ranges covering `0..len` in source order.
    pub chunks: Vec<Range>,
    /// Whether the O(1) fast path or the mega-file boundary scanner ran.
    pub path: SplitPath,
    /// Number of input bytes scanned by the lexer/skipper (strictly `0` on the fast path).
    pub bytes_scanned: usize,
}

impl ChunkPlan {
    /// Contiguous chunk ranges covering the full input.
    #[inline]
    pub fn chunks(&self) -> &[Range] {
        self.chunks.as_slice()
    }

    /// Number of chunks produced (always `>= 1`).
    #[inline]
    pub fn len(&self) -> usize {
        self.chunks.len()
    }

    /// Always `false` for a valid plan, provided for slice ergonomics.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.chunks.is_empty()
    }

    /// Whether the O(1) small-file fast path fired with zero scanning overhead.
    #[inline]
    pub fn is_fast_path(&self) -> bool {
        match self.path {
            SplitPath::FastWholeFile => true,
            SplitPath::MegaFileScanned => false,
        }
    }
}

impl DropWith<Alloc<'_>> for ChunkPlan {
    #[inline]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.chunks.drop_with(alloc);
    }
}

/// Splits UTF-8 source text using [`SplitConfig::DEFAULT`] (64 KiB threshold, 64 KiB chunks).
pub fn split_source_chunks(text: &str) -> Result<ChunkPlan, ChunkSplitError>
using alloc: Alloc<'_> {
    split_source_chunks_with(text, SplitConfig::DEFAULT)
}

/// Splits raw source bytes using [`SplitConfig::DEFAULT`] (64 KiB threshold, 64 KiB chunks).
///
/// Files strictly below 64 KiB return `[0..bytes.len()]` in O(1) without scanning or UTF-8
/// validation; mega-files validate UTF-8 once via SIMD `blaze_lex::validate` before scanning.
pub fn split_bytes_chunks(bytes: &[u8]) -> Result<ChunkPlan, ChunkSplitError>
using alloc: Alloc<'_> {
    split_bytes_chunks_with(bytes, SplitConfig::DEFAULT)
}

/// Splits raw source bytes with explicit [`SplitConfig`] thresholds.
pub fn split_bytes_chunks_with(bytes: &[u8], cfg: SplitConfig) -> Result<ChunkPlan, ChunkSplitError>
using alloc: Alloc<'_> {
    if cfg.target_chunk_bytes == 0 {
        return Err(ChunkSplitError::ZeroTargetChunkBytes);
    }
    let end = to_u32_offset(bytes.len())?;
    if bytes.len() < cfg.threshold_bytes {
        return fast_whole_file(end);
    }
    let validated = validate(Cpu::BASELINE, bytes)
        .map_err(|invalid| ChunkSplitError::InvalidUtf8 { valid_up_to: invalid.valid_up_to })?;
    scan_mega_file(validated.as_str(), end, cfg.target_chunk_bytes)
}

/// Splits UTF-8 source text with explicit [`SplitConfig`] thresholds.
pub fn split_source_chunks_with(text: &str, cfg: SplitConfig) -> Result<ChunkPlan, ChunkSplitError>
using alloc: Alloc<'_> {
    if cfg.target_chunk_bytes == 0 {
        return Err(ChunkSplitError::ZeroTargetChunkBytes);
    }
    let end = to_u32_offset(text.len())?;
    if text.len() < cfg.threshold_bytes {
        return fast_whole_file(end);
    }
    scan_mega_file(text, end, cfg.target_chunk_bytes)
}

fn to_u32_offset(at: usize) -> Result<u32, ChunkSplitError> {
    u32::try_from(at).map_err(|_| ChunkSplitError::SourceTooLarge { len: at })
}

fn wide_offset(at: u32) -> Result<usize, ChunkSplitError> {
    usize::try_from(at).map_err(|_| ChunkSplitError::SourceTooLarge { len: usize::MAX })
}

fn fast_whole_file(end: u32) -> Result<ChunkPlan, ChunkSplitError>
using alloc: Alloc<'_> {
    let mut chunks =
        Vec::try_with_capacity(1).map_err(|_| ChunkSplitError::AllocFailed)?;
    if chunks.try_push(Range::new(0, end)).is_err() {
        chunks.drop_with(alloc);
        return Err(ChunkSplitError::AllocFailed);
    }
    Ok(ChunkPlan { chunks, path: SplitPath::FastWholeFile, bytes_scanned: 0 })
}

/// Pending top-level cut decided once the next non-trivia token arrives.
#[derive(Clone, Copy)]
enum Pending {
    /// No boundary candidate is open.
    None,
    /// Saw a top-level `;` at depth 0; cut after it unless an inner doc comment or `#![...]` follows.
    Semi(u32),
    /// Saw a top-level `}` closing a depth-0 brace group; cut after it when what follows starts an item.
    Brace(u32),
    /// Saw `#` after a top-level `;` or `}`; cut unless `!` follows (`#![...]` inner attribute).
    Pound(u32),
}

fn is_trivia(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Whitespace
            | TokenKind::LineComment { doc_style: None }
            | TokenKind::BlockComment { doc_style: None, .. }
    )
}

fn is_doc(kind: TokenKind, style: DocStyle) -> bool {
    match kind {
        TokenKind::LineComment { doc_style } | TokenKind::BlockComment { doc_style, .. } => {
            doc_style == Some(style)
        }
        _ => false,
    }
}

/// Scans a mega-file once using SIMD `skip_body` + exact top-level tokenization, cutting only at
/// confirmed top-level item boundaries once `cut - chunk_start >= target_chunk_bytes`.
fn scan_mega_file(
    text: &str,
    end: u32,
    target_chunk_bytes: usize,
) -> Result<ChunkPlan, ChunkSplitError>
using alloc: Alloc<'_> {
    let bytes = text.as_bytes();
    let est_chunks = bytes.len().div_ceil(target_chunk_bytes).max(1);
    let mut chunks =
        Vec::try_with_capacity(est_chunks).map_err(|_| ChunkSplitError::AllocFailed)?;

    let cpu = Cpu::BASELINE;
    // Preserve shebang (`#!` that is not an inner attribute `#![`) inside chunk 0.
    let mut pos = if bytes.starts_with(b"#!") && !bytes.starts_with(b"#![") {
        blaze_memchr::memchr(b'\n', bytes).map_or(bytes.len(), |nl| nl + 1)
    } else {
        0
    };
    let mut frontmatter = FrontmatterAllowed::Yes;
    let mut depth: u32 = 0;
    let mut pending = Pending::None;
    let mut chunk_start: u32 = 0;

    'restart: while pos < bytes.len() {
        let mut at = pos;
        for token in tokenize(&text[pos..], frontmatter, cpu) {
            let start = at;
            let token_len = match wide_offset(token.len) {
                Ok(n) => n,
                Err(err) => {
                    chunks.drop_with(alloc);
                    return Err(err);
                }
            };
            at += token_len;
            let kind = token.kind;
            if is_trivia(kind) {
                continue;
            }

            let (confirmed_cut, next_pending) = match pending {
                Pending::None => (None, Pending::None),
                Pending::Semi(cut) | Pending::Brace(cut) if kind == TokenKind::Pound => {
                    (None, Pending::Pound(cut))
                }
                Pending::Pound(cut) => {
                    // `#` followed by `!` is an inner attribute `#![...]`: never split before it.
                    // `#` followed by `[` is an outer attribute `#[...]`: confirm cut BEFORE `#`
                    // so the outer attribute stays attached to the following item!
                    let ok = kind != TokenKind::Bang;
                    (ok.then_some(cut), Pending::None)
                }
                Pending::Semi(cut) => {
                    let ok = !is_doc(kind, DocStyle::Inner);
                    (ok.then_some(cut), Pending::None)
                }
                Pending::Brace(cut) => {
                    let word = &text[start..at];
                    let starts_item = (kind == TokenKind::Ident && word != "as" && word != "else")
                        || kind == TokenKind::RawIdent
                        || is_doc(kind, DocStyle::Outer);
                    (starts_item.then_some(cut), Pending::None)
                }
            };
            pending = next_pending;

            if let Some(cut) = confirmed_cut {
                let cut_usize = match wide_offset(cut) {
                    Ok(v) => v,
                    Err(err) => {
                        chunks.drop_with(alloc);
                        return Err(err);
                    }
                };
                let start_usize = match wide_offset(chunk_start) {
                    Ok(v) => v,
                    Err(err) => {
                        chunks.drop_with(alloc);
                        return Err(err);
                    }
                };
                if cut > chunk_start
                    && cut < end
                    && cut_usize.saturating_sub(start_usize) >= target_chunk_bytes
                {
                    if chunks.try_push(Range::new(chunk_start, cut)).is_err() {
                        chunks.drop_with(alloc);
                        return Err(ChunkSplitError::AllocFailed);
                    }
                    chunk_start = cut;
                }
            }

            match kind {
                TokenKind::OpenBrace if depth == 0 => {
                    let Ok(inside) = skip_body(cpu, &text[start..]) else {
                        // Unclosed top-level `{`: stop cutting so the tail stays one whole chunk.
                        break 'restart;
                    };
                    pos = start + inside + 1;
                    let brace_end = match to_u32_offset(pos) {
                        Ok(v) => v,
                        Err(err) => {
                            chunks.drop_with(alloc);
                            return Err(err);
                        }
                    };
                    pending = Pending::Brace(brace_end);
                    frontmatter = FrontmatterAllowed::No;
                    continue 'restart;
                }
                TokenKind::Semi if depth == 0 => {
                    let semi_end = match to_u32_offset(at) {
                        Ok(v) => v,
                        Err(err) => {
                            chunks.drop_with(alloc);
                            return Err(err);
                        }
                    };
                    pending = Pending::Semi(semi_end);
                }
                TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace => {
                    depth = depth.saturating_add(1);
                }
                TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace => {
                    depth = depth.saturating_sub(1);
                }
                _ => {}
            }
        }
        break;
    }

    if chunks.try_push(Range::new(chunk_start, end)).is_err() {
        chunks.drop_with(alloc);
        return Err(ChunkSplitError::AllocFailed);
    }

    Ok(ChunkPlan { chunks, path: SplitPath::MegaFileScanned, bytes_scanned: bytes.len() })
}

#[cfg(test)]
mod tests {
    use blaze_ids::ContentId;
    use blaze_own::{DropWith, testing::heap};
    use blaze_surface::Edition;
    use std::string::String as StdString;
    use std::vec::Vec as StdVec;

    use super::*;
    use crate::file_items::{Assembled, outline, outline_item};

    #[test]
    fn small_file_below_threshold_takes_o1_fast_path_with_zero_scan() {
        let alloc = heap().alloc();

        // Empty file -> 1 empty chunk, fast path, 0 bytes scanned.
        let empty = with alloc = alloc { split_source_chunks("") };
        let Ok(empty_plan) = empty else {
            panic!("empty file split should succeed");
        };
        assert!(empty_plan.is_fast_path());
        assert_eq!(empty_plan.bytes_scanned, 0);
        assert_eq!(empty_plan.chunks(), &[Range::new(0, 0)]);
        empty_plan.drop_with(alloc);

        // Just under 64 KiB threshold -> O(1) fast path, 0 scan, even on raw bytes.
        let mut small = StdString::with_capacity(MEGA_FILE_THRESHOLD_BYTES - 1);
        while small.len() + 24 < MEGA_FILE_THRESHOLD_BYTES {
            small.push_str("pub fn f() -> u32 { 1 }\n");
        }
        assert!(small.len() < MEGA_FILE_THRESHOLD_BYTES);

        let small_len_u32 = u32::try_from(small.len()).expect("small len fits u32");
        let plan = with alloc = alloc { split_bytes_chunks(small.as_bytes()) };
        let Ok(plan) = plan else {
            panic!("small file split should succeed");
        };
        assert!(plan.is_fast_path());
        assert_eq!(plan.bytes_scanned, 0);
        assert_eq!(plan.len(), 1);
        assert_eq!(plan.chunks(), &[Range::new(0, small_len_u32)]);
        plan.drop_with(alloc);
    }

    /// Generates a valid `>= 192 KiB` mega-file packed with lexical traps (nested block comments,
    /// line comments with braces, raw strings containing fake items, escaped strings, char
    /// literals `'{'`/`'}'`, stacked outer `#[cfg(...)]` attributes, outer `///` and `/** */` doc
    /// comments, structs, enums, traits, impls, consts, and fns).
    fn build_synthetic_mega_file(min_bytes: usize) -> StdString {
        let mut src = StdString::with_capacity(min_bytes + 4096);
        src.push_str("//! Module inner doc comment stays in chunk 0.\n");
        src.push_str("#![doc = \"synthetic 192 KiB mega-file\"]\n\n");

        let mut idx: u32 = 0;
        while src.len() < min_bytes {
            use core::fmt::Write as _;
            let _ = writeln!(
                src,
                "/// Outer doc line 1 for Struct{idx}.\n\
                 /// Outer doc line 2 with fake brace {{ and semi ;.\n\
                 #[cfg(not(target_os = \"none\"))]\n\
                 #[repr(C)]\n\
                 pub struct Struct{idx} {{\n\
                     pub field_a: u64,\n\
                     pub field_b: u32,\n\
                 }}\n\
                 \n\
                 /** Outer block doc for impl Struct{idx} /* nested comment {{ }} */ */\n\
                 #[cfg(all(unix, not(windows)))]\n\
                 impl Struct{idx} {{\n\
                     pub fn raw_trap(&self) -> &'static str {{\n\
                         // Line comment with fake }} fn bogus() {{}}\n\
                         /* outer comment /* inner comment {{ fn fake_{idx}() {{}} }} */ still comment */\n\
                         let _open: char = '{{';\n\
                         let _close: char = '}}';\n\
                         let _quote: char = '\\'';\n\
                         let _escaped = \"\\\"}} fn fake_in_str() {{}}\";\n\
                         r#\"fn fake_in_raw_{idx}() {{ struct NeverSplit; }}\"#\n\
                     }}\n\
                 }}\n\
                 \n\
                 /// Outer doc attached to standalone fn.\n\
                 #[inline]\n\
                 pub const fn helper_{idx}(x: u32) -> u32 {{\n\
                     let arr: [u8; {{ 2 }}] = [1, 2];\n\
                     x.wrapping_add(u32::from(arr[0]))\n\
                 }}\n\
                 \n\
                 #[cfg(not(feature = \"off\"))]\n\
                 pub const CONST_{idx}: u32 = {{ 10 + 20 }};\n"
            );
            idx += 1;
        }
        src
    }

    #[test]
    fn mega_file_192kib_splits_and_matches_whole_file_outline_exact() {
        let alloc = heap().alloc();
        let mega = build_synthetic_mega_file(192 * 1024);
        assert!(mega.len() >= 192 * 1024);

        let plan = with alloc = alloc { split_source_chunks(&mega) };
        let Ok(plan) = plan else {
            panic!("192 KiB mega-file split should succeed");
        };
        assert!(!plan.is_fast_path());
        assert_eq!(plan.bytes_scanned, mega.len());
        assert!(
            plan.len() >= 3,
            "192 KiB mega-file must split into >= 3 chunks, got {}",
            plan.len()
        );

        // Verify exact contiguous partition covering 0..mega.len() on char boundaries.
        let mut cursor: u32 = 0;
        let mega_len_u32 = u32::try_from(mega.len()).expect("mega len fits u32");
        for &range in plan.chunks() {
            assert_eq!(range.start, cursor, "chunks must be contiguous");
            assert!(range.end > range.start, "chunks must be non-empty");
            assert!(mega.is_char_boundary(range.to_usize().start));
            assert!(mega.is_char_boundary(range.to_usize().end));
            cursor = range.end;
        }
        assert_eq!(cursor, mega_len_u32, "chunks must cover entire file");

        // Single-pass whole-file outline.
        let whole = outline(&mega, Edition::E2024, alloc);
        assert!(whole.errors().is_empty(), "whole-file outline had syntax errors");

        // Independent per-chunk outlining + assembly (exact Partition Invariance check).
        let mut chunk_outlines = StdVec::with_capacity(plan.len());
        for &range in plan.chunks() {
            let chunk_text = &mega[range.to_usize()];
            let part_outline = outline_item(chunk_text, Edition::E2024, alloc);
            assert!(
                part_outline.errors().is_empty(),
                "chunk {}..{} produced syntax errors (split mid-item or orphaned attr)",
                range.start,
                range.end
            );
            chunk_outlines.push((range.start, part_outline));
        }

        let assembled = Assembled::new(
            chunk_outlines.iter().map(|(base, out)| (*base, out)),
            alloc,
        );
        let merged = assembled.to_outline(alloc);

        // Exact item sequence, item-relative spans, attributes, surface digest, and record bytes!
        assert_eq!(merged.items(), whole.items(), "item sequence and spans must match exactly");
        assert_eq!(merged.surface(), whole.surface(), "surface digest must match exactly");
        assert_eq!(merged.file_attrs(), whole.file_attrs(), "file inner attrs must match");
        assert_eq!(merged.errors().len(), whole.errors().len());
        for (idx, (m_item, w_item)) in merged.items().iter().zip(whole.items().iter()).enumerate() {
            assert_eq!(
                merged.attrs(m_item),
                whole.attrs(w_item),
                "item {idx} outer attributes/doc comments must match (zero orphaned attrs)"
            );
        }

        let file_id = ContentId::of(crate::FILE_ITEMS_DOMAIN, mega.as_bytes());
        let whole_record = whole
            .to_file_items(&mega, file_id, alloc)
            .expect("whole FileItems record");
        let merged_record = merged
            .to_file_items(&mega, file_id, alloc)
            .expect("merged FileItems record");
        assert_eq!(
            whole_record.as_slice(),
            merged_record.as_slice(),
            "chunked+assembled FileItems bytes must be byte-for-byte identical to whole-file"
        );

        plan.drop_with(alloc);
    }

    #[test]
    fn mega_file_single_giant_item_never_splits_mid_item() {
        let alloc = heap().alloc();
        let mut src = StdString::with_capacity(96 * 1024);
        src.push_str("pub fn giant_single_fn() -> u64 {\n    let mut acc: u64 = 0;\n");
        while src.len() < 80 * 1024 {
            src.push_str("    acc = acc.wrapping_add(1); /* { } */ let _ = \"fn fake() {}\";\n");
        }
        src.push_str("    acc\n}\n");

        let plan = with alloc = alloc { split_source_chunks(&src) };
        let Ok(plan) = plan else {
            panic!("single giant item split should succeed");
        };
        assert!(!plan.is_fast_path());
        assert_eq!(plan.len(), 1, "single top-level item must never be split mid-item");
        let len_u32 = u32::try_from(src.len()).expect("len fits u32");
        assert_eq!(plan.chunks(), &[Range::new(0, len_u32)]);
        plan.drop_with(alloc);
    }

    #[test]
    fn rejects_zero_target_chunk_bytes_and_invalid_utf8_on_mega_file() {
        let alloc = heap().alloc();

        let bad_cfg = SplitConfig { threshold_bytes: 16, target_chunk_bytes: 0 };
        let res = with alloc = alloc { split_source_chunks_with("fn a() {}", bad_cfg) };
        match res {
            Ok(plan) => {
                plan.drop_with(alloc);
                panic!("zero target_chunk_bytes must be rejected");
            }
            Err(ChunkSplitError::ZeroTargetChunkBytes) => {}
            Err(_) => panic!("expected ZeroTargetChunkBytes"),
        }

        let mut bad_bytes = StdVec::with_capacity(MEGA_FILE_THRESHOLD_BYTES + 16);
        bad_bytes.resize(MEGA_FILE_THRESHOLD_BYTES, b' ');
        bad_bytes.push(0xFF);
        bad_bytes.push(0xFE);
        let utf8_res = with alloc = alloc { split_bytes_chunks(&bad_bytes) };
        match utf8_res {
            Ok(plan) => {
                plan.drop_with(alloc);
                panic!("invalid UTF-8 on mega-file must be rejected");
            }
            Err(ChunkSplitError::InvalidUtf8 { valid_up_to }) => {
                assert_eq!(valid_up_to, MEGA_FILE_THRESHOLD_BYTES);
            }
            Err(_) => panic!("expected InvalidUtf8"),
        }
    }
}
