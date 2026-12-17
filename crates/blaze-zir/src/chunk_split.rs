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

use blaze_lex::{Cpu, SkipOptions, validate};
use blaze_own::{Alloc, cap::Vec};
use crate::scratch::guard;
use crate::split::{End, scan};
use blaze_surface::{Edition, Range};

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
pub struct ChunkPlan<'a> {
    /// Contiguous, non-overlapping byte ranges covering `0..len` in source order.
    pub chunks: crate::Guarded<'a, Vec<Range>>,
    /// Whether the O(1) fast path or the mega-file boundary scanner ran.
    pub path: SplitPath,
    /// Number of input bytes scanned by the lexer/skipper (strictly `0` on the fast path).
    pub bytes_scanned: usize,
}

impl ChunkPlan<'_> {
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

/// Splits UTF-8 source text using [`SplitConfig::DEFAULT`] (64 KiB threshold, 64 KiB chunks).
pub fn split_source_chunks<'a>(text: &str) -> Result<ChunkPlan<'a>, ChunkSplitError>
using alloc: Alloc<'a> {
    split_source_chunks_with(text, SplitConfig::DEFAULT)
}

/// Splits raw source bytes using [`SplitConfig::DEFAULT`] (64 KiB threshold, 64 KiB chunks).
///
/// Files strictly below 64 KiB return `[0..bytes.len()]` in O(1) without scanning or UTF-8
/// validation; mega-files validate UTF-8 once via SIMD `blaze_lex::validate` before scanning.
pub fn split_bytes_chunks<'a>(bytes: &[u8]) -> Result<ChunkPlan<'a>, ChunkSplitError>
using alloc: Alloc<'a> {
    split_bytes_chunks_with(bytes, SplitConfig::DEFAULT)
}

/// Default thresholds with the source edition's literal rules.
pub fn split_source_chunks_for_edition<'a>(text: &str, edition: Edition) -> Result<ChunkPlan<'a>, ChunkSplitError>
using alloc: Alloc<'a> {
    split_source_chunks_with_options(text, SplitConfig::DEFAULT, crate::skip_options(edition))
}

/// Raw bytes with default thresholds and the source edition's literal rules.
pub fn split_bytes_chunks_for_edition<'a>(bytes: &[u8], edition: Edition) -> Result<ChunkPlan<'a>, ChunkSplitError>
using alloc: Alloc<'a> {
    split_bytes_chunks_with_options(bytes, SplitConfig::DEFAULT, crate::skip_options(edition))
}

/// Splits raw source bytes with explicit [`SplitConfig`] thresholds.
pub fn split_bytes_chunks_with<'a>(bytes: &[u8], cfg: SplitConfig) -> Result<ChunkPlan<'a>, ChunkSplitError>
using alloc: Alloc<'a> {
    split_bytes_chunks_with_options(bytes, cfg, SkipOptions::CURRENT)
}

/// Splits raw bytes with explicit thresholds and literal rules.
pub fn split_bytes_chunks_with_options<'a>(
    bytes: &[u8], cfg: SplitConfig, options: SkipOptions,
) -> Result<ChunkPlan<'a>, ChunkSplitError> using alloc: Alloc<'a> {
    if cfg.target_chunk_bytes == 0 {
        return Err(ChunkSplitError::ZeroTargetChunkBytes);
    }
    let end = to_u32_offset(bytes.len())?;
    if bytes.len() < cfg.threshold_bytes {
        return fast_whole_file(end);
    }
    let validated = validate(Cpu::BASELINE, bytes)
        .map_err(|invalid| ChunkSplitError::InvalidUtf8 { valid_up_to: invalid.valid_up_to })?;
    scan_mega_file(validated.as_str(), end, cfg.target_chunk_bytes, options)
}

/// Splits UTF-8 source text with explicit [`SplitConfig`] thresholds.
pub fn split_source_chunks_with<'a>(text: &str, cfg: SplitConfig) -> Result<ChunkPlan<'a>, ChunkSplitError>
using alloc: Alloc<'a> {
    split_source_chunks_with_options(text, cfg, SkipOptions::CURRENT)
}

/// Splits UTF-8 text with explicit thresholds and literal rules.
pub fn split_source_chunks_with_options<'a>(
    text: &str, cfg: SplitConfig, options: SkipOptions,
) -> Result<ChunkPlan<'a>, ChunkSplitError> using alloc: Alloc<'a> {
    if cfg.target_chunk_bytes == 0 {
        return Err(ChunkSplitError::ZeroTargetChunkBytes);
    }
    let end = to_u32_offset(text.len())?;
    if text.len() < cfg.threshold_bytes {
        return fast_whole_file(end);
    }
    scan_mega_file(text, end, cfg.target_chunk_bytes, options)
}

fn to_u32_offset(at: usize) -> Result<u32, ChunkSplitError> {
    let Ok(offset) = u32::try_from(at) else {
        return Err(ChunkSplitError::SourceTooLarge { len: at });
    };
    Ok(offset)
}

fn fast_whole_file<'a>(end: u32) -> Result<ChunkPlan<'a>, ChunkSplitError>
using alloc: Alloc<'a> {
    let Ok(ranges) = Vec::try_from_slice(&[Range::new(0, end)]) else {
        return Err(ChunkSplitError::AllocFailed);
    };
    let chunks = guard(ranges, alloc);
    Ok(ChunkPlan { chunks: chunks.freeze(), path: SplitPath::FastWholeFile, bytes_scanned: 0 })
}

/// Scans a mega-file once using SIMD `skip_body` + exact top-level tokenization, cutting only at
/// confirmed top-level item boundaries once `cut - chunk_start >= target_chunk_bytes`.
fn scan_mega_file<'a>(
    text: &str,
    end: u32,
    target_chunk_bytes: usize,
    options: SkipOptions,
) -> Result<ChunkPlan<'a>, ChunkSplitError>
using alloc: Alloc<'a> {
    let bytes = text.as_bytes();
    // A tiny target on one large item must not reserve one range per byte.
    let est_chunks = (bytes.len() / target_chunk_bytes + usize::from(bytes.len() % target_chunk_bytes != 0))
        .clamp(1, 4096);
    let Ok(ranges) = Vec::<Range>::try_with_capacity(est_chunks) else {
        return Err(ChunkSplitError::AllocFailed);
    };
    let mut chunks = guard(ranges, alloc);

    let mut chunk_start = 0u32;
    // The caller already proved that every offset fits u32. Only allocation
    // failure stops the visitor; an unclosed group belongs to the final chunk.
    let outcome = scan(text, 0, options, |cut| {
        let size = cut.saturating_sub(chunk_start);
        if cut <= end && usize::try_from(size).is_ok_and(|n| n >= target_chunk_bytes) {
            let pushed = with alloc = alloc { chunks.try_push(Range::new(chunk_start, cut)) };
            if pushed.is_err() {
                return false;
            }
            chunk_start = cut;
        }
        true
    });
    if outcome == End::Stopped || chunks.try_push(Range::new(chunk_start, end)).is_err() {
        return Err(ChunkSplitError::AllocFailed);
    }

    Ok(ChunkPlan { chunks: chunks.freeze(), path: SplitPath::MegaFileScanned, bytes_scanned: bytes.len() })
}

#[cfg(test)]
mod tests {
    use blaze_ids::ContentId;
    use blaze_own::{cap::String, testing::heap};

    use super::{
        Alloc, ChunkSplitError, Edition, MEGA_FILE_THRESHOLD_BYTES, Range, SplitConfig, Vec, guard,
        split_bytes_chunks, split_bytes_chunks_with_options, split_source_chunks,
        split_source_chunks_with, split_source_chunks_with_options,
    };
    use crate::scratch::Guarded;
    use crate::file_items::{Assembled, Outline, outline, outline_item};

    #[test]
    fn byte_and_text_chunks_obey_edition_boundaries() {
        let cfg = SplitConfig { threshold_bytes: 0, target_chunk_bytes: 1 };
        for (edition, text, count) in [
            (Edition::E2015, r#"m!(c"}"); fn b() {}"#, 2),
            (Edition::E2018, r##"m!(cr#"}"); fn b() {}"##, 2),
            (Edition::E2021, r##"m!(cr#"}"); fn b() {}"##, 1),
            (Edition::E2021, r##"m!(re#"}"#); fn b() {}"##, 2),
            (Edition::E2024, r##"m!(re#"}"#); fn b() {}"##, 2),
            (Edition::E2021, r##"m!(re#"}"); fn b() {}"##, 2),
            (Edition::E2024, r##"m!(re#"}"); fn b() {}"##, 1),
            (Edition::E2021, r#"const A: T = f"{f"{ "{" }"}"; fn b() {}"#, 2),
            (Edition::E2024, r#"fn a() { f"{f"{ "{" }"}" } fn b() {}"#, 2),
        ] {
            let options = crate::skip_options(edition);
            with alloc = heap().alloc() {
                let Ok(plan) = split_source_chunks_with_options(text, cfg, options) else { panic!("{text}") };
                let Ok(raw) = split_bytes_chunks_with_options(text.as_bytes(), cfg, options) else { panic!("{text}") };
                assert_eq!(plan.chunks(), raw.chunks(), "{text}");
                assert_eq!(plan.len(), count, "{text}");
                if count == 2 {
                    assert_eq!(&text[plan.chunks()[1].to_usize()], " fn b() {}");
                }
            }
        }
    }

    #[test]
    fn mega_file_keeps_inner_attributes_with_the_first_macro_only() {
        let text = "//! docs\n/*! more */\n#![cfg(all(x, y))]\nm!{}\nn!{}\nfn next() {}";
        let cfg = SplitConfig { threshold_bytes: 0, target_chunk_bytes: 1 };
        let plan = with alloc = heap().alloc() { split_source_chunks_with(text, cfg) };
        let Ok(plan) = plan else { panic!("valid macro items") };
        assert_eq!(plan.len(), 3);
        let chunks = plan.chunks();
        assert_eq!(&text[chunks[0].to_usize()], "//! docs\n/*! more */\n#![cfg(all(x, y))]\nm!{}");
        assert_eq!(&text[chunks[1].to_usize()], "\nn!{}");
        assert_eq!(&text[chunks[2].to_usize()], "\nfn next() {}");
    }

    #[test]
    fn small_file_below_threshold_takes_o1_fast_path_with_zero_scan() -> Result<(), std::string::String> {
        let alloc = heap().alloc();

        // Empty file -> 1 empty chunk, fast path, 0 bytes scanned.
        let empty = with alloc = alloc { split_source_chunks("") };
        let empty_plan = empty.map_err(|_| "empty file split failed")?;
        assert!(empty_plan.is_fast_path());
        assert_eq!(empty_plan.bytes_scanned, 0);
        assert_eq!(empty_plan.chunks(), &[Range::new(0, 0)]);

        // Just under 64 KiB threshold -> O(1) fast path, 0 scan, even on raw bytes.
        let small = with alloc = alloc {
            let mut small = guard(String::with_capacity(MEGA_FILE_THRESHOLD_BYTES - 1), alloc);
            while small.len() + 24 < MEGA_FILE_THRESHOLD_BYTES {
                small.push_str("pub fn f() -> u32 { 1 }\n");
            }
            small
        };
        assert!(small.len() < MEGA_FILE_THRESHOLD_BYTES);

        let small_len_u32 = u32::try_from(small.len()).map_err(|_| "fixture exceeds u32")?;
        let plan = with alloc = alloc { split_bytes_chunks(small.as_bytes()) };
        let plan = plan.map_err(|_| "small file split failed")?;
        assert!(plan.is_fast_path());
        assert_eq!(plan.bytes_scanned, 0);
        assert_eq!(plan.len(), 1);
        assert_eq!(plan.chunks(), &[Range::new(0, small_len_u32)]);
        Ok(())
    }

    /// Generates a valid `>= 192 KiB` mega-file packed with lexical traps (nested block comments,
    /// line comments with braces, raw strings containing fake items, escaped strings, char
    /// literals `'{'`/`'}'`, stacked outer `#[cfg(...)]` attributes, outer `///` and `/** */` doc
    /// comments, structs, enums, traits, impls, consts, and fns).
    fn build_synthetic_mega_file<'a>(
        min_bytes: usize,
    ) -> Result<Guarded<'a, String>, core::fmt::Error> using alloc: Alloc<'a> {
        let mut src = guard(String::with_capacity(min_bytes + 4096), alloc);
        src.push_str("//! Module inner doc comment stays in chunk 0.\n");
        src.push_str("#![doc = \"synthetic 192 KiB mega-file\"]\n\n");

        let mut idx: u32 = 0;
        while src.len() < min_bytes {
            use core::fmt::Write as _;
            writeln!(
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
            )?;
            idx += 1;
        }
        Ok(src)
    }

    #[test]
    fn mega_file_192kib_splits_and_matches_whole_file_outline_exact() -> Result<(), std::string::String> {
        let alloc = heap().alloc();
        let mega = with alloc = alloc {
            build_synthetic_mega_file(192 * 1024).map_err(|err| std::format!("fixture: {err}"))?
        };
        assert!(mega.len() >= 192 * 1024);

        let plan = with alloc = alloc { split_source_chunks(&mega) };
        let plan = plan.map_err(|_| "192 KiB mega-file split failed")?;
        assert!(!plan.is_fast_path());
        assert_eq!(plan.bytes_scanned, mega.len());
        assert!(
            plan.len() >= 3,
            "192 KiB mega-file must split into >= 3 chunks, got {}",
            plan.len()
        );

        // Verify exact contiguous partition covering 0..mega.len() on char boundaries.
        let mut cursor: u32 = 0;
        let mega_len_u32 = u32::try_from(mega.len()).map_err(|_| "fixture exceeds u32")?;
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
        let mut chunk_outlines = with alloc = alloc {
            guard(Vec::<(u32, Outline<'_>)>::with_capacity(plan.len()), alloc)
        };
        for &range in plan.chunks() {
            let chunk_text = &mega[range.to_usize()];
            let part_outline = outline_item(chunk_text, Edition::E2024, alloc);
            assert!(
                part_outline.errors().is_empty(),
                "chunk {}..{} produced syntax errors (split mid-item or orphaned attr)",
                range.start,
                range.end
            );
            with alloc = alloc { chunk_outlines.push((range.start, part_outline)); }
        }

        let merged = with alloc = alloc {
            Assembled::new(chunk_outlines.iter().map(|(base, out)| (*base, out))).to_outline()
        };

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
            .map_err(|err| std::format!("whole FileItems record: {err:?}"))?;
        let merged_record = merged
            .to_file_items(&mega, file_id, alloc)
            .map_err(|err| std::format!("merged FileItems record: {err:?}"))?;
        assert_eq!(
            whole_record.as_slice(),
            merged_record.as_slice(),
            "chunked+assembled FileItems bytes must be byte-for-byte identical to whole-file"
        );

        Ok(())
    }

    #[test]
    fn mega_file_single_giant_item_never_splits_mid_item() -> Result<(), std::string::String> {
        let alloc = heap().alloc();
        let src = with alloc = alloc {
            let mut src = guard(String::with_capacity(96 * 1024), alloc);
            src.push_str("pub fn giant_single_fn() -> u64 {\n    let mut acc: u64 = 0;\n");
            while src.len() < 80 * 1024 {
                src.push_str("    acc = acc.wrapping_add(1); /* { } */ let _ = \"fn fake() {}\";\n");
            }
            src.push_str("    acc\n}\n");
            src
        };
        let plan = with alloc = alloc { split_source_chunks(&src) };
        let plan = plan.map_err(|_| "single giant item split failed")?;
        assert!(!plan.is_fast_path());
        assert_eq!(plan.len(), 1, "single top-level item must never be split mid-item");
        let len_u32 = u32::try_from(src.len()).map_err(|_| "fixture exceeds u32")?;
        assert_eq!(plan.chunks(), &[Range::new(0, len_u32)]);
        Ok(())
    }

    #[test]
    fn rejects_zero_target_chunk_bytes_and_invalid_utf8_on_mega_file() {
        let alloc = heap().alloc();

        let bad_cfg = SplitConfig { threshold_bytes: 16, target_chunk_bytes: 0 };
        let res = with alloc = alloc { split_source_chunks_with("fn a() {}", bad_cfg) };
        match res {
            Ok(_) => {
                panic!("zero target_chunk_bytes must be rejected");
            }
            Err(ChunkSplitError::ZeroTargetChunkBytes) => {}
            Err(_) => panic!("expected ZeroTargetChunkBytes"),
        }

        let bad_bytes = with alloc = alloc {
            let mut bad_bytes = guard(Vec::<u8>::with_capacity(MEGA_FILE_THRESHOLD_BYTES + 16), alloc);
            bad_bytes.resize(MEGA_FILE_THRESHOLD_BYTES, b' ');
            bad_bytes.push(0xFF);
            bad_bytes.push(0xFE);
            bad_bytes
        };
        let utf8_res = with alloc = alloc { split_bytes_chunks(&bad_bytes) };
        match utf8_res {
            Ok(_) => {
                panic!("invalid UTF-8 on mega-file must be rejected");
            }
            Err(ChunkSplitError::InvalidUtf8 { valid_up_to }) => {
                assert_eq!(valid_up_to, MEGA_FILE_THRESHOLD_BYTES);
            }
            Err(_) => panic!("expected InvalidUtf8"),
        }
    }
}
