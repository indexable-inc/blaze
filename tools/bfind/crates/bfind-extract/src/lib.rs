//! `bfind-extract` — Pure `#![no_std]` sans-IO multimodal content & metadata extractor.
//!
//! Zero third-party dependencies, `#![forbid(unsafe_code)]`, explicit [`blaze_own::SharedAlloc`],
//! strictly bounded inputs/outputs (rule 18):
//!
//! - [`code`]: Single-pass lexical symbol extractor for Rust, JS/TS, Python, Go, C/C++, and Shell.
//! - [`pdf`]: Pure `#![no_std]` PDF metadata, page count, and text extractor with RFC 1950
//!   `/FlateDecode` decompression via `blaze-deflate`.
//! - [`media`]: ISO BMFF (MP4/MOV/M4V/M4A), EBML (WebM/MKV), PNG (`IHDR`/`tEXt`/`iTXt`/`zTXt`),
//!   JPEG (`SOF0`/`SOF2`/`COM`/XMP `APP1`), SRT/WebVTT subtitle parser, and 64-dim L2-normalized
//!   perceptual visual descriptor (`visual_descriptor_rgba`).

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate std;

use blaze_own::{SharedAlloc, String as OwnString};

pub mod code;
pub mod media;
pub mod pdf;

#[cfg(test)]
mod tests;

pub use code::{
    CodeExtractConfig, CodeLang, CodeSymbol, DEFAULT_MAX_CODE_BYTES, DEFAULT_MAX_SYMBOLS,
    SymbolKind, extract_code_symbols, extract_code_symbols_with_config,
};
pub use media::{
    Cue, ImageMetadata, MediaError, MediaMetadata, TextEntry, cosine_similarity,
    extract_image_metadata, extract_jpeg_metadata, extract_mp4_metadata, extract_png_metadata,
    extract_video_metadata, extract_webm_metadata, format_timestamp_ms, parse_subtitles,
    visual_descriptor_rgba,
};
pub use pdf::{PdfDoc, PdfLimits, PdfWarning, extract_pdf};

/// Decode complete big-endian units, replacing unpaired surrogates without losing the next unit.
fn utf16be(bytes: &[u8]) -> impl Iterator<Item = char> + '_ {
    let mut bytes = bytes.iter().copied();
    let units = core::iter::from_fn(move || Some(u16::from_be_bytes([bytes.next()?, bytes.next()?])));
    char::decode_utf16(units).map(|ch| ch.unwrap_or(char::REPLACEMENT_CHARACTER))
}

fn append_bounded(
    chars: impl Iterator<Item = char>,
    out: &mut OwnString<SharedAlloc<'_>>,
    max_bytes: usize,
) -> Result<(), blaze_own::AllocFailure> {
    for ch in chars.filter(|&ch| ch != '\0') {
        if out.len().saturating_add(ch.len_utf8()) > max_bytes {
            break;
        }
        out.try_push(ch)?;
    }
    Ok(())
}
