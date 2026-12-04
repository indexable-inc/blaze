//! Pure `#![no_std]` PDF metadata, page count, and content-stream text extractor.
//!
//! Uses `blaze-deflate` for RFC 1950 `/FlateDecode` stream decompression under explicit
//! [`PdfLimits`] bomb and output caps. Never panics on malformed or truncated inputs.

use blaze_deflate::{Limits as DeflateLimits, MAX_RATIO, unzlib_prefix};
use blaze_int::Int;
use blaze_memchr::{memchr, memmem};
use blaze_own::{SharedAlloc, String as OwnString, Vec as OwnVec};

/// Maximum metadata field length in bytes.
const MAX_META_BYTES: usize = 4_096;

/// Maximum dictionary lookback window before a `stream` keyword.
const STREAM_DICT_LOOKBACK: usize = 2_048;

/// Maximum `/Type /Page` occurrences counted to keep pathological inputs bounded.
const MAX_PAGE_COUNT: u32 = 100_000;

/// Maximum PDF content tokens processed per stream.
const MAX_TOKENS_PER_STREAM: usize = 200_000;

/// Maximum warnings recorded per PDF document.
const MAX_WARNINGS: usize = 32;

/// Explicit bounds for PDF extraction (rule 18).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PdfLimits {
    /// Maximum extracted plain-text output bytes across the whole document.
    pub max_output_bytes: usize,
    /// Maximum number of `stream..endstream` blocks inspected.
    pub max_streams: usize,
    /// Maximum decompressed bytes per single `/FlateDecode` stream.
    pub max_stream_decoded_bytes: usize,
    /// Maximum DEFLATE expansion ratio (bomb guard passed to `blaze-deflate`).
    pub max_ratio: u64,
}

impl PdfLimits {
    /// Construct explicit PDF extraction limits.
    #[must_use]
    pub const fn new(
        max_output_bytes: usize,
        max_streams: usize,
        max_stream_decoded_bytes: usize,
        max_ratio: u64,
    ) -> Self {
        Self { max_output_bytes, max_streams, max_stream_decoded_bytes, max_ratio }
    }

    /// Standard search-indexing limits (512 KiB text, 256 streams, 1 MiB/stream).
    #[must_use]
    pub const fn standard() -> Self {
        Self {
            max_output_bytes: 512 * 1024,
            max_streams: 256,
            max_stream_decoded_bytes: 1024 * 1024,
            max_ratio: MAX_RATIO,
        }
    }
}

/// Non-fatal conditions encountered during PDF extraction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PdfWarning {
    /// Input does not contain a `%PDF-` header within the first 1024 bytes.
    NotAPdf,
    /// `max_streams` cap was reached before all streams were scanned.
    StreamLimitReached,
    /// `max_output_bytes` cap was reached; text output was truncated.
    OutputTruncated,
    /// A `/FlateDecode` stream failed RFC 1950 decompression or hit deflate limits.
    DeflateError,
    /// A `stream` lacked a matching `endstream` or had invalid framing.
    MalformedStream,
    /// Allocator refused a buffer allocation.
    AllocationFailed,
}

/// Extracted metadata, page count, and plain text from a PDF byte buffer.
#[derive(Clone, Debug)]
pub struct PdfDoc<'a> {
    pub title: Option<OwnString<SharedAlloc<'a>>>,
    pub author: Option<OwnString<SharedAlloc<'a>>>,
    pub subject: Option<OwnString<SharedAlloc<'a>>>,
    pub keywords: Option<OwnString<SharedAlloc<'a>>>,
    pub page_count: u32,
    pub text: OwnString<SharedAlloc<'a>>,
    pub warnings: OwnVec<PdfWarning, SharedAlloc<'a>>,
}

/// Extract metadata, page count, and readable text from a PDF byte slice.
pub fn extract_pdf<'a>(data: &[u8], limits: PdfLimits, alloc: SharedAlloc<'a>) -> PdfDoc<'a> {
    let mut doc = PdfDoc {
        title: None,
        author: None,
        subject: None,
        keywords: None,
        page_count: 0,
        text: OwnString::new_in(alloc),
        warnings: OwnVec::new_in(alloc),
    };

    let header_window = data.get(..1024).unwrap_or(data);
    if memmem::find(header_window, b"%PDF-").is_none() {
        push_warning(&mut doc.warnings, PdfWarning::NotAPdf);
        return doc;
    }

    doc.title = extract_info_field(data, b"/Title", alloc);
    doc.author = extract_info_field(data, b"/Author", alloc);
    doc.subject = extract_info_field(data, b"/Subject", alloc);
    doc.keywords = extract_info_field(data, b"/Keywords", alloc);
    doc.page_count = count_pages(data);

    if limits.max_output_bytes == 0 || limits.max_streams == 0 {
        return doc;
    }

    extract_all_streams(data, limits, alloc, &mut doc);
    doc
}

fn push_warning(warnings: &mut OwnVec<PdfWarning, SharedAlloc<'_>>, w: PdfWarning) {
    if warnings.len() < MAX_WARNINGS {
        let _ = warnings.try_push(w);
    }
}

fn push_warning_once(warnings: &mut OwnVec<PdfWarning, SharedAlloc<'_>>, w: PdfWarning) {
    if !warnings.iter().any(|&existing| existing == w) {
        push_warning(warnings, w);
    }
}

fn is_pdf_whitespace(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\r' | b'\n' | 0x0C | 0x00)
}

fn is_pdf_delimiter(b: u8) -> bool {
    matches!(b, b'(' | b')' | b'<' | b'>' | b'[' | b']' | b'{' | b'}' | b'/' | b'%')
}

fn is_pdf_regular(b: u8) -> bool {
    !is_pdf_whitespace(b) && !is_pdf_delimiter(b)
}

fn skip_pdf_ws(mut rest: &[u8]) -> &[u8] {
    while let Some((&b, tail)) = rest.split_first() {
        if is_pdf_whitespace(b) {
            rest = tail;
        } else {
            break;
        }
    }
    rest
}

// ============================================================================
// Metadata & page counting
// ============================================================================

fn extract_info_field<'a>(
    data: &[u8],
    key: &[u8],
    alloc: SharedAlloc<'a>,
) -> Option<OwnString<SharedAlloc<'a>>> {
    for pos in memmem::find_iter(data, key).take(64) {
        let after_key = data.get(pos.saturating_add(key.len())..)?;
        let Some((&next_b, _)) = after_key.split_first() else {
            continue;
        };
        // Ensure exact PDF name match (not `/TitleFoo`).
        if is_pdf_regular(next_b) {
            continue;
        }
        let val_start = skip_pdf_ws(after_key);
        let mut raw = OwnVec::new_in(alloc);
        let parsed = match val_start.first() {
            Some(&b'(') => parse_literal_string(val_start, &mut raw, MAX_META_BYTES).is_some(),
            Some(&b'<') if !val_start.starts_with(b"<<") => {
                parse_hex_string(val_start, &mut raw, MAX_META_BYTES).is_some()
            }
            _ => false,
        };
        if parsed && !raw.is_empty() {
            let mut out = OwnString::new_in(alloc);
            decode_pdf_bytes_into(raw.as_slice(), &mut out, MAX_META_BYTES);
            if !out.is_empty() {
                return Some(out);
            }
        }
    }
    None
}

fn count_pages(data: &[u8]) -> u32 {
    let mut count: u32 = 0;
    for pos in memmem::find_iter(data, b"/Type") {
        if count >= MAX_PAGE_COUNT {
            break;
        }
        let Some(after) = data.get(pos.saturating_add(5)..) else {
            break;
        };
        if let Some(&b) = after.first()
            && is_pdf_regular(b)
        {
            continue;
        }
        let trimmed = skip_pdf_ws(after);
        if let Some(after_page) = trimmed.strip_prefix(b"/Page") {
            let is_exact_page = match after_page.first() {
                None => true,
                Some(&b) => !is_pdf_regular(b),
            };
            if is_exact_page {
                count = count.saturating_add(1);
            }
        }
    }
    count
}

// ============================================================================
// Stream scanning & /FlateDecode inflation
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq)]
enum StreamKind {
    Uncompressed,
    FlateDecode,
    Skip,
}

fn classify_stream_dict(dict_window: &[u8]) -> StreamKind {
    // Locate the enclosing `<< ... >>` dictionary immediately preceding `stream` using balanced
    // delimiter depth so nested dictionaries (e.g. `/DecodeParms << /Predictor 1 >>`) do not
    // truncate `/Filter /FlateDecode`.
    let dict = match find_enclosing_dict_start(dict_window) {
        Some(pos) => dict_window.get(pos..).unwrap_or(dict_window),
        None => dict_window,
    };

    // Skip obvious binary image/font payloads.
    if contains_name(dict, b"/Image")
        || contains_name(dict, b"/DCTDecode")
        || contains_name(dict, b"/JPXDecode")
        || contains_name(dict, b"/JBIG2Decode")
        || contains_name(dict, b"/CCITTFaxDecode")
    {
        return StreamKind::Skip;
    }

    if contains_name(dict, b"/FlateDecode") || contains_name(dict, b"/Fl") {
        return StreamKind::FlateDecode;
    }

    // If another unsupported filter is named, skip rather than dumping raw binary.
    if contains_name(dict, b"/Filter") {
        return StreamKind::Skip;
    }

    StreamKind::Uncompressed
}

fn contains_name(haystack: &[u8], name: &[u8]) -> bool {
    for pos in memmem::find_iter(haystack, name) {
        let end = pos.saturating_add(name.len());
        match haystack.get(end) {
            None => return true,
            Some(&b) if !is_pdf_regular(b) => return true,
            _ => {}
        }
    }
    false
}

fn find_enclosing_dict_start(haystack: &[u8]) -> Option<usize> {
    if haystack.len() < 2 {
        return None;
    }
    let mut depth: i32 = 0;
    let mut seen_close = false;
    let mut i = haystack.len() - 1;
    while i >= 1 {
        let pair = [haystack[i - 1], haystack[i]];
        if pair == *b">>" {
            depth += 1;
            seen_close = true;
            if i >= 2 {
                i -= 2;
                continue;
            }
            break;
        }
        if pair == *b"<<" {
            if seen_close {
                depth -= 1;
                if depth <= 0 {
                    return Some(i - 1);
                }
            } else {
                return Some(i - 1);
            }
            if i >= 2 {
                i -= 2;
                continue;
            }
            break;
        }
        i -= 1;
    }
    rfind_bytes(haystack, b"<<")
}

fn rfind_bytes(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    let mut last = None;
    for pos in memmem::find_iter(haystack, needle) {
        last = Some(pos);
    }
    last
}

fn extract_all_streams<'a>(
    data: &[u8],
    limits: PdfLimits,
    alloc: SharedAlloc<'a>,
    doc: &mut PdfDoc<'a>,
) {
    let mut cursor: usize = 0;
    let mut streams_seen: usize = 0;
    let mut inflated = OwnVec::new_in(alloc);

    while cursor < data.len() {
        let Some(slice) = data.get(cursor..) else {
            break;
        };
        let Some(rel) = memmem::find(slice, b"stream") else {
            break;
        };
        let abs = cursor.saturating_add(rel);

        // Verify `stream` is not `endstream` or part of another identifier.
        let preceded_ok = match abs.checked_sub(1).and_then(|p| data.get(p)) {
            None => true,
            Some(&b) => is_pdf_whitespace(b) || b == b'>',
        };
        let after_kw = abs.saturating_add(6);
        let after_slice = data.get(after_kw..).unwrap_or(b"");

        // PDF 1.7 §7.3.8.1: `stream` must be followed by CRLF or LF (some producers emit CR).
        let payload_start = if after_slice.starts_with(b"\r\n") {
            after_kw.saturating_add(2)
        } else if after_slice.starts_with(b"\n") || after_slice.starts_with(b"\r") {
            after_kw.saturating_add(1)
        } else {
            cursor = after_kw;
            continue;
        };

        if !preceded_ok {
            cursor = after_kw;
            continue;
        }

        let Some(after_payload) = data.get(payload_start..) else {
            push_warning(&mut doc.warnings, PdfWarning::MalformedStream);
            break;
        };
        let Some(end_rel) = memmem::find(after_payload, b"endstream") else {
            push_warning(&mut doc.warnings, PdfWarning::MalformedStream);
            break;
        };

        // Advance cursor past `endstream` before any continue/break.
        cursor = payload_start.saturating_add(end_rel).saturating_add(9);

        let raw_stream = after_payload.get(..end_rel).unwrap_or(b"");
        let raw_stream = raw_stream
            .strip_suffix(b"\r\n")
            .or_else(|| raw_stream.strip_suffix(b"\n"))
            .or_else(|| raw_stream.strip_suffix(b"\r"))
            .unwrap_or(raw_stream);

        let dict_start = abs.saturating_sub(STREAM_DICT_LOOKBACK);
        let dict_window = data.get(dict_start..abs).unwrap_or(b"");
        let kind = classify_stream_dict(dict_window);
        if kind == StreamKind::Skip {
            continue;
        }

        if streams_seen >= limits.max_streams {
            push_warning_once(&mut doc.warnings, PdfWarning::StreamLimitReached);
            break;
        }
        streams_seen += 1;

        if doc.text.len() >= limits.max_output_bytes {
            push_warning_once(&mut doc.warnings, PdfWarning::OutputTruncated);
            break;
        }

        match kind {
            StreamKind::Uncompressed => {
                let capped = raw_stream
                    .get(..limits.max_stream_decoded_bytes)
                    .unwrap_or(raw_stream);
                extract_text_from_content_stream(
                    capped,
                    limits.max_output_bytes,
                    alloc,
                    &mut doc.text,
                    &mut doc.warnings,
                );
            }
            StreamKind::FlateDecode => {
                inflated.clear();
                let trimmed_input = skip_leading_newlines(raw_stream);
                let deflate_limits = DeflateLimits {
                    most_out: limits.max_stream_decoded_bytes.widen_to::<u64>(),
                    most_ratio: limits.max_ratio,
                    most_header: 0,
                };
                match unzlib_prefix(trimmed_input, deflate_limits, alloc, &mut inflated) {
                    Ok(_) => {
                        extract_text_from_content_stream(
                            inflated.as_slice(),
                            limits.max_output_bytes,
                            alloc,
                            &mut doc.text,
                            &mut doc.warnings,
                        );
                    }
                    Err(_) => {
                        push_warning(&mut doc.warnings, PdfWarning::DeflateError);
                    }
                }
            }
            StreamKind::Skip => {}
        }
    }
}

fn skip_leading_newlines(mut slice: &[u8]) -> &[u8] {
    // Only strip stray leading CR/LF if the first byte is not a valid zlib CMF (0x78 / low nibble 8).
    while let Some((&b, tail)) = slice.split_first() {
        if b == b'\r' || b == b'\n' {
            slice = tail;
        } else {
            break;
        }
    }
    slice
}

// ============================================================================
// Content-stream text operator parser (BT..ET, Tj, TJ, ', ")
// ============================================================================

fn extract_text_from_content_stream<'a>(
    stream: &[u8],
    max_output_bytes: usize,
    alloc: SharedAlloc<'a>,
    out: &mut OwnString<SharedAlloc<'a>>,
    warnings: &mut OwnVec<PdfWarning, SharedAlloc<'a>>,
) {
    let mut rest = stream;
    let mut in_text = false;
    let mut block_wrote = false;
    let mut pending_str = OwnVec::<u8, SharedAlloc<'a>>::new_in(alloc);
    let mut has_pending_str = false;
    let mut pending_array = OwnString::new_in(alloc);
    let mut has_pending_array = false;
    let mut prev_num: Option<i64> = None;
    let mut last_num: Option<i64> = None;
    let mut tokens: usize = 0;

    while !rest.is_empty() && tokens < MAX_TOKENS_PER_STREAM {
        if out.len() >= max_output_bytes {
            push_warning_once(warnings, PdfWarning::OutputTruncated);
            break;
        }

        rest = skip_pdf_ws(rest);
        let Some((&b, tail)) = rest.split_first() else {
            break;
        };
        tokens += 1;

        match b {
            b'%' => {
                // Comment to end of line.
                rest = match memchr(b'\n', tail) {
                    Some(pos) => tail.get(pos.saturating_add(1)..).unwrap_or(b""),
                    None => b"",
                };
            }
            b'(' => {
                pending_str.clear();
                let cap = max_output_bytes.saturating_sub(out.len()).min(65_536);
                match parse_literal_string(rest, &mut pending_str, cap) {
                    Some(next) => {
                        rest = next;
                        has_pending_str = true;
                    }
                    None => break,
                }
            }
            b'<' => {
                if let Some(after_dict) = rest.strip_prefix(b"<<") {
                    rest = after_dict;
                } else {
                    pending_str.clear();
                    let cap = max_output_bytes.saturating_sub(out.len()).min(65_536);
                    match parse_hex_string(rest, &mut pending_str, cap) {
                        Some(next) => {
                            rest = next;
                            has_pending_str = true;
                        }
                        None => break,
                    }
                }
            }
            b'>' => {
                rest = rest.strip_prefix(b">>").unwrap_or(tail);
            }
            b'[' => {
                pending_array.clear();
                let cap = max_output_bytes.saturating_sub(out.len()).min(65_536);
                match parse_tj_array(tail, &mut pending_array, cap, alloc) {
                    Some(next) => {
                        rest = next;
                        has_pending_array = !pending_array.is_empty();
                    }
                    None => break,
                }
            }
            b']' | b'{' | b'}' | b')' => {
                rest = tail;
            }
            b'/' => {
                // PDF name object: skip until whitespace or delimiter.
                let name_len = tail.iter().take_while(|&&ch| is_pdf_regular(ch)).count();
                rest = tail.get(name_len..).unwrap_or(b"");
            }
            b'\'' => {
                rest = tail;
                if in_text && has_pending_str {
                    append_separator(out, '\n', max_output_bytes);
                    append_decoded(pending_str.as_slice(), out, max_output_bytes, warnings);
                    block_wrote = true;
                    has_pending_str = false;
                }
            }
            b'"' => {
                rest = tail;
                if in_text && has_pending_str {
                    append_separator(out, '\n', max_output_bytes);
                    append_decoded(pending_str.as_slice(), out, max_output_bytes, warnings);
                    block_wrote = true;
                    has_pending_str = false;
                }
            }
            _ => {
                // Regular token: number or operator.
                let tok_len = rest.iter().take_while(|&&ch| is_pdf_regular(ch)).count();
                let (tok, after) = rest.split_at_checked(tok_len).unwrap_or((rest, b""));
                rest = after;

                if let Some(num) = parse_pdf_number_int(tok) {
                    prev_num = last_num;
                    last_num = Some(num);
                    continue;
                }

                match tok {
                    b"BT" => {
                        in_text = true;
                        block_wrote = false;
                        has_pending_str = false;
                        has_pending_array = false;
                    }
                    b"ET" => {
                        if in_text && block_wrote {
                            append_separator(out, '\n', max_output_bytes);
                        }
                        in_text = false;
                        block_wrote = false;
                        has_pending_str = false;
                        has_pending_array = false;
                    }
                    b"Tj" if in_text && has_pending_str => {
                        append_decoded(pending_str.as_slice(), out, max_output_bytes, warnings);
                        block_wrote = true;
                        has_pending_str = false;
                    }
                    b"TJ" if in_text && has_pending_array => {
                        append_str_bounded(
                            pending_array.as_str(),
                            out,
                            max_output_bytes,
                            warnings,
                        );
                        block_wrote = true;
                        has_pending_array = false;
                    }
                    b"T*" if in_text && block_wrote => {
                        append_separator(out, '\n', max_output_bytes);
                    }
                    b"Td" | b"TD" if in_text && block_wrote => {
                        let sep = match last_num {
                            Some(dy) if dy != 0 => '\n',
                            _ => ' ',
                        };
                        append_separator(out, sep, max_output_bytes);
                        let _ = prev_num;
                    }
                    _ => {
                        prev_num = None;
                        last_num = None;
                    }
                }
            }
        }
    }
}

/// Parse a PDF literal string `(...)` starting at `(`. Returns remaining slice after `)`.
fn parse_literal_string<'d>(
    input: &'d [u8],
    out: &mut OwnVec<u8, SharedAlloc<'_>>,
    max_bytes: usize,
) -> Option<&'d [u8]> {
    let mut rest = input.strip_prefix(b"(")?;
    let mut depth: u32 = 1;

    while let Some((&b, tail)) = rest.split_first() {
        match b {
            b'\\' => {
                let Some((&esc, after_esc)) = tail.split_first() else {
                    return Some(b"");
                };
                rest = after_esc;
                let decoded = match esc {
                    b'n' => Some(b'\n'),
                    b'r' => Some(b'\r'),
                    b't' => Some(b'\t'),
                    b'b' => Some(0x08),
                    b'f' => Some(0x0C),
                    b'(' => Some(b'('),
                    b')' => Some(b')'),
                    b'\\' => Some(b'\\'),
                    b'\r' => {
                        rest = rest.strip_prefix(b"\n").unwrap_or(rest);
                        None
                    }
                    b'\n' => None,
                    b'0'..=b'7' => {
                        let mut val: u16 = (esc - b'0').widen_to::<u16>();
                        for _ in 0..2 {
                            if let Some((&d, next_d)) = rest.split_first()
                                && matches!(d, b'0'..=b'7')
                            {
                                val = val * 8 + (d - b'0').widen_to::<u16>();
                                rest = next_d;
                            } else {
                                break;
                            }
                        }
                        Some((val & 0xFF).truncate_to::<u8>())
                    }
                    other => Some(other),
                };
                if let Some(byte) = decoded
                    && out.len() < max_bytes
                {
                    let _ = out.try_push(byte);
                }
            }
            b'(' => {
                depth = depth.saturating_add(1);
                if out.len() < max_bytes {
                    let _ = out.try_push(b'(');
                }
                rest = tail;
            }
            b')' => {
                depth = depth.saturating_sub(1);
                rest = tail;
                if depth == 0 {
                    return Some(rest);
                }
                if out.len() < max_bytes {
                    let _ = out.try_push(b')');
                }
            }
            other => {
                if out.len() < max_bytes {
                    let _ = out.try_push(other);
                }
                rest = tail;
            }
        }
    }
    Some(b"")
}

/// Parse a PDF hex string `<...>` starting at `<`. Returns remaining slice after `>`.
fn parse_hex_string<'d>(
    input: &'d [u8],
    out: &mut OwnVec<u8, SharedAlloc<'_>>,
    max_bytes: usize,
) -> Option<&'d [u8]> {
    let mut rest = input.strip_prefix(b"<")?;
    let mut high: Option<u8> = None;

    while let Some((&b, tail)) = rest.split_first() {
        rest = tail;
        if b == b'>' {
            if let Some(hi) = high
                && out.len() < max_bytes
            {
                let _ = out.try_push(hi << 4);
            }
            return Some(rest);
        }
        if is_pdf_whitespace(b) {
            continue;
        }
        let Some(nib) = hex_val(b) else {
            continue;
        };
        match high {
            None => high = Some(nib),
            Some(hi) => {
                if out.len() < max_bytes {
                    let _ = out.try_push((hi << 4) | nib);
                }
                high = None;
            }
        }
    }
    Some(b"")
}

/// Parse a PDF `TJ` array body starting right after `[` until `]`.
fn parse_tj_array<'d, 'a>(
    mut rest: &'d [u8],
    out: &mut OwnString<SharedAlloc<'a>>,
    max_bytes: usize,
    alloc: SharedAlloc<'a>,
) -> Option<&'d [u8]> {
    let mut raw = OwnVec::<u8, SharedAlloc<'a>>::new_in(alloc);
    let mut items: usize = 0;

    while !rest.is_empty() && items < 16_384 {
        rest = skip_pdf_ws(rest);
        let Some((&b, tail)) = rest.split_first() else {
            return Some(b"");
        };
        items += 1;
        match b {
            b']' => return Some(tail),
            b'(' => {
                raw.clear();
                let cap = max_bytes.saturating_sub(out.len());
                rest = parse_literal_string(rest, &mut raw, cap)?;
                decode_pdf_bytes_into(raw.as_slice(), out, max_bytes);
            }
            b'<' if !rest.starts_with(b"<<") => {
                raw.clear();
                let cap = max_bytes.saturating_sub(out.len());
                rest = parse_hex_string(rest, &mut raw, cap)?;
                decode_pdf_bytes_into(raw.as_slice(), out, max_bytes);
            }
            _ => {
                let len = rest.iter().take_while(|&&ch| is_pdf_regular(ch)).count();
                if len == 0 {
                    rest = tail;
                    continue;
                }
                let (tok, after) = rest.split_at_checked(len).unwrap_or((rest, b""));
                rest = after;
                if let Some(kern) = parse_pdf_number_int(tok)
                    && kern <= -120
                {
                    append_separator(out, ' ', max_bytes);
                }
            }
        }
    }
    Some(rest)
}

fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

/// Parse an integer or decimal PDF number (truncating fractional part) as `i64`.
fn parse_pdf_number_int(tok: &[u8]) -> Option<i64> {
    let (&first, _) = tok.split_first()?;
    let (neg, digits) = match first {
        b'-' => (true, tok.get(1..)?),
        b'+' => (false, tok.get(1..)?),
        _ => (false, tok),
    };
    if digits.is_empty() {
        return None;
    }
    let mut acc: i64 = 0;
    let mut saw_digit = false;
    let mut in_frac = false;
    for &b in digits {
        if b == b'.' {
            if in_frac {
                return None;
            }
            in_frac = true;
        } else if b.is_ascii_digit() {
            saw_digit = true;
            if !in_frac {
                acc = acc.saturating_mul(10).saturating_add((b - b'0').widen_to::<i64>());
            }
        } else {
            return None;
        }
    }
    if !saw_digit {
        return None;
    }
    Some(if neg { acc.saturating_neg() } else { acc })
}

fn decode_pdf_bytes_into(raw: &[u8], out: &mut OwnString<SharedAlloc<'_>>, max_bytes: usize) {
    // Handle UTF-16BE BOM (`FE FF`).
    if let Some(utf16_bytes) = raw.strip_prefix(&[0xFE, 0xFF]) {
        decode_utf16be_into(utf16_bytes, out, max_bytes);
        return;
    }
    // Fast path: already valid UTF-8.
    if let Ok(s) = core::str::from_utf8(raw) {
        for ch in s.chars() {
            if !push_clean_char(ch, out, max_bytes) {
                break;
            }
        }
        return;
    }
    // Otherwise interpret bytes as Latin-1 / PDFDocEncoding code points.
    for &b in raw {
        let ch = char::from(b);
        if !push_clean_char(ch, out, max_bytes) {
            break;
        }
    }
}

fn decode_utf16be_into(bytes: &[u8], out: &mut OwnString<SharedAlloc<'_>>, max_bytes: usize) {
    let mut chunks = bytes.chunks_exact(2);
    while let Some(pair) = chunks.next() {
        let Some(&[hi, lo]) = pair.first_chunk::<2>() else {
            break;
        };
        let unit = u16::from_be_bytes([hi, lo]);
        let ch = if (0xD800..=0xDBFF).contains(&unit) {
            // High surrogate: try pairing with low surrogate.
            if let Some(next_pair) = chunks.next()
                && let Some(&[lo_hi, lo_lo]) = next_pair.first_chunk::<2>()
            {
                let low = u16::from_be_bytes([lo_hi, lo_lo]);
                if (0xDC00..=0xDFFF).contains(&low) {
                    let cp = 0x1_0000
                        + (((unit - 0xD800).widen_to::<u32>()) << 10)
                        + (low - 0xDC00).widen_to::<u32>();
                    char::from_u32(cp).unwrap_or('\u{FFFD}')
                } else {
                    '\u{FFFD}'
                }
            } else {
                '\u{FFFD}'
            }
        } else {
            char::from_u32(unit.widen_to::<u32>()).unwrap_or('\u{FFFD}')
        };
        if !push_clean_char(ch, out, max_bytes) {
            break;
        }
    }
}

fn push_clean_char(ch: char, out: &mut OwnString<SharedAlloc<'_>>, max_bytes: usize) -> bool {
    let normalized = match ch {
        '\0' => return true,
        '\r' => '\n',
        c if c.is_control() && c != '\n' && c != '\t' => ' ',
        c => c,
    };
    let needed = normalized.len_utf8();
    if out.len().saturating_add(needed) > max_bytes {
        return false;
    }
    out.try_push(normalized).is_ok()
}

fn append_separator(out: &mut OwnString<SharedAlloc<'_>>, sep: char, max_bytes: usize) {
    if out.is_empty() {
        return;
    }
    if let Some(last) = out.as_str().chars().next_back()
        && (last == '\n' || (sep == ' ' && last.is_whitespace()))
    {
        return;
    }
    if out.len().saturating_add(sep.len_utf8()) <= max_bytes {
        let _ = out.try_push(sep);
    }
}

fn append_decoded(
    raw: &[u8],
    out: &mut OwnString<SharedAlloc<'_>>,
    max_bytes: usize,
    warnings: &mut OwnVec<PdfWarning, SharedAlloc<'_>>,
) {
    let before = out.len();
    decode_pdf_bytes_into(raw, out, max_bytes);
    if out.len() >= max_bytes && out.len() == before && !raw.is_empty() {
        push_warning_once(warnings, PdfWarning::OutputTruncated);
    }
}

fn append_str_bounded(
    text: &str,
    out: &mut OwnString<SharedAlloc<'_>>,
    max_bytes: usize,
    warnings: &mut OwnVec<PdfWarning, SharedAlloc<'_>>,
) {
    for ch in text.chars() {
        if out.len().saturating_add(ch.len_utf8()) > max_bytes {
            push_warning_once(warnings, PdfWarning::OutputTruncated);
            return;
        }
        if out.try_push(ch).is_err() {
            push_warning_once(warnings, PdfWarning::AllocationFailed);
            return;
        }
    }
}
