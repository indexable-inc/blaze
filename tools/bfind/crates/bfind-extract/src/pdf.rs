//! Pure `#![no_std]` PDF metadata, page count, and content-stream text extractor.
//!
//! Uses `blaze-deflate` for RFC 1950 `/FlateDecode` stream decompression under explicit
//! [`PdfLimits`] bomb and output caps. Never panics on malformed or truncated inputs.

use blaze_deflate::{Limits as DeflateLimits, MAX_RATIO, unzlib_prefix};
use blaze_int::Int;
use blaze_memchr::{memchr2, memmem};
use blaze_own::cap::BrandedVec;
use blaze_own::{BrandedAlloc, FixedVec, LinearGuard, SharedAlloc, String as OwnString, Vec as OwnVec};

/// Maximum metadata field length in bytes.
const MAX_META_BYTES: usize = 4_096;

// Independent ceilings even when callers pass usize::MAX for every limit.
const MAX_INPUT_BYTES: usize = 64 * 1024 * 1024;
const MAX_OUTPUT_BYTES: usize = 8 * 1024 * 1024;
const MAX_NESTING: usize = 64;

/// Maximum dictionary lookback window before a `stream` keyword.
const STREAM_DICT_LOOKBACK: usize = 2_048;

/// Maximum `/Type /Page` occurrences counted to keep pathological inputs bounded.
const MAX_PAGE_COUNT: u32 = 100_000;

/// Maximum PDF content tokens processed per stream.
const MAX_TOKENS_PER_STREAM: usize = 200_000;

/// Maximum warnings recorded per PDF document.
const MAX_WARNINGS: usize = 32;

/// Explicit bounds for PDF extraction. Hard ceilings are 64 MiB input,
/// 8 MiB text and the standard stream count, decoded size and ratio.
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
    /// Input exceeds the document scan budget.
    InputLimitReached,
    /// Decoded stream bytes or content tokens reached the processing limit.
    ContentLimitReached,
    /// `max_streams` cap was reached before all streams were scanned.
    StreamLimitReached,
    /// `max_output_bytes` cap was reached; text output was truncated.
    OutputTruncated,
    /// A `/FlateDecode` stream failed RFC 1950 decompression or hit deflate limits.
    DeflateError,
    /// A `stream` lacked a matching `endstream` or had invalid framing.
    MalformedStream,
    /// Buffered text was not valid UTF-8.
    InvalidText(core::str::Utf8Error),
    /// Allocator refused a buffer allocation.
    AllocationFailed(blaze_own::AllocFailure),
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
    /// Stored inline so even the first allocation failure can be reported.
    pub warnings: FixedVec<PdfWarning, MAX_WARNINGS>,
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
        warnings: FixedVec::new(),
    };

    let header_window = data.get(..1024).unwrap_or(data);
    if memmem::find(header_window, b"%PDF-").is_none() {
        push_warning(&mut doc.warnings, PdfWarning::NotAPdf);
        return doc;
    }
    if data.len() > MAX_INPUT_BYTES {
        push_warning(&mut doc.warnings, PdfWarning::InputLimitReached);
        return doc;
    }
    let ceiling = PdfLimits::standard();
    let limits = PdfLimits::new(
        limits.max_output_bytes.min(MAX_OUTPUT_BYTES),
        limits.max_streams.min(ceiling.max_streams),
        limits.max_stream_decoded_bytes.min(ceiling.max_stream_decoded_bytes),
        limits.max_ratio.min(ceiling.max_ratio),
    );

    BrandedAlloc::scope(alloc, |cx| {
        doc.title = extract_info_field(data, b"/Title", cx, &mut doc.warnings);
        doc.author = extract_info_field(data, b"/Author", cx, &mut doc.warnings);
        doc.subject = extract_info_field(data, b"/Subject", cx, &mut doc.warnings);
        doc.keywords = extract_info_field(data, b"/Keywords", cx, &mut doc.warnings);
        doc.page_count = count_pages(data);

        if limits.max_output_bytes > 0 && limits.max_streams > 0 {
            extract_all_streams(data, limits, cx, &mut doc);
        }
    });
    doc
}

fn push_warning(warnings: &mut FixedVec<PdfWarning, MAX_WARNINGS>, w: PdfWarning) {
    // The only refusal is the document cap. Keep the first MAX_WARNINGS in order.
    let _ = warnings.try_push(w);
}

fn push_warning_once(warnings: &mut FixedVec<PdfWarning, MAX_WARNINGS>, w: PdfWarning) {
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

// Outside strings a comment is whitespace, including between a key and its value.
fn skip_pdf_trivia(mut rest: &[u8]) -> &[u8] {
    rest = skip_pdf_ws(rest);
    while let Some(comment) = rest.strip_prefix(b"%") {
        let Some(end) = memchr2(b'\r', b'\n', comment) else {
            return b"";
        };
        rest = skip_pdf_ws(comment.get(end..).unwrap_or(b""));
    }
    rest
}

// ============================================================================
// Metadata & page counting
// ============================================================================

fn extract_info_field<'id, 'a>(
    data: &[u8],
    key: &[u8],
    cx: &BrandedAlloc<'id, SharedAlloc<'a>>,
    warnings: &mut FixedVec<PdfWarning, MAX_WARNINGS>,
) -> Option<OwnString<SharedAlloc<'a>>> {
    let mut raw = LinearGuard::new(BrandedVec::new(), |v| v.free(cx));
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
        raw.clear();
        let parsed = match val_start.first() {
            Some(&b'(') => parse_literal_string(val_start, cx, &mut raw, MAX_META_BYTES),
            Some(&b'<') if !val_start.starts_with(b"<<") => {
                parse_hex_string(val_start, cx, &mut raw, MAX_META_BYTES)
            }
            Some(_) | None => continue,
        };
        if let Err(warning) = parsed {
            push_warning_once(warnings, warning);
            return None;
        }
        if !raw.is_empty() {
            let mut out = OwnString::new_in(*cx.alloc());
            if let Err(warning) = decode_pdf_bytes_into(raw.as_slice(), &mut out, MAX_META_BYTES) {
                push_warning_once(warnings, warning);
                return None;
            }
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
        if matches!(after.first(), Some(&b) if is_pdf_regular(b)) {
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
    Malformed,
}

fn classify_stream_dict(dict_window: &[u8]) -> StreamKind {
    // Locate the enclosing `<< ... >>` dictionary immediately preceding `stream` using balanced
    // delimiter depth so nested dictionaries (e.g. `/DecodeParms << /Predictor 1 >>`) do not
    // truncate `/Filter /FlateDecode`.
    let dict = match find_enclosing_dict_start(dict_window) {
        Some(pos) => dict_window.get(pos..).unwrap_or(dict_window),
        None => return StreamKind::Malformed,
    };

    // Never follow object references or xref offsets. A numeric /Length is
    // advisory only, never used to advance the cursor or size an allocation.
    for pos in memmem::find_iter(dict, b"/Length") {
        let Some(after) = dict.get(pos.saturating_add(b"/Length".len())..) else {
            return StreamKind::Malformed;
        };
        if after.first().is_some_and(|&b| is_pdf_regular(b)) {
            continue;
        }
        let value = skip_pdf_trivia(after);
        let len = value.iter().take_while(|&&b| is_pdf_regular(b)).count();
        let Some(token) = value.get(..len) else {
            return StreamKind::Malformed;
        };
        let Ok(number) = core::str::from_utf8(token) else {
            return StreamKind::Malformed;
        };
        if !matches!(number.parse::<usize>(), Ok(n) if n <= MAX_INPUT_BYTES) {
            return StreamKind::Malformed;
        }
    }

    if contains_name(dict, b"/XRef")
        || contains_name(dict, b"/ObjStm")
        || contains_name(dict, b"/Image")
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
            Some(_) => {}
        }
    }
    false
}

fn find_enclosing_dict_start(haystack: &[u8]) -> Option<usize> {
    let mut rest = haystack;
    let mut depth = 0usize;
    while let Some((_, before_last)) = rest.split_last() {
        if let Some(before) = rest.strip_suffix(b">>") {
            if depth >= MAX_NESTING {
                return None;
            }
            depth += 1;
            rest = before;
        } else if let Some(before) = rest.strip_suffix(b"<<") {
            depth = depth.checked_sub(1)?;
            if depth == 0 {
                return Some(before.len());
            }
            rest = before;
        } else {
            rest = before_last;
        }
    }
    None
}

fn extract_all_streams<'id, 'a>(
    data: &[u8],
    limits: PdfLimits,
    cx: &BrandedAlloc<'id, SharedAlloc<'a>>,
    doc: &mut PdfDoc<'a>,
) {
    let mut cursor: usize = 0;
    let mut streams_seen: usize = 0;
    // blaze_deflate::unzlib_prefix takes a stored-allocator output vector.
    let alloc = *cx.alloc();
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

        // Charge framing and classification even for skipped binary streams.
        if streams_seen >= limits.max_streams {
            push_warning_once(&mut doc.warnings, PdfWarning::StreamLimitReached);
            break;
        }
        streams_seen += 1;

        let Some(after_payload) = data.get(payload_start..) else {
            push_warning(&mut doc.warnings, PdfWarning::MalformedStream);
            break;
        };
        let Some(end_rel) = memmem::find_iter(after_payload, b"endstream").find(|&pos| {
            let before = pos.checked_sub(1).and_then(|i| after_payload.get(i));
            let after = after_payload.get(pos.saturating_add(b"endstream".len()));
            before.is_none_or(|&b| matches!(b, b'\r' | b'\n'))
                && after.is_none_or(|&b| !is_pdf_regular(b))
        }) else {
            push_warning(&mut doc.warnings, PdfWarning::MalformedStream);
            break;
        };

        // Advance cursor past `endstream` before any continue/break.
        cursor = payload_start.saturating_add(end_rel).saturating_add(9);

        let framed = after_payload.get(..end_rel).unwrap_or(b"");

        let dict_start = abs.saturating_sub(STREAM_DICT_LOOKBACK);
        let dict_window = data.get(dict_start..abs).unwrap_or(b"");
        let kind = classify_stream_dict(dict_window);
        if doc.text.len() >= limits.max_output_bytes {
            push_warning_once(&mut doc.warnings, PdfWarning::OutputTruncated);
            break;
        }

        let content = match kind {
            StreamKind::Uncompressed => {
                let raw_stream = framed
                    .strip_suffix(b"\r\n")
                    .or_else(|| framed.strip_suffix(b"\n"))
                    .or_else(|| framed.strip_suffix(b"\r"))
                    .unwrap_or(framed);
                if raw_stream.len() > limits.max_stream_decoded_bytes {
                    push_warning_once(&mut doc.warnings, PdfWarning::ContentLimitReached);
                }
                raw_stream.get(..limits.max_stream_decoded_bytes).unwrap_or(raw_stream)
            }
            StreamKind::FlateDecode => {
                inflated.clear();
                // Let the decoder distinguish the checksum's last byte from CRLF.
                let trimmed_input = skip_leading_newlines(framed);
                let deflate_limits = DeflateLimits {
                    most_out: limits.max_stream_decoded_bytes.widen_to::<u64>(),
                    most_ratio: limits.max_ratio,
                    most_header: 0,
                };
                match unzlib_prefix(trimmed_input, deflate_limits, alloc, &mut inflated) {
                    Ok(consumed) => {
                        if !matches!(trimmed_input.get(consumed..), Some(b"" | b"\n" | b"\r" | b"\r\n")) {
                            push_warning_once(&mut doc.warnings, PdfWarning::DeflateError);
                            continue;
                        }
                        inflated.as_slice()
                    }
                    Err(error) => {
                        let warning = if let blaze_deflate::Why::Alloc(cause) = error.why {
                            PdfWarning::AllocationFailed(cause)
                        } else {
                            PdfWarning::DeflateError
                        };
                        push_warning_once(&mut doc.warnings, warning);
                        continue;
                    }
                }
            }
            StreamKind::Skip => continue,
            StreamKind::Malformed => {
                push_warning_once(&mut doc.warnings, PdfWarning::MalformedStream);
                continue;
            }
        };
        if let Err(warning) = extract_text_from_content_stream(
            content,
            limits.max_output_bytes,
            cx,
            &mut doc.text,
        ) {
            push_warning_once(&mut doc.warnings, warning);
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

fn extract_text_from_content_stream<'id, 'a>(
    stream: &[u8],
    max_output_bytes: usize,
    cx: &BrandedAlloc<'id, SharedAlloc<'a>>,
    out: &mut OwnString<SharedAlloc<'a>>,
) -> Result<(), PdfWarning> {
    let mut rest = stream;
    let mut in_text = false;
    let mut block_wrote = false;
    let scratch = || LinearGuard::new(BrandedVec::<u8>::new(), move |v| v.free(cx));
    let mut pending_str = scratch();
    let mut has_pending_str = false;
    let mut pending_array = scratch();
    let mut array_raw = scratch();
    let mut has_pending_array = false;
    let mut last_num: Option<i64> = None;
    let mut tokens: usize = 0;
    let mut dict_depth = 0usize;

    while !rest.is_empty() && tokens < MAX_TOKENS_PER_STREAM {
        if out.len() >= max_output_bytes {
            return Err(PdfWarning::OutputTruncated);
        }

        rest = skip_pdf_trivia(rest);
        let Some((&b, tail)) = rest.split_first() else {
            break;
        };
        tokens += 1;

        match b {
            b'(' => {
                pending_str.clear();
                let cap = max_output_bytes.saturating_sub(out.len()).min(65_536);
                rest = parse_literal_string(rest, cx, &mut pending_str, cap)?;
                has_pending_str = true;
            }
            b'<' => {
                if let Some(after_dict) = rest.strip_prefix(b"<<") {
                    if dict_depth >= MAX_NESTING {
                        return Err(PdfWarning::MalformedStream);
                    }
                    dict_depth += 1;
                    rest = after_dict;
                } else {
                    pending_str.clear();
                    let cap = max_output_bytes.saturating_sub(out.len()).min(65_536);
                    rest = parse_hex_string(rest, cx, &mut pending_str, cap)?;
                    has_pending_str = true;
                }
            }
            b'>' => {
                rest = rest.strip_prefix(b">>").ok_or(PdfWarning::MalformedStream)?;
                dict_depth = dict_depth.checked_sub(1).ok_or(PdfWarning::MalformedStream)?;
            }
            b'[' => {
                pending_array.clear();
                let cap = max_output_bytes.saturating_sub(out.len()).min(65_536);
                rest = parse_tj_array(tail, &mut pending_array, &mut array_raw, cap, cx)?;
                has_pending_array = !pending_array.is_empty();
            }
            b']' | b'{' | b'}' | b')' => {
                rest = tail;
            }
            b'/' => {
                // PDF name object: skip until whitespace or delimiter.
                let name_len = tail.iter().take_while(|&&ch| is_pdf_regular(ch)).count();
                rest = tail.get(name_len..).unwrap_or(b"");
            }
            b'\'' | b'"' => {
                rest = tail;
                if in_text && has_pending_str {
                    append_separator(out, '\n', max_output_bytes)?;
                    if out.len() >= max_output_bytes && !pending_str.is_empty() {
                        return Err(PdfWarning::OutputTruncated);
                    }
                    decode_pdf_bytes_into(pending_str.as_slice(), out, max_output_bytes)?;
                    block_wrote = true;
                    has_pending_str = false;
                }
            }
            _ => {
                // Regular token: number or operator.
                let tok_len = rest.iter().take_while(|&&ch| is_pdf_regular(ch)).count();
                if tok_len == 0 {
                    return Err(PdfWarning::MalformedStream);
                }
                let (tok, after) = rest.split_at_checked(tok_len).ok_or(PdfWarning::MalformedStream)?;
                rest = after;

                if let Some(num) = parse_pdf_number_int(tok) {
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
                            append_separator(out, '\n', max_output_bytes)?;
                        }
                        in_text = false;
                        block_wrote = false;
                        has_pending_str = false;
                        has_pending_array = false;
                    }
                    b"Tj" if in_text && has_pending_str => {
                        decode_pdf_bytes_into(pending_str.as_slice(), out, max_output_bytes)?;
                        block_wrote = true;
                        has_pending_str = false;
                    }
                    b"TJ" if in_text && has_pending_array => {
                        let text = core::str::from_utf8(pending_array.as_slice())
                            .map_err(PdfWarning::InvalidText)?;
                        if text.len() > max_output_bytes.saturating_sub(out.len()) {
                            crate::append_bounded(text.chars(), out, max_output_bytes)
                                .map_err(PdfWarning::AllocationFailed)?;
                            return Err(PdfWarning::OutputTruncated);
                        }
                        out.try_push_str(text).map_err(PdfWarning::AllocationFailed)?;
                        block_wrote = true;
                        has_pending_array = false;
                    }
                    b"T*" if in_text && block_wrote => {
                        append_separator(out, '\n', max_output_bytes)?;
                    }
                    b"Td" | b"TD" if in_text && block_wrote => {
                        let sep = match last_num {
                            Some(dy) if dy != 0 => '\n',
                            Some(_) | None => ' ',
                        };
                        append_separator(out, sep, max_output_bytes)?;
                    }
                    _ => {
                        last_num = None;
                    }
                }
            }
        }
    }
    if !skip_pdf_trivia(rest).is_empty() {
        return Err(PdfWarning::ContentLimitReached);
    }
    if dict_depth != 0 {
        return Err(PdfWarning::MalformedStream);
    }
    Ok(())
}

/// Parse a PDF literal string `(...)` starting at `(`. Returns remaining slice after `)`.
fn parse_literal_string<'d, 'id>(
    input: &'d [u8],
    cx: &BrandedAlloc<'id, SharedAlloc<'_>>,
    out: &mut BrandedVec<'id, u8>,
    max_bytes: usize,
) -> Result<&'d [u8], PdfWarning> {
    let mut rest = input.strip_prefix(b"(").ok_or(PdfWarning::MalformedStream)?;
    let mut depth: usize = 1;

    while let Some((&b, tail)) = rest.split_first() {
        match b {
            b'\\' => {
                let Some((&esc, after_esc)) = tail.split_first() else {
                    return Err(PdfWarning::MalformedStream);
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
                            let Some((&d, next_d)) = rest.split_first() else {
                                break;
                            };
                            if !matches!(d, b'0'..=b'7') {
                                break;
                            }
                            val = val * 8 + (d - b'0').widen_to::<u16>();
                            rest = next_d;
                        }
                        Some((val & 0xFF).truncate_to::<u8>())
                    }
                    other => Some(other),
                };
                if let Some(byte) = decoded.filter(|_| out.len() < max_bytes) {
                    out.try_push(cx, byte).map_err(|e| PdfWarning::AllocationFailed(e.why))?;
                }
            }
            b'(' => {
                if depth >= MAX_NESTING {
                    return Err(PdfWarning::MalformedStream);
                }
                depth += 1;
                if out.len() < max_bytes {
                    out.try_push(cx, b'(').map_err(|e| PdfWarning::AllocationFailed(e.why))?;
                }
                rest = tail;
            }
            b')' => {
                depth = depth.saturating_sub(1);
                rest = tail;
                if depth == 0 {
                    return Ok(rest);
                }
                if out.len() < max_bytes {
                    out.try_push(cx, b')').map_err(|e| PdfWarning::AllocationFailed(e.why))?;
                }
            }
            other => {
                if out.len() < max_bytes {
                    out.try_push(cx, other).map_err(|e| PdfWarning::AllocationFailed(e.why))?;
                }
                rest = tail;
            }
        }
    }
    Err(PdfWarning::MalformedStream)
}

/// Parse a PDF hex string `<...>` starting at `<`. Returns remaining slice after `>`.
fn parse_hex_string<'d, 'id>(
    input: &'d [u8],
    cx: &BrandedAlloc<'id, SharedAlloc<'_>>,
    out: &mut BrandedVec<'id, u8>,
    max_bytes: usize,
) -> Result<&'d [u8], PdfWarning> {
    let mut rest = input.strip_prefix(b"<").ok_or(PdfWarning::MalformedStream)?;
    let mut high: Option<u8> = None;

    while let Some((&b, tail)) = rest.split_first() {
        rest = tail;
        if b == b'>' {
            if let Some(hi) = high.filter(|_| out.len() < max_bytes) {
                out.try_push(cx, hi << 4).map_err(|e| PdfWarning::AllocationFailed(e.why))?;
            }
            return Ok(rest);
        }
        if is_pdf_whitespace(b) {
            continue;
        }
        let nib = hex_val(b).ok_or(PdfWarning::MalformedStream)?;
        match high {
            None => high = Some(nib),
            Some(hi) => {
                if out.len() < max_bytes {
                    out.try_push(cx, (hi << 4) | nib).map_err(|e| PdfWarning::AllocationFailed(e.why))?;
                }
                high = None;
            }
        }
    }
    Err(PdfWarning::MalformedStream)
}

/// Parse a PDF `TJ` array body starting right after `[` until `]`.
fn parse_tj_array<'d, 'id>(
    mut rest: &'d [u8],
    out: &mut BrandedVec<'id, u8>,
    raw: &mut BrandedVec<'id, u8>,
    max_bytes: usize,
    cx: &BrandedAlloc<'id, SharedAlloc<'_>>,
) -> Result<&'d [u8], PdfWarning> {
    let mut items: usize = 0;
    let mut last: Option<char> = None;

    while !rest.is_empty() {
        rest = skip_pdf_trivia(rest);
        let Some((&b, tail)) = rest.split_first() else {
            return Err(PdfWarning::MalformedStream);
        };
        if b == b']' {
            return Ok(tail);
        }
        if items >= 16_384 {
            return Err(PdfWarning::ContentLimitReached);
        }
        items += 1;
        match b {
            b'[' => return Err(PdfWarning::MalformedStream),
            b'(' | b'<' if !rest.starts_with(b"<<") => {
                raw.clear();
                let cap = max_bytes.saturating_sub(out.len());
                rest = if b == b'(' {
                    parse_literal_string(rest, cx, raw, cap)?
                } else {
                    parse_hex_string(rest, cx, raw, cap)?
                };
                decode_pdf_chars(raw.as_slice(), cap, |ch| {
                    out.try_extend_from_slice(cx, ch.encode_utf8(&mut [0; 4]).as_bytes())?;
                    last = Some(ch);
                    Ok(())
                })?;
            }
            _ => {
                let len = rest.iter().take_while(|&&ch| is_pdf_regular(ch)).count();
                if len == 0 {
                    rest = tail;
                    continue;
                }
                let (tok, after) = rest.split_at_checked(len).ok_or(PdfWarning::MalformedStream)?;
                rest = after;
                if matches!(parse_pdf_number_int(tok), Some(kern) if kern <= -120)
                    && last.is_some_and(|ch| !ch.is_whitespace())
                    && out.len() < max_bytes
                {
                    out.try_push(cx, b' ').map_err(|e| PdfWarning::AllocationFailed(e.why))?;
                    last = Some(' ');
                }
            }
        }
    }
    Err(PdfWarning::MalformedStream)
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

fn decode_pdf_bytes_into(
    raw: &[u8],
    out: &mut OwnString<SharedAlloc<'_>>,
    max_bytes: usize,
) -> Result<(), PdfWarning> {
    decode_pdf_chars(raw, max_bytes.saturating_sub(out.len()), |ch| out.try_push(ch))
}

fn decode_pdf_chars(
    raw: &[u8],
    remaining: usize,
    append: impl FnMut(char) -> Result<(), blaze_own::AllocFailure>,
) -> Result<(), PdfWarning> {
    if let Some(bytes) = raw.strip_prefix(&[0xFE, 0xFF]) {
        push_clean_chars(crate::utf16be(bytes), remaining, append)
    } else if let Ok(s) = core::str::from_utf8(raw) {
        push_clean_chars(s.chars(), remaining, append)
    } else {
        // Interpret bytes as Latin-1 / PDFDocEncoding code points.
        push_clean_chars(raw.iter().copied().map(char::from), remaining, append)
    }
}

fn push_clean_chars(
    chars: impl Iterator<Item = char>,
    mut remaining: usize,
    mut append: impl FnMut(char) -> Result<(), blaze_own::AllocFailure>,
) -> Result<(), PdfWarning> {
    for ch in chars {
        let clean = match ch {
            '\0' => continue,
            '\r' => '\n',
            c if c.is_control() && c != '\n' && c != '\t' => ' ',
            c => c,
        };
        let Some(left) = remaining.checked_sub(clean.len_utf8()) else {
            break;
        };
        append(clean).map_err(PdfWarning::AllocationFailed)?;
        remaining = left;
    }
    Ok(())
}

fn append_separator(
    out: &mut OwnString<SharedAlloc<'_>>,
    sep: char,
    max_bytes: usize,
) -> Result<(), PdfWarning> {
    let Some(last) = out.as_str().chars().next_back() else {
        return Ok(());
    };
    if last == '\n' || (sep == ' ' && last.is_whitespace()) {
        return Ok(());
    }
    if out.len().saturating_add(sep.len_utf8()) <= max_bytes {
        out.try_push(sep).map_err(PdfWarning::AllocationFailed)?;
    }
    Ok(())
}
