//! Pure `#![no_std]` video, image, subtitle, and perceptual visual descriptor extractors.
//!
//! - **ISO BMFF (MP4 / MOV / M4V / M4A)**: iterative bounded box walker extracting `mvhd`
//!   duration (v0/v1), `tkhd`/`stsd` dimensions & codecs, and `udta`/`meta`/`ilst` tags.
//! - **EBML / Matroska (WebM / MKV)**: iterative bounded element walker extracting `Info`
//!   duration/title and `Tracks` dimensions & codecs.
//! - **PNG**: chunk walker for `IHDR` dimensions plus `tEXt`, `iTXt`, and zlib-compressed
//!   `zTXt` text chunks via `blaze-deflate`.
//! - **JPEG**: marker walker for `SOF0`/`SOF1`/`SOF2` dimensions, `COM` comments, and XMP
//!   `APP1` metadata (`dc:title`, `dc:description`, `dc:subject`, `rdf:li`).
//! - **SRT / WebVTT**: timed cue parser (`Cue { start_ms, end_ms, text }`) with inline tag
//!   stripping and display timestamp formatter.
//! - **64-dim Perceptual Visual Descriptor**: zero-allocation L2-normalized `[f32; 64]` vector
//!   combining a 32-bin joint RGB histogram, 4×4 spatial luminance grid, and 16-bin signed
//!   Sobel edge orientation histogram.

use blaze_deflate::{Limits as DeflateLimits, MAX_RATIO, unzlib_prefix};
use blaze_int::Int;
use blaze_memchr::{memchr, memmem};
use blaze_own::{FixedVec, SharedAlloc, String as OwnString, Vec as OwnVec};

/// Maximum container nesting depth when walking ISO BMFF / EBML trees.
const MAX_BOX_DEPTH: usize = 16;

/// Maximum boxes/elements visited in a single video container.
const MAX_BOX_COUNT: usize = 4_096;

/// Maximum PNG chunks or JPEG markers visited in a single image.
const MAX_IMAGE_CHUNKS: usize = 4_096;

/// Maximum text metadata entries extracted from a single image.
const MAX_TEXT_ENTRIES: usize = 128;

/// Maximum bytes kept per metadata string tag.
const MAX_TAG_BYTES: usize = 4_096;

/// Maximum decompressed bytes for a single PNG `zTXt`/`iTXt` chunk.
const MAX_PNG_TEXT_DECODED: usize = 64 * 1024;

/// Maximum text bytes kept per subtitle cue.
const MAX_CUE_TEXT_BYTES: usize = 2_048;

/// Typed error for malformed or unsupported media containers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MediaError {
    TooShort,
    InvalidSignature,
    MalformedHeader,
    BoxLimitExceeded,
    DecompressFailed,
    InvalidDimensions,
    AllocationFailed,
}

/// Extracted metadata from a video/audio container (MP4/MOV/M4V/M4A/WebM/MKV).
#[derive(Clone, Debug)]
pub struct MediaMetadata<'a> {
    pub duration_secs: Option<f64>,
    pub width: Option<u32>,
    pub height: Option<u32>,
    pub video_codec: Option<&'static str>,
    pub audio_codec: Option<&'static str>,
    pub title: Option<OwnString<SharedAlloc<'a>>>,
    pub artist: Option<OwnString<SharedAlloc<'a>>>,
    pub album: Option<OwnString<SharedAlloc<'a>>>,
    pub comment: Option<OwnString<SharedAlloc<'a>>>,
    pub description: Option<OwnString<SharedAlloc<'a>>>,
}

impl<'a> MediaMetadata<'a> {
    fn empty() -> Self {
        Self {
            duration_secs: None,
            width: None,
            height: None,
            video_codec: None,
            audio_codec: None,
            title: None,
            artist: None,
            album: None,
            comment: None,
            description: None,
        }
    }
}

/// Key-value text metadata entry extracted from an image (PNG `tEXt`/`iTXt`/`zTXt`, JPEG `COM`/XMP).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TextEntry<'a> {
    pub keyword: OwnString<SharedAlloc<'a>>,
    pub text: OwnString<SharedAlloc<'a>>,
}

/// Extracted metadata from a PNG or JPEG image.
#[derive(Clone, Debug)]
pub struct ImageMetadata<'a> {
    pub width: u32,
    pub height: u32,
    pub text_entries: OwnVec<TextEntry<'a>, SharedAlloc<'a>>,
}

/// A single timed subtitle / transcript cue from SRT or WebVTT.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cue<'a> {
    pub start_ms: u64,
    pub end_ms: u64,
    pub text: OwnString<SharedAlloc<'a>>,
}

// ============================================================================
// Unified dispatchers
// ============================================================================

/// Detect and extract metadata from MP4/MOV/M4V/M4A or WebM/MKV video bytes.
pub fn extract_video_metadata<'a>(
    data: &[u8],
    alloc: SharedAlloc<'a>,
) -> Result<MediaMetadata<'a>, MediaError> {
    if data.starts_with(&[0x1A, 0x45, 0xDF, 0xA3]) {
        extract_webm_metadata(data, alloc)
    } else {
        extract_mp4_metadata(data, alloc)
    }
}

/// Detect and extract metadata from PNG or JPEG image bytes.
pub fn extract_image_metadata<'a>(
    data: &[u8],
    alloc: SharedAlloc<'a>,
) -> Result<ImageMetadata<'a>, MediaError> {
    if data.starts_with(&PNG_SIGNATURE) {
        extract_png_metadata(data, alloc)
    } else if data.starts_with(&[0xFF, 0xD8]) {
        extract_jpeg_metadata(data, alloc)
    } else {
        Err(MediaError::InvalidSignature)
    }
}

// ============================================================================
// ISO BMFF (MP4 / MOV / M4V / M4A)
// ============================================================================

#[derive(Clone, Copy)]
struct BmffFrame<'d> {
    rest: &'d [u8],
    parent_fourcc: [u8; 4],
}

/// Extract metadata from an ISO BMFF (MP4 / MOV / M4V / M4A) byte slice.
pub fn extract_mp4_metadata<'a>(
    data: &[u8],
    alloc: SharedAlloc<'a>,
) -> Result<MediaMetadata<'a>, MediaError> {
    if data.len() < 8 {
        return Err(MediaError::TooShort);
    }

    let mut meta = MediaMetadata::empty();
    let mut stack = FixedVec::<BmffFrame<'_>, MAX_BOX_DEPTH>::new();
    let _ = stack.push(BmffFrame { rest: data, parent_fourcc: [0; 4] });

    let mut boxes_visited: usize = 0;
    let mut saw_valid_top_box = false;

    while let Some(mut frame) = stack.pop() {
        let Some((fourcc, payload, remaining)) = parse_next_bmff_box(frame.rest) else {
            continue;
        };
        if stack.is_empty() {
            if is_known_top_bmff_box(fourcc) {
                saw_valid_top_box = true;
            }
        }
        frame.rest = remaining;
        if !frame.rest.is_empty() {
            let _ = stack.push(frame);
        }

        boxes_visited += 1;
        if boxes_visited > MAX_BOX_COUNT {
            break;
        }

        match &fourcc {
            b"mvhd" => parse_mvhd(payload, &mut meta),
            b"tkhd" => parse_tkhd(payload, &mut meta),
            b"stsd" => parse_stsd(payload, &mut meta),
            b"data" => parse_ilst_data(frame.parent_fourcc, payload, alloc, &mut meta),
            b"meta" => {
                if let Some(children) = unwrap_meta_box(payload)
                    && !children.is_empty()
                {
                    let _ = stack.push(BmffFrame { rest: children, parent_fourcc: fourcc });
                }
            }
            b"moov" | b"trak" | b"mdia" | b"minf" | b"stbl" | b"udta" | b"ilst" => {
                if !payload.is_empty() {
                    let _ = stack.push(BmffFrame { rest: payload, parent_fourcc: fourcc });
                }
            }
            tag if is_ilst_tag(*tag) => {
                if !payload.is_empty() {
                    let _ = stack.push(BmffFrame { rest: payload, parent_fourcc: fourcc });
                }
            }
            _ => {}
        }
    }

    if !saw_valid_top_box
        && meta.duration_secs.is_none()
        && meta.width.is_none()
        && meta.video_codec.is_none()
        && meta.audio_codec.is_none()
    {
        return Err(MediaError::InvalidSignature);
    }

    Ok(meta)
}

fn parse_next_bmff_box(input: &[u8]) -> Option<([u8; 4], &[u8], &[u8])> {
    let header = input.first_chunk::<8>()?;
    let size32 = u32::from_be_bytes([header[0], header[1], header[2], header[3]]);
    let fourcc = [header[4], header[5], header[6], header[7]];

    let (header_len, total_size): (usize, usize) = match size32 {
        0 => (8, input.len()),
        1 => {
            let ext = input.get(8..)?.first_chunk::<8>()?;
            let size64 = u64::from_be_bytes(*ext);
            let total = size64.narrow::<usize>().ok()?;
            (16, total)
        }
        n => (8, n.widen_to::<usize>()),
    };

    if total_size < header_len {
        return None;
    }
    let clamped_total = total_size.min(input.len());
    let (box_bytes, remaining) = input.split_at_checked(clamped_total)?;
    let payload = box_bytes.get(header_len..)?;
    Some((fourcc, payload, remaining))
}

fn is_known_top_bmff_box(tag: [u8; 4]) -> bool {
    matches!(&tag, b"ftyp" | b"moov" | b"mdat" | b"free" | b"skip" | b"wide" | b"moof" | b"styp")
}

fn is_ilst_tag(tag: [u8; 4]) -> bool {
    matches!(
        tag,
        [0xA9, b'n', b'a', b'm']
            | [0xA9, b'A', b'R', b'T']
            | [0xA9, b'c', b'm', b't']
            | [0xA9, b'a', b'l', b'b']
            | [b'd', b'e', b's', b'c']
    )
}

fn unwrap_meta_box(payload: &[u8]) -> Option<&[u8]> {
    // ISO BMFF `meta` is a FullBox (4-byte version+flags followed by child boxes).
    // QuickTime `meta` sometimes omits the 4-byte version+flags header.
    if let Some(after4) = payload.get(4..)
        && let Some(child_hdr) = after4.first_chunk::<8>()
        && is_plausible_fourcc([child_hdr[4], child_hdr[5], child_hdr[6], child_hdr[7]])
    {
        return Some(after4);
    }
    if let Some(child_hdr) = payload.first_chunk::<8>()
        && is_plausible_fourcc([child_hdr[4], child_hdr[5], child_hdr[6], child_hdr[7]])
    {
        return Some(payload);
    }
    None
}

fn is_plausible_fourcc(tag: [u8; 4]) -> bool {
    tag.iter().all(|&b| b.is_ascii_graphic() || b == b' ' || b == 0xA9)
}

fn parse_mvhd(payload: &[u8], meta: &mut MediaMetadata<'_>) {
    let Some(&version) = payload.first() else {
        return;
    };
    let (timescale, duration): (u32, u64) = match version {
        0 => {
            // version(1) + flags(3) + ctime(4) + mtime(4) = 12 bytes, then timescale(4) + duration(4)
            let Some(chunk) = payload.get(12..).and_then(|s| s.first_chunk::<8>()) else {
                return;
            };
            let ts = u32::from_be_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
            let dur = u32::from_be_bytes([chunk[4], chunk[5], chunk[6], chunk[7]]).widen_to::<u64>();
            (ts, dur)
        }
        1 => {
            // version(1) + flags(3) + ctime(8) + mtime(8) = 20 bytes, then timescale(4) + duration(8)
            let Some(chunk) = payload.get(20..).and_then(|s| s.first_chunk::<12>()) else {
                return;
            };
            let ts = u32::from_be_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
            let dur = u64::from_be_bytes([
                chunk[4], chunk[5], chunk[6], chunk[7], chunk[8], chunk[9], chunk[10], chunk[11],
            ]);
            (ts, dur)
        }
        _ => return,
    };
    if timescale > 0 {
        meta.duration_secs = Some((duration as f64) / (timescale as f64));
    }
}

fn parse_tkhd(payload: &[u8], meta: &mut MediaMetadata<'_>) {
    let Some(&version) = payload.first() else {
        return;
    };
    let offset = match version {
        0 => 76,
        1 => 88,
        _ => return,
    };
    let Some(dims) = payload.get(offset..).and_then(|s| s.first_chunk::<8>()) else {
        return;
    };
    let w = u32::from_be_bytes([dims[0], dims[1], dims[2], dims[3]]) >> 16;
    let h = u32::from_be_bytes([dims[4], dims[5], dims[6], dims[7]]) >> 16;
    if w > 0 && h > 0 && meta.width.is_none() {
        meta.width = Some(w);
        meta.height = Some(h);
    }
}

fn parse_stsd(payload: &[u8], meta: &mut MediaMetadata<'_>) {
    let Some(hdr) = payload.first_chunk::<8>() else {
        return;
    };
    let entry_count = u32::from_be_bytes([hdr[4], hdr[5], hdr[6], hdr[7]]).min(64);
    let mut rest = payload.get(8..).unwrap_or(b"");

    for _ in 0..entry_count {
        let Some((codec_tag, entry_payload, remaining)) = parse_next_bmff_box(rest) else {
            break;
        };
        rest = remaining;

        if let Some(vcodec) = classify_bmff_video_codec(codec_tag) {
            if meta.video_codec.is_none() {
                meta.video_codec = Some(vcodec);
            }
            // VisualSampleEntry: 6 reserved + 2 data_ref_idx + 16 pre_defined/reserved = 24 bytes
            // followed by width(u16 BE) + height(u16 BE).
            if meta.width.is_none()
                && let Some(dim_bytes) = entry_payload.get(24..).and_then(|s| s.first_chunk::<4>())
            {
                let w = u16::from_be_bytes([dim_bytes[0], dim_bytes[1]]).widen_to::<u32>();
                let h = u16::from_be_bytes([dim_bytes[2], dim_bytes[3]]).widen_to::<u32>();
                if w > 0 && h > 0 {
                    meta.width = Some(w);
                    meta.height = Some(h);
                }
            }
        } else if let Some(acodec) = classify_bmff_audio_codec(codec_tag)
            && meta.audio_codec.is_none()
        {
            meta.audio_codec = Some(acodec);
        }
    }
}

fn classify_bmff_video_codec(tag: [u8; 4]) -> Option<&'static str> {
    match &tag {
        b"avc1" | b"avc3" => Some("avc1"),
        b"hvc1" => Some("hvc1"),
        b"hev1" => Some("hev1"),
        b"av01" => Some("av01"),
        b"vp09" => Some("vp09"),
        b"vp08" => Some("vp08"),
        b"mp4v" => Some("mp4v"),
        _ => None,
    }
}

fn classify_bmff_audio_codec(tag: [u8; 4]) -> Option<&'static str> {
    match &tag {
        b"mp4a" => Some("mp4a"),
        b"opus" | b"Opus" => Some("opus"),
        b"ac-3" => Some("ac-3"),
        b"ec-3" => Some("ec-3"),
        b"fLaC" | b"flac" => Some("fLaC"),
        b"alac" => Some("alac"),
        _ => None,
    }
}

fn parse_ilst_data<'a>(
    parent_fourcc: [u8; 4],
    payload: &[u8],
    alloc: SharedAlloc<'a>,
    meta: &mut MediaMetadata<'a>,
) {
    // `data` box: 4-byte type indicator (1 = UTF-8, 2 = UTF-16BE) + 4-byte locale + value bytes.
    let Some(hdr) = payload.first_chunk::<8>() else {
        return;
    };
    let data_type = u32::from_be_bytes([hdr[0], hdr[1], hdr[2], hdr[3]]);
    let value_bytes = payload.get(8..).unwrap_or(b"");
    if value_bytes.is_empty() {
        return;
    }

    let mut out = OwnString::new_in(alloc);
    match data_type {
        0 | 1 => append_lossy_utf8_bounded(value_bytes, &mut out, MAX_TAG_BYTES),
        2 => append_utf16be_bounded(value_bytes, &mut out, MAX_TAG_BYTES),
        _ => return,
    }
    if out.is_empty() {
        return;
    }

    match parent_fourcc {
        [0xA9, b'n', b'a', b'm'] if meta.title.is_none() => meta.title = Some(out),
        [0xA9, b'A', b'R', b'T'] if meta.artist.is_none() => meta.artist = Some(out),
        [0xA9, b'c', b'm', b't'] if meta.comment.is_none() => meta.comment = Some(out),
        [0xA9, b'a', b'l', b'b'] if meta.album.is_none() => meta.album = Some(out),
        [b'd', b'e', b's', b'c'] if meta.description.is_none() => meta.description = Some(out),
        _ => {}
    }
}

// ============================================================================
// EBML / Matroska / WebM
// ============================================================================

#[derive(Clone, Copy)]
struct EbmlFrame<'d> {
    rest: &'d [u8],
}

/// Extract metadata from a WebM / Matroska (EBML) byte slice.
pub fn extract_webm_metadata<'a>(
    data: &[u8],
    alloc: SharedAlloc<'a>,
) -> Result<MediaMetadata<'a>, MediaError> {
    if !data.starts_with(&[0x1A, 0x45, 0xDF, 0xA3]) {
        return Err(MediaError::InvalidSignature);
    }

    let mut meta = MediaMetadata::empty();
    let mut stack = FixedVec::<EbmlFrame<'_>, MAX_BOX_DEPTH>::new();
    let _ = stack.push(EbmlFrame { rest: data });

    let mut timestamp_scale_ns: u64 = 1_000_000;
    let mut raw_duration: Option<f64> = None;
    let mut elements_visited: usize = 0;

    while let Some(mut frame) = stack.pop() {
        let Some((id, payload, remaining)) = parse_next_ebml_element(frame.rest) else {
            continue;
        };
        frame.rest = remaining;
        if !frame.rest.is_empty() {
            let _ = stack.push(frame);
        }

        elements_visited += 1;
        if elements_visited > MAX_BOX_COUNT {
            break;
        }

        match id {
            // Segment, Info, Tracks, TrackEntry, Video
            0x1853_8067 | 0x1549_A966 | 0x1654_AE6B | 0xAE | 0xE0 => {
                if !payload.is_empty() {
                    let _ = stack.push(EbmlFrame { rest: payload });
                }
            }
            // TimestampScale
            0x002A_D7B1 => {
                if let Some(scale) = parse_ebml_uint(payload)
                    && scale > 0
                {
                    timestamp_scale_ns = scale;
                }
            }
            // Duration (f32 or f64 BE)
            0x4489 => {
                raw_duration = parse_ebml_float(payload);
            }
            // Title (UTF-8)
            0x7BA9 => {
                if meta.title.is_none() {
                    let mut s = OwnString::new_in(alloc);
                    append_lossy_utf8_bounded(payload, &mut s, MAX_TAG_BYTES);
                    if !s.is_empty() {
                        meta.title = Some(s);
                    }
                }
            }
            // CodecID
            0x86 => match payload {
                b"V_VP9" if meta.video_codec.is_none() => meta.video_codec = Some("vp09"),
                b"V_VP8" if meta.video_codec.is_none() => meta.video_codec = Some("vp08"),
                b"V_AV1" if meta.video_codec.is_none() => meta.video_codec = Some("av01"),
                b"V_MPEG4/ISO/AVC" if meta.video_codec.is_none() => meta.video_codec = Some("avc1"),
                b"V_MPEGH/ISO/HEVC" if meta.video_codec.is_none() => {
                    meta.video_codec = Some("hvc1")
                }
                b"A_OPUS" if meta.audio_codec.is_none() => meta.audio_codec = Some("opus"),
                b"A_AAC" if meta.audio_codec.is_none() => meta.audio_codec = Some("mp4a"),
                b"A_FLAC" if meta.audio_codec.is_none() => meta.audio_codec = Some("fLaC"),
                b"A_VORBIS" if meta.audio_codec.is_none() => meta.audio_codec = Some("vorbis"),
                _ => {}
            },
            // PixelWidth
            0xB0 => {
                if meta.width.is_none()
                    && let Some(w) = parse_ebml_uint(payload).and_then(|v| v.narrow::<u32>().ok())
                    && w > 0
                {
                    meta.width = Some(w);
                }
            }
            // PixelHeight
            0xBA => {
                if meta.height.is_none()
                    && let Some(h) = parse_ebml_uint(payload).and_then(|v| v.narrow::<u32>().ok())
                    && h > 0
                {
                    meta.height = Some(h);
                }
            }
            _ => {}
        }
    }

    if let Some(dur) = raw_duration {
        meta.duration_secs = Some(dur * (timestamp_scale_ns as f64) / 1_000_000_000.0);
    }

    Ok(meta)
}

fn parse_next_ebml_element(input: &[u8]) -> Option<(u32, &[u8], &[u8])> {
    let (id, after_id) = read_ebml_id(input)?;
    let (size_opt, after_size) = read_ebml_size(after_id)?;
    let payload_len = match size_opt {
        Some(n) => n.min(after_size.len()),
        None => after_size.len(),
    };
    let (payload, remaining) = after_size.split_at_checked(payload_len)?;
    Some((id, payload, remaining))
}

fn read_ebml_id(input: &[u8]) -> Option<(u32, &[u8])> {
    let (&first, _) = input.split_first()?;
    if first == 0 {
        return None;
    }
    let width = first.leading_zeros().widen_to::<usize>().saturating_add(1);
    if width > 4 {
        return None;
    }
    let (bytes, rest) = input.split_at_checked(width)?;
    let id = bytes.iter().fold(0u32, |acc, &b| (acc << 8) | b.widen_to::<u32>());
    Some((id, rest))
}

fn read_ebml_size(input: &[u8]) -> Option<(Option<usize>, &[u8])> {
    let (&first, _) = input.split_first()?;
    if first == 0 {
        return None;
    }
    let leading = first.leading_zeros();
    let width = leading.widen_to::<usize>().saturating_add(1);
    if width > 8 {
        return None;
    }
    let (bytes, rest) = input.split_at_checked(width)?;
    let mask = if width >= 8 { 0u8 } else { 0xFFu8 >> width };
    let first_val = (first & mask).widen_to::<u64>();
    let val = bytes
        .get(1..)
        .unwrap_or(b"")
        .iter()
        .fold(first_val, |acc, &b| (acc << 8) | b.widen_to::<u64>());
    let unknown_sentinel = (1u64 << (7 * width)) - 1;
    if val == unknown_sentinel {
        return Some((None, rest));
    }
    let len = val.narrow::<usize>().ok()?;
    Some((Some(len), rest))
}

fn parse_ebml_uint(bytes: &[u8]) -> Option<u64> {
    if bytes.is_empty() || bytes.len() > 8 {
        return None;
    }
    Some(bytes.iter().fold(0u64, |acc, &b| (acc << 8) | b.widen_to::<u64>()))
}

fn parse_ebml_float(bytes: &[u8]) -> Option<f64> {
    match bytes.len() {
        4 => bytes
            .first_chunk::<4>()
            .map(|c| f64::from(f32::from_be_bytes(*c))),
        8 => bytes.first_chunk::<8>().map(|c| f64::from_be_bytes(*c)),
        _ => None,
    }
}

// ============================================================================
// PNG metadata extractor
// ============================================================================

const PNG_SIGNATURE: [u8; 8] = [137, 80, 78, 71, 13, 10, 26, 10];

/// Extract dimensions and text metadata (`tEXt`, `iTXt`, `zTXt`) from a PNG byte slice.
pub fn extract_png_metadata<'a>(
    data: &[u8],
    alloc: SharedAlloc<'a>,
) -> Result<ImageMetadata<'a>, MediaError> {
    let mut rest = data
        .strip_prefix(&PNG_SIGNATURE)
        .ok_or(MediaError::InvalidSignature)?;

    let mut width: Option<u32> = None;
    let mut height: Option<u32> = None;
    let mut text_entries = OwnVec::new_in(alloc);
    let mut inflated = OwnVec::<u8, SharedAlloc<'a>>::new_in(alloc);

    for _ in 0..MAX_IMAGE_CHUNKS {
        let Some(hdr) = rest.first_chunk::<8>() else {
            break;
        };
        let chunk_len = u32::from_be_bytes([hdr[0], hdr[1], hdr[2], hdr[3]]).widen_to::<usize>();
        let chunk_type = [hdr[4], hdr[5], hdr[6], hdr[7]];
        let after_hdr = rest.get(8..).unwrap_or(b"");
        let Some((payload, after_payload)) = after_hdr.split_at_checked(chunk_len) else {
            break;
        };
        // Skip 4-byte CRC (tolerate truncated trailing CRC cleanly).
        rest = after_payload.get(4..).unwrap_or(b"");

        match &chunk_type {
            b"IHDR" => {
                if let Some(ihdr) = payload.first_chunk::<8>() {
                    width = Some(u32::from_be_bytes([ihdr[0], ihdr[1], ihdr[2], ihdr[3]]));
                    height = Some(u32::from_be_bytes([ihdr[4], ihdr[5], ihdr[6], ihdr[7]]));
                }
            }
            b"tEXt" if text_entries.len() < MAX_TEXT_ENTRIES => {
                if let Some(nul) = memchr(0, payload)
                    && let Some((kw, after_nul)) = payload.split_at_checked(nul)
                {
                    let val = after_nul.strip_prefix(b"\0").unwrap_or(b"");
                    push_text_entry(&mut text_entries, kw, val, alloc);
                }
            }
            b"zTXt" if text_entries.len() < MAX_TEXT_ENTRIES => {
                if let Some(nul) = memchr(0, payload)
                    && let Some((kw, after_nul)) = payload.split_at_checked(nul)
                    && let Some(after_zero) = after_nul.strip_prefix(b"\0")
                    && let Some((&method, compressed)) = after_zero.split_first()
                    && method == 0
                {
                    inflated.clear();
                    let limits = DeflateLimits {
                        most_out: MAX_PNG_TEXT_DECODED.widen_to::<u64>(),
                        most_ratio: MAX_RATIO,
                        most_header: 0,
                    };
                    if unzlib_prefix(compressed, limits, alloc, &mut inflated).is_ok() {
                        push_text_entry(&mut text_entries, kw, inflated.as_slice(), alloc);
                    }
                }
            }
            b"iTXt" if text_entries.len() < MAX_TEXT_ENTRIES => {
                parse_png_itxt(payload, &mut inflated, &mut text_entries, alloc);
            }
            b"IEND" => break,
            _ => {}
        }
    }

    match (width, height) {
        (Some(w), Some(h)) if w > 0 && h > 0 => Ok(ImageMetadata { width: w, height: h, text_entries }),
        _ => Err(MediaError::MalformedHeader),
    }
}

fn parse_png_itxt<'a>(
    payload: &[u8],
    inflated: &mut OwnVec<u8, SharedAlloc<'a>>,
    out: &mut OwnVec<TextEntry<'a>, SharedAlloc<'a>>,
    alloc: SharedAlloc<'a>,
) {
    let Some(nul1) = memchr(0, payload) else {
        return;
    };
    let Some((kw, after1)) = payload.split_at_checked(nul1) else {
        return;
    };
    let Some(after_kw) = after1.strip_prefix(b"\0") else {
        return;
    };
    let Some(&[comp_flag, comp_method]) = after_kw.first_chunk::<2>() else {
        return;
    };
    let after_flags = after_kw.get(2..).unwrap_or(b"");
    // Skip language_tag \0 translated_keyword \0
    let Some(nul2) = memchr(0, after_flags) else {
        return;
    };
    let after_lang = after_flags.get(nul2.saturating_add(1)..).unwrap_or(b"");
    let Some(nul3) = memchr(0, after_lang) else {
        return;
    };
    let text_bytes = after_lang.get(nul3.saturating_add(1)..).unwrap_or(b"");

    match comp_flag {
        0 => push_text_entry(out, kw, text_bytes, alloc),
        1 if comp_method == 0 => {
            inflated.clear();
            let limits = DeflateLimits {
                most_out: MAX_PNG_TEXT_DECODED.widen_to::<u64>(),
                most_ratio: MAX_RATIO,
                most_header: 0,
            };
            if unzlib_prefix(text_bytes, limits, alloc, inflated).is_ok() {
                push_text_entry(out, kw, inflated.as_slice(), alloc);
            }
        }
        _ => {}
    }
}

// ============================================================================
// JPEG metadata extractor
// ============================================================================

const XMP_HEADER: &[u8] = b"http://ns.adobe.com/xap/1.0/\0";

/// Extract dimensions (`SOF0`/`SOF2`), comments (`COM`), and XMP (`APP1`) metadata from JPEG bytes.
pub fn extract_jpeg_metadata<'a>(
    data: &[u8],
    alloc: SharedAlloc<'a>,
) -> Result<ImageMetadata<'a>, MediaError> {
    let mut rest = data
        .strip_prefix(&[0xFF, 0xD8])
        .ok_or(MediaError::InvalidSignature)?;

    let mut width: Option<u32> = None;
    let mut height: Option<u32> = None;
    let mut text_entries = OwnVec::new_in(alloc);

    for _ in 0..MAX_IMAGE_CHUNKS {
        // Skip until 0xFF marker prefix.
        let Some(ff_pos) = memchr(0xFF, rest) else {
            break;
        };
        rest = rest.get(ff_pos..).unwrap_or(b"");
        // Skip fill 0xFF bytes.
        while let Some(after) = rest.strip_prefix(&[0xFF]) {
            rest = after;
        }
        let Some((&marker, after_marker)) = rest.split_first() else {
            break;
        };
        rest = after_marker;

        match marker {
            0x00 | 0x01 | 0xD0..=0xD8 => continue,
            // EOI or SOS (entropy-coded image scan starts here).
            0xD9 | 0xDA => break,
            _ => {}
        }

        let Some(&[len_hi, len_lo]) = rest.first_chunk::<2>() else {
            break;
        };
        let seg_len = u16::from_be_bytes([len_hi, len_lo]).widen_to::<usize>();
        if seg_len < 2 {
            break;
        }
        let payload_len = seg_len - 2;
        let after_len = rest.get(2..).unwrap_or(b"");
        let Some((payload, next_rest)) = after_len.split_at_checked(payload_len) else {
            break;
        };
        rest = next_rest;

        match marker {
            // SOF0 (baseline), SOF1 (extended sequential), SOF2 (progressive)
            0xC0 | 0xC1 | 0xC2 => {
                if let Some(sof) = payload.first_chunk::<5>() {
                    let h = u16::from_be_bytes([sof[1], sof[2]]).widen_to::<u32>();
                    let w = u16::from_be_bytes([sof[3], sof[4]]).widen_to::<u32>();
                    if w > 0 && h > 0 {
                        width = Some(w);
                        height = Some(h);
                    }
                }
            }
            // COM (comment)
            0xFE if text_entries.len() < MAX_TEXT_ENTRIES => {
                push_text_entry(&mut text_entries, b"comment", payload, alloc);
            }
            // APP1 (check for XMP packet)
            0xE1 if text_entries.len() < MAX_TEXT_ENTRIES => {
                if let Some(xmp) = payload.strip_prefix(XMP_HEADER) {
                    extract_xmp_text(xmp, &mut text_entries, alloc);
                }
            }
            _ => {}
        }
    }

    match (width, height) {
        (Some(w), Some(h)) if w > 0 && h > 0 => Ok(ImageMetadata { width: w, height: h, text_entries }),
        _ => Err(MediaError::MalformedHeader),
    }
}

fn extract_xmp_text<'a>(
    xmp: &[u8],
    out: &mut OwnVec<TextEntry<'a>, SharedAlloc<'a>>,
    alloc: SharedAlloc<'a>,
) {
    extract_xmp_container_tag(xmp, b"dc:title", out, alloc);
    extract_xmp_container_tag(xmp, b"dc:description", out, alloc);
    extract_xmp_container_tag(xmp, b"dc:subject", out, alloc);

    // If no `<dc:...>` container matched, fall back to direct `<rdf:li>` tags inside XMP.
    if out.is_empty() {
        extract_xml_tag_values(xmp, b"rdf:li", b"rdf:li", out, alloc);
    }
}

fn extract_xmp_container_tag<'a>(
    xmp: &[u8],
    tag: &[u8],
    out: &mut OwnVec<TextEntry<'a>, SharedAlloc<'a>>,
    alloc: SharedAlloc<'a>,
) {
    let mut open_pat = [0u8; 32];
    let mut close_pat = [0u8; 32];
    let Some(open) = build_tag_prefix(&mut open_pat, b"<", tag) else {
        return;
    };
    let Some(close) = build_tag_prefix(&mut close_pat, b"</", tag) else {
        return;
    };

    let mut rest = xmp;
    for _ in 0..16 {
        if out.len() >= MAX_TEXT_ENTRIES {
            break;
        }
        let Some(start) = memmem::find(rest, open) else {
            break;
        };
        let after_open = rest.get(start.saturating_add(open.len())..).unwrap_or(b"");
        let Some(gt) = memchr(b'>', after_open) else {
            break;
        };
        let body_start = after_open.get(gt.saturating_add(1)..).unwrap_or(b"");
        let Some(end) = memmem::find(body_start, close) else {
            break;
        };
        let body = body_start.get(..end).unwrap_or(b"");
        rest = body_start.get(end.saturating_add(close.len())..).unwrap_or(b"");

        let before_count = out.len();
        extract_xml_tag_values(body, b"rdf:li", tag, out, alloc);
        if out.len() == before_count {
            // Plain inner text (no `<rdf:li>` wrapper).
            push_xml_decoded_entry(out, tag, body, alloc);
        }
    }
}

fn extract_xml_tag_values<'a>(
    xml: &[u8],
    tag: &[u8],
    keyword: &[u8],
    out: &mut OwnVec<TextEntry<'a>, SharedAlloc<'a>>,
    alloc: SharedAlloc<'a>,
) {
    let mut open_pat = [0u8; 32];
    let mut close_pat = [0u8; 32];
    let Some(open) = build_tag_prefix(&mut open_pat, b"<", tag) else {
        return;
    };
    let Some(close) = build_tag_prefix(&mut close_pat, b"</", tag) else {
        return;
    };

    let mut rest = xml;
    for _ in 0..32 {
        if out.len() >= MAX_TEXT_ENTRIES {
            break;
        }
        let Some(start) = memmem::find(rest, open) else {
            break;
        };
        let after_open = rest.get(start.saturating_add(open.len())..).unwrap_or(b"");
        let Some(gt) = memchr(b'>', after_open) else {
            break;
        };
        let body_start = after_open.get(gt.saturating_add(1)..).unwrap_or(b"");
        let Some(end) = memmem::find(body_start, close) else {
            break;
        };
        let body = body_start.get(..end).unwrap_or(b"");
        rest = body_start.get(end.saturating_add(close.len())..).unwrap_or(b"");
        push_xml_decoded_entry(out, keyword, body, alloc);
    }
}

fn build_tag_prefix<'b>(buf: &'b mut [u8; 32], prefix: &[u8], tag: &[u8]) -> Option<&'b [u8]> {
    let total = prefix.len().checked_add(tag.len())?;
    if total > buf.len() {
        return None;
    }
    let (a, rest) = buf.split_at_mut_checked(prefix.len())?;
    a.copy_from_slice(prefix);
    let (b, _) = rest.split_at_mut_checked(tag.len())?;
    b.copy_from_slice(tag);
    buf.get(..total)
}

fn push_xml_decoded_entry<'a>(
    out: &mut OwnVec<TextEntry<'a>, SharedAlloc<'a>>,
    keyword: &[u8],
    raw: &[u8],
    alloc: SharedAlloc<'a>,
) {
    let trimmed = trim_ws_bytes(raw);
    if trimmed.is_empty() {
        return;
    }
    let mut kw = OwnString::new_in(alloc);
    append_lossy_utf8_bounded(keyword, &mut kw, 128);
    let mut text = OwnString::new_in(alloc);
    decode_xml_entities_bounded(trimmed, &mut text, MAX_TAG_BYTES);
    if !kw.is_empty() && !text.is_empty() {
        let _ = out.try_push(TextEntry { keyword: kw, text });
    }
}

fn decode_xml_entities_bounded(
    mut rest: &[u8],
    out: &mut OwnString<SharedAlloc<'_>>,
    max_bytes: usize,
) {
    while let Some((&b, tail)) = rest.split_first() {
        if out.len() >= max_bytes {
            break;
        }
        if b == b'&' {
            if let Some(after) = rest.strip_prefix(b"&amp;") {
                let _ = out.try_push('&');
                rest = after;
                continue;
            }
            if let Some(after) = rest.strip_prefix(b"&lt;") {
                let _ = out.try_push('<');
                rest = after;
                continue;
            }
            if let Some(after) = rest.strip_prefix(b"&gt;") {
                let _ = out.try_push('>');
                rest = after;
                continue;
            }
            if let Some(after) = rest.strip_prefix(b"&quot;") {
                let _ = out.try_push('"');
                rest = after;
                continue;
            }
            if let Some(after) = rest.strip_prefix(b"&apos;") {
                let _ = out.try_push('\'');
                rest = after;
                continue;
            }
        }
        let ch = if b < 0x80 {
            rest = tail;
            char::from(b)
        } else {
            match core::str::from_utf8(rest) {
                Ok(s) => {
                    if let Some(c) = s.chars().next() {
                        rest = rest.get(c.len_utf8()..).unwrap_or(b"");
                        c
                    } else {
                        break;
                    }
                }
                Err(e) => {
                    let valid = e.valid_up_to();
                    if valid > 0
                        && let Some(prefix) = rest.get(..valid)
                        && let Ok(s) = core::str::from_utf8(prefix)
                        && let Some(c) = s.chars().next()
                    {
                        rest = rest.get(c.len_utf8()..).unwrap_or(b"");
                        c
                    } else {
                        rest = tail;
                        char::from(b)
                    }
                }
            }
        };
        if out.len().saturating_add(ch.len_utf8()) > max_bytes {
            break;
        }
        let _ = out.try_push(ch);
    }
}

fn push_text_entry<'a>(
    out: &mut OwnVec<TextEntry<'a>, SharedAlloc<'a>>,
    keyword: &[u8],
    value: &[u8],
    alloc: SharedAlloc<'a>,
) {
    let kw_trim = trim_ws_bytes(keyword);
    let val_trim = trim_ws_bytes(value);
    if kw_trim.is_empty() || val_trim.is_empty() {
        return;
    }
    let mut kw = OwnString::new_in(alloc);
    append_lossy_utf8_bounded(kw_trim, &mut kw, 128);
    let mut text = OwnString::new_in(alloc);
    append_lossy_utf8_bounded(val_trim, &mut text, MAX_TAG_BYTES);
    if !kw.is_empty() && !text.is_empty() {
        let _ = out.try_push(TextEntry { keyword: kw, text });
    }
}

// ============================================================================
// SRT / WebVTT subtitle & transcript parser
// ============================================================================

/// Parse timed cues from an SRT or WebVTT subtitle/transcript byte buffer.
pub fn parse_subtitles<'a>(
    input: &[u8],
    max_cues: usize,
    alloc: SharedAlloc<'a>,
) -> OwnVec<Cue<'a>, SharedAlloc<'a>> {
    let mut cues = OwnVec::new_in(alloc);
    if max_cues == 0 || input.is_empty() {
        return cues;
    }

    // Strip UTF-8 BOM if present.
    let clean = input.strip_prefix(&[0xEF, 0xBB, 0xBF]).unwrap_or(input);
    let Ok(text) = core::str::from_utf8(clean) else {
        return cues;
    };

    let mut lines = text.lines().peekable();
    let mut skipping_block = false;

    while cues.len() < max_cues {
        let Some(raw_line) = lines.next() else {
            break;
        };
        let line = raw_line.trim();
        if line.is_empty() {
            skipping_block = false;
            continue;
        }
        if skipping_block {
            continue;
        }
        // Skip WebVTT header / NOTE / STYLE / REGION blocks.
        if line.starts_with("WEBVTT")
            || line.starts_with("NOTE")
            || line.starts_with("STYLE")
            || line.starts_with("REGION")
        {
            skipping_block = true;
            continue;
        }

        let Some((start_ms, end_ms)) = parse_timing_line(line) else {
            continue;
        };

        let mut cue_text = OwnString::new_in(alloc);
        for text_line in lines.by_ref() {
            let trimmed = text_line.trim();
            if trimmed.is_empty() {
                break;
            }
            if !cue_text.is_empty() && cue_text.len() < MAX_CUE_TEXT_BYTES {
                let _ = cue_text.try_push(' ');
            }
            append_stripped_cue_line(trimmed, &mut cue_text, MAX_CUE_TEXT_BYTES);
        }

        let final_trim = cue_text.as_str().trim();
        if !final_trim.is_empty() {
            let mut normalized = OwnString::new_in(alloc);
            if normalized.try_push_str(final_trim).is_ok() {
                let _ = cues.try_push(Cue { start_ms, end_ms, text: normalized });
            }
        }
    }

    cues
}

/// Format milliseconds as `MM:SS.d` (or `H:MM:SS.d` when >= 1 hour), e.g. `83_400` -> `01:23.4`.
pub fn format_timestamp_ms(ms: u64, out: &mut OwnString<SharedAlloc<'_>>) {
    let tenths = (ms / 100) % 10;
    let total_secs = ms / 1_000;
    let secs = total_secs % 60;
    let total_mins = total_secs / 60;
    let mins = total_mins % 60;
    let hours = total_mins / 60;

    if hours > 0 {
        push_u64_decimal(hours, out);
        let _ = out.try_push(':');
    }
    push_two_digits(mins, out);
    let _ = out.try_push(':');
    push_two_digits(secs, out);
    let _ = out.try_push('.');
    let _ = out.try_push(char::from(b'0' + tenths.truncate_to::<u8>()));
}

fn push_two_digits(val: u64, out: &mut OwnString<SharedAlloc<'_>>) {
    let clamped = val % 100;
    let tens = (clamped / 10).truncate_to::<u8>();
    let ones = (clamped % 10).truncate_to::<u8>();
    let _ = out.try_push(char::from(b'0' + tens));
    let _ = out.try_push(char::from(b'0' + ones));
}

fn push_u64_decimal(mut val: u64, out: &mut OwnString<SharedAlloc<'_>>) {
    if val == 0 {
        let _ = out.try_push('0');
        return;
    }
    let mut buf = [0u8; 20];
    let mut count = 0usize;
    for slot in buf.iter_mut().rev() {
        if val == 0 {
            break;
        }
        *slot = b'0' + (val % 10).truncate_to::<u8>();
        val /= 10;
        count += 1;
    }
    if let Some(digits) = buf.get(buf.len().saturating_sub(count)..)
        && let Ok(s) = core::str::from_utf8(digits)
    {
        let _ = out.try_push_str(s);
    }
}

fn parse_timing_line(line: &str) -> Option<(u64, u64)> {
    let (left, right_all) = line.split_once("-->")?;
    let start_ms = parse_subtitle_ts(left.trim())?;
    let right_token = right_all.split_whitespace().next()?;
    let end_ms = parse_subtitle_ts(right_token)?;
    Some((start_ms, end_ms))
}

fn parse_subtitle_ts(ts: &str) -> Option<u64> {
    // Supports `HH:MM:SS,mmm`, `HH:MM:SS.mmm`, and WebVTT `MM:SS.mmm`.
    let (hms, ms_str) = match ts.split_once(',') {
        Some(pair) => pair,
        None => ts.split_once('.')?,
    };
    let ms = parse_millis_part(ms_str)?;
    let mut parts = hms.split(':');
    let first = parse_u64_digits(parts.next()?)?;
    let second = parse_u64_digits(parts.next()?)?;
    let (hours, mins, secs) = match parts.next() {
        Some(third_str) => {
            if parts.next().is_some() {
                return None;
            }
            (first, second, parse_u64_digits(third_str)?)
        }
        None => (0, first, second),
    };
    Some(
        hours
            .saturating_mul(3_600_000)
            .saturating_add(mins.saturating_mul(60_000))
            .saturating_add(secs.saturating_mul(1_000))
            .saturating_add(ms),
    )
}

fn parse_millis_part(s: &str) -> Option<u64> {
    if s.is_empty() || s.len() > 6 {
        return None;
    }
    let mut val: u64 = 0;
    let mut count: u32 = 0;
    for b in s.bytes() {
        if !b.is_ascii_digit() {
            return None;
        }
        if count < 3 {
            val = val * 10 + (b - b'0').widen_to::<u64>();
            count += 1;
        }
    }
    match count {
        1 => Some(val * 100),
        2 => Some(val * 10),
        3 => Some(val),
        _ => None,
    }
}

fn parse_u64_digits(s: &str) -> Option<u64> {
    if s.is_empty() || s.len() > 10 {
        return None;
    }
    let mut acc: u64 = 0;
    for b in s.bytes() {
        if !b.is_ascii_digit() {
            return None;
        }
        acc = acc.saturating_mul(10).saturating_add((b - b'0').widen_to::<u64>());
    }
    Some(acc)
}

fn append_stripped_cue_line(
    line: &str,
    out: &mut OwnString<SharedAlloc<'_>>,
    max_bytes: usize,
) {
    let mut in_tag = false;
    for ch in line.chars() {
        if out.len() >= max_bytes {
            break;
        }
        match ch {
            '<' => in_tag = true,
            '>' if in_tag => in_tag = false,
            _ if !in_tag => {
                if out.len().saturating_add(ch.len_utf8()) <= max_bytes {
                    let _ = out.try_push(ch);
                }
            }
            _ => {}
        }
    }
}

// ============================================================================
// 64-dim Perceptual Visual Descriptor (RGBA8 -> L2-normalized [f32; 64])
// ============================================================================

/// Compute a 64-dim L2-normalized perceptual feature descriptor from an RGBA8 frame:
/// - Dims `0..32`: 32-bin joint RGB color histogram (`4 R × 4 G × 2 B`).
/// - Dims `32..48`: 4×4 spatial grid mean luminance.
/// - Dims `48..64`: 16-bin signed Sobel edge orientation histogram over a 16×16 luminance grid.
///
/// Pure `#![no_std]`, zero heap allocations, zero manual indexed slice loops.
#[must_use]
pub fn visual_descriptor_rgba(width: u32, height: u32, rgba: &[u8]) -> Option<[f32; 64]> {
    if width == 0 || height == 0 {
        return None;
    }
    let w = width.widen_to::<usize>();
    let h = height.widen_to::<usize>();
    let row_bytes = w.checked_mul(4)?;
    let total_bytes = row_bytes.checked_mul(h)?;
    let pixels = rgba.get(..total_bytes)?;

    let mut color_hist = [0.0f32; 32];
    let mut spatial_sum = [0.0f32; 16];
    let mut spatial_cnt = [0u32; 16];
    let mut grid16_sum = [0.0f32; 256];
    let mut grid16_cnt = [0u32; 256];

    for (y, row) in pixels.chunks_exact(row_bytes).enumerate() {
        let sy4 = (y.saturating_mul(4)) / h;
        let sy16 = (y.saturating_mul(16)) / h;
        for (x, px) in row.chunks_exact(4).enumerate() {
            let Some(&[r, g, b, _a]) = px.first_chunk::<4>() else {
                continue;
            };
            let color_bin = ((r >> 6).widen_to::<usize>() * 8)
                + ((g >> 6).widen_to::<usize>() * 2)
                + (b >> 7).widen_to::<usize>();
            if let Some(slot) = color_hist.get_mut(color_bin) {
                *slot += 1.0;
            }

            // Rec.601 luma normalized to [0.0, 1.0].
            let luma = (0.299 * f32::from(r) + 0.587 * f32::from(g) + 0.114 * f32::from(b)) / 255.0;

            let sx4 = (x.saturating_mul(4)) / w;
            let idx4 = sy4 * 4 + sx4;
            if let (Some(s), Some(c)) = (spatial_sum.get_mut(idx4), spatial_cnt.get_mut(idx4)) {
                *s += luma;
                *c = c.saturating_add(1);
            }

            let sx16 = (x.saturating_mul(16)) / w;
            let idx16 = sy16 * 16 + sx16;
            if let (Some(s), Some(c)) = (grid16_sum.get_mut(idx16), grid16_cnt.get_mut(idx16)) {
                *s += luma;
                *c = c.saturating_add(1);
            }
        }
    }

    // Normalize 32-bin color histogram to unit L2 norm.
    l2_normalize_slice(&mut color_hist);

    // Compute 4×4 spatial mean luminance (scaled by 1/4 so max L2 norm is 1.0 while
    // preserving absolute brightness contrast between dark and bright images).
    let mut spatial_luma = [0.0f32; 16];
    for (dst, (&sum, &cnt)) in spatial_luma
        .iter_mut()
        .zip(spatial_sum.iter().zip(spatial_cnt.iter()))
    {
        if cnt > 0 {
            *dst = (sum / (cnt as f32)) * 0.25;
        }
    }

    // Compute 16×16 mean luminance grid for Sobel edge orientation extraction.
    let mut luma16 = [0.0f32; 256];
    for (dst, (&sum, &cnt)) in luma16
        .iter_mut()
        .zip(grid16_sum.iter().zip(grid16_cnt.iter()))
    {
        if cnt > 0 {
            *dst = sum / (cnt as f32);
        }
    }

    // Compute 16-bin signed Sobel edge orientation histogram over interior 14×14 cells.
    let mut edge_hist = [0.0f32; 16];
    let top_rows = luma16.chunks_exact(16);
    let mid_rows = luma16.get(16..).unwrap_or(&[]).chunks_exact(16);
    let bot_rows = luma16.get(32..).unwrap_or(&[]).chunks_exact(16);

    for ((top, mid), bot) in top_rows.zip(mid_rows).zip(bot_rows) {
        for ((t, m), b) in top.windows(3).zip(mid.windows(3)).zip(bot.windows(3)) {
            let (Some(&[tl, tc, tr]), Some(&[ml, _, mr]), Some(&[bl, bc, br])) =
                (t.first_chunk::<3>(), m.first_chunk::<3>(), b.first_chunk::<3>())
            else {
                continue;
            };
            let gx = (tr + 2.0 * mr + br) - (tl + 2.0 * ml + bl);
            let gy = (bl + 2.0 * bc + br) - (tl + 2.0 * tc + tr);
            let mag_sq = gx * gx + gy * gy;
            if mag_sq > 1e-8 {
                let mag = sqrt_f32(mag_sq);
                let bin = orientation_bin_16(gx, gy);
                if let Some(slot) = edge_hist.get_mut(bin) {
                    *slot += mag;
                }
            }
        }
    }

    // Scale edge histogram smoothly (flat images remain 0, textured images scale to <= 1.0).
    let edge_norm = sqrt_f32(edge_hist.iter().fold(0.0f32, |acc, &v| acc + v * v));
    let edge_denom = if edge_norm > 1.0 { edge_norm } else { 1.0 };
    for slot in edge_hist.iter_mut() {
        *slot /= edge_denom;
    }

    // Assemble the 64-dim vector and L2-normalize.
    let mut out = [0.0f32; 64];
    for (dst, &src) in out
        .iter_mut()
        .zip(color_hist.iter().chain(spatial_luma.iter()).chain(edge_hist.iter()))
    {
        *dst = src;
    }
    l2_normalize_slice(&mut out);
    Some(out)
}

/// Cosine similarity between two 64-dim perceptual descriptors.
#[must_use]
pub fn cosine_similarity(a: &[f32; 64], b: &[f32; 64]) -> f32 {
    let (dot, na, nb) = a.iter().zip(b.iter()).fold((0.0f32, 0.0f32, 0.0f32), |(d, sa, sb), (&x, &y)| {
        (d + x * y, sa + x * x, sb + y * y)
    });
    let denom = sqrt_f32(na * nb);
    if denom > 1e-12 { dot / denom } else { 0.0 }
}

fn l2_normalize_slice(slice: &mut [f32]) {
    let sum_sq = slice.iter().fold(0.0f32, |acc, &v| acc + v * v);
    if sum_sq > 1e-12 {
        let inv = 1.0 / sqrt_f32(sum_sq);
        for v in slice.iter_mut() {
            *v *= inv;
        }
    }
}

/// Exact `#![no_std]` square root via bit-level initial guess + 4 Newton-Raphson iterations.
fn sqrt_f32(x: f32) -> f32 {
    if x <= 0.0 {
        return 0.0;
    }
    let mut y = f32::from_bits((x.to_bits() >> 1) + (0x3F80_0000 >> 1));
    y = 0.5 * (y + x / y);
    y = 0.5 * (y + x / y);
    y = 0.5 * (y + x / y);
    y = 0.5 * (y + x / y);
    y
}

/// Map gradient vector `(gx, gy)` to one of 16 equal 22.5° signed orientation bins (`0..16`).
fn orientation_bin_16(gx: f32, gy: f32) -> usize {
    // tan(22.5°) = sqrt(2) - 1, tan(67.5°) = sqrt(2) + 1.
    const TAN_22_5: f32 = 0.414_213_56;
    const TAN_67_5: f32 = 2.414_213_6;

    let ax = if gx < 0.0 { -gx } else { gx };
    let ay = if gy < 0.0 { -gy } else { gy };
    let sector = if ay < TAN_22_5 * ax {
        0
    } else if ay < ax {
        1
    } else if ay < TAN_67_5 * ax {
        2
    } else {
        3
    };

    match (gx >= 0.0, gy >= 0.0) {
        (true, true) => sector,
        (false, true) => 7 - sector,
        (false, false) => 8 + sector,
        (true, false) => 15 - sector,
    }
}

// ============================================================================
// Shared UTF-8 / UTF-16BE helpers
// ============================================================================

fn trim_ws_bytes(mut bytes: &[u8]) -> &[u8] {
    while let Some((&b, tail)) = bytes.split_first() {
        if b.is_ascii_whitespace() || b == 0 {
            bytes = tail;
        } else {
            break;
        }
    }
    while let Some((&b, init)) = bytes.split_last() {
        if b.is_ascii_whitespace() || b == 0 {
            bytes = init;
        } else {
            break;
        }
    }
    bytes
}

fn append_lossy_utf8_bounded(
    bytes: &[u8],
    out: &mut OwnString<SharedAlloc<'_>>,
    max_bytes: usize,
) {
    if let Ok(s) = core::str::from_utf8(bytes) {
        for ch in s.chars() {
            if ch == '\0' {
                continue;
            }
            if out.len().saturating_add(ch.len_utf8()) > max_bytes {
                break;
            }
            let _ = out.try_push(ch);
        }
        return;
    }
    for &b in bytes {
        if b == 0 {
            continue;
        }
        let ch = char::from(b);
        if out.len().saturating_add(ch.len_utf8()) > max_bytes {
            break;
        }
        let _ = out.try_push(ch);
    }
}

fn append_utf16be_bounded(
    bytes: &[u8],
    out: &mut OwnString<SharedAlloc<'_>>,
    max_bytes: usize,
) {
    let trimmed = bytes.strip_prefix(&[0xFE, 0xFF]).unwrap_or(bytes);
    let mut chunks = trimmed.chunks_exact(2);
    while let Some(pair) = chunks.next() {
        let Some(&[hi, lo]) = pair.first_chunk::<2>() else {
            break;
        };
        let unit = u16::from_be_bytes([hi, lo]);
        if unit == 0 {
            continue;
        }
        let ch = if (0xD800..=0xDBFF).contains(&unit) {
            if let Some(next_pair) = chunks.next()
                && let Some(&[lhi, llo]) = next_pair.first_chunk::<2>()
            {
                let low = u16::from_be_bytes([lhi, llo]);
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
        if out.len().saturating_add(ch.len_utf8()) > max_bytes {
            break;
        }
        let _ = out.try_push(ch);
    }
}
