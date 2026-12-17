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

use blaze_deflate::{Limits as DeflateLimits, MAX_RATIO, Why, unzlib};
use blaze_int::Int;
use blaze_memchr::{memchr, memmem};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith, FixedString, FixedVec, LinearGuard, SharedAlloc, String as OwnString};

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
/// Cap scans of padded, NUL-filled or invalid container text before decoding.
const MAX_TAG_INPUT: usize = 8 * MAX_TAG_BYTES;

/// Maximum decompressed bytes for a single PNG `zTXt`/`iTXt` chunk.
const MAX_PNG_TEXT_DECODED: usize = 64 * 1024;

/// Maximum text bytes kept per subtitle cue.
const MAX_CUE_TEXT_BYTES: usize = 2_048;
const MAX_SUBTITLE_BYTES: usize = 8 << 20;
const MAX_SUBTITLE_LINE: usize = 64 << 10;
const MAX_CUES: usize = 8_192;

/// Typed error for malformed or unsupported media containers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MediaError {
    TooShort,
    InvalidSignature,
    MalformedHeader,
    BoxLimitExceeded,
    DecompressFailed,
    InvalidDimensions,
    AllocationFailed(blaze_own::AllocFailure),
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
#[derive(Debug)]
#[blaze::linear]
pub struct ImageMetadata<'a> {
    pub width: u32,
    pub height: u32,
    pub text_entries: Vec<TextEntry<'a>>,
}

impl<'a> DropWith<Alloc<'a>> for ImageMetadata<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.text_entries.drop_with(alloc);
    }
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
    extract_video_prefix(data, data.len().widen_to::<u64>(), alloc)
}

/// Extract metadata from a bounded read of a video or aligned movie box.
/// The full length bounds declared sizes even when only a prefix is resident.
pub fn extract_video_prefix<'a>(
    data: &[u8],
    full_len: u64,
    alloc: SharedAlloc<'a>,
) -> Result<MediaMetadata<'a>, MediaError> {
    let input = Prefix::new(data, full_len)?;
    if data.starts_with(&[0x1A, 0x45, 0xDF, 0xA3]) {
        webm_metadata(input, alloc)
    } else {
        mp4_metadata(input, alloc)
    }
}

/// Detect and extract metadata from PNG or JPEG image bytes.
pub fn extract_image_metadata<'a>(
    data: &[u8],
    alloc: SharedAlloc<'a>,
) -> Result<LinearGuard<ImageMetadata<'a>, impl FnOnce(ImageMetadata<'a>) + use<'a>>, MediaError> {
    extract_image_prefix(data, data.len().widen_to::<u64>(), alloc)
}

/// Extract image metadata from a bounded read, validating chunks against the file size.
pub fn extract_image_prefix<'a>(
    data: &[u8],
    full_len: u64,
    alloc: SharedAlloc<'a>,
) -> Result<LinearGuard<ImageMetadata<'a>, impl FnOnce(ImageMetadata<'a>) + use<'a>>, MediaError> {
    let input = Prefix::new(data, full_len)?;
    let mut entries = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc.local()));
    let (width, height) = if data.starts_with(&PNG_SIGNATURE) {
        extract_png_metadata(input.skip(8)?, &mut entries, alloc)?
    } else if data.starts_with(&[0xFF, 0xD8]) {
        extract_jpeg_metadata(input.skip(2)?, &mut entries, alloc)?
    } else {
        return Err(MediaError::InvalidSignature);
    };
    let width = width.filter(|&w| w > 0).ok_or(MediaError::MalformedHeader)?;
    let height = height.filter(|&h| h > 0).ok_or(MediaError::MalformedHeader)?;
    let image = ImageMetadata { width, height, text_entries: LinearGuard::dismiss(entries) };
    Ok(LinearGuard::new(image, move |img| img.drop_with(alloc.local())))
}

/// Resident bytes and logical size of a single container or remaining sibling list.
#[derive(Clone, Copy)]
struct Prefix<'d> {
    bytes: &'d [u8],
    len: u64,
}

impl<'d> Prefix<'d> {
    fn new(bytes: &'d [u8], len: u64) -> Result<Self, MediaError> {
        if bytes.len().widen_to::<u64>() > len {
            return Err(MediaError::MalformedHeader);
        }
        Ok(Self { bytes, len })
    }

    fn partial(self) -> bool {
        self.bytes.len().widen_to::<u64>() < self.len
    }

    fn split(self, len: u64) -> Result<(Self, Self), MediaError> {
        let remaining = self.len.checked_sub(len).ok_or(MediaError::MalformedHeader)?;
        let resident = len.min(self.bytes.len().widen_to::<u64>())
            .narrow::<usize>().map_err(|_| MediaError::MalformedHeader)?;
        let (head, tail) = self.bytes.split_at_checked(resident).ok_or(MediaError::MalformedHeader)?;
        Ok((Self { bytes: head, len }, Self { bytes: tail, len: remaining }))
    }

    fn skip(self, len: u64) -> Result<Self, MediaError> {
        self.split(len).map(|(_, tail)| tail)
    }
}

// ============================================================================
// ISO BMFF (MP4 / MOV / M4V / M4A)
// ============================================================================

#[derive(Clone, Copy)]
struct BmffFrame<'d> {
    rest: Prefix<'d>,
    parent_fourcc: [u8; 4],
}

// Full returns the rejected frame and the fixed stack capacity. Neither the
// borrowed frame nor its contents are part of the public limit diagnostic.
fn box_depth_limit<T>(blaze_own::Full { .. }: blaze_own::Full<T>) -> MediaError {
    MediaError::BoxLimitExceeded
}

/// Extract metadata from an ISO BMFF (MP4 / MOV / M4V / M4A) byte slice.
pub fn extract_mp4_metadata<'a>(
    data: &[u8],
    alloc: SharedAlloc<'a>,
) -> Result<MediaMetadata<'a>, MediaError> {
    mp4_metadata(Prefix::new(data, data.len().widen_to::<u64>())?, alloc)
}

fn mp4_metadata<'a>(
    data: Prefix<'_>,
    alloc: SharedAlloc<'a>,
) -> Result<MediaMetadata<'a>, MediaError> {
    if data.bytes.len() < 8 {
        return Err(MediaError::TooShort);
    }

    let mut meta = MediaMetadata::empty();
    let mut stack = FixedVec::<BmffFrame<'_>, MAX_BOX_DEPTH>::new();
    stack.push(BmffFrame { rest: data, parent_fourcc: [0; 4] })
        .map_err(box_depth_limit)?;

    let mut boxes_visited: usize = 0;
    let mut saw_valid_top_box = false;

    while let Some(mut frame) = stack.pop() {
        if frame.rest.bytes.is_empty() {
            continue;
        }
        let Some((fourcc, body, remaining)) = parse_next_bmff_box(frame.rest)? else {
            continue;
        };
        let payload = body.bytes;
        if stack.is_empty() && is_known_top_bmff_box(fourcc) {
            saw_valid_top_box = true;
        }
        // Keep even empty parent frames while descending so the stack measures depth.
        frame.rest = remaining;
        stack.push(frame).map_err(box_depth_limit)?;

        boxes_visited += 1;
        if boxes_visited > MAX_BOX_COUNT {
            return Err(MediaError::BoxLimitExceeded);
        }

        let children = match &fourcc {
            b"meta" => unwrap_meta_box(body),
            b"moov" | b"trak" | b"mdia" | b"minf" | b"stbl" | b"udta" | b"ilst" => Some(body),
            tag if &frame.parent_fourcc == b"ilst" && is_ilst_tag(*tag) => Some(body),
            _ => None,
        };
        if let Some(rest) = children.filter(|child| !child.bytes.is_empty()) {
            stack.push(BmffFrame { rest, parent_fourcc: fourcc })
                .map_err(box_depth_limit)?;
        }

        match &fourcc {
            b"mvhd" => parse_mvhd(payload, &mut meta),
            b"tkhd" => parse_tkhd(payload, &mut meta),
            b"stsd" => parse_stsd(body, &mut meta, &mut boxes_visited)?,
            b"data" if !body.partial() && is_ilst_tag(frame.parent_fourcc) => {
                parse_ilst_data(frame.parent_fourcc, payload, alloc, &mut meta)?;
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

/// Read a complete fixed-width field without computing an unchecked end offset.
fn field<const N: usize>(input: &[u8], offset: usize) -> Option<[u8; N]> {
    match input.get(offset..)?.get(..N)?.try_into() {
        Ok(bytes) => Some(bytes),
        Err(_) => None,
    }
}

fn parse_next_bmff_box<'d>(
    input: Prefix<'d>,
) -> Result<Option<([u8; 4], Prefix<'d>, Prefix<'d>)>, MediaError> {
    if input.bytes.len() < 8 && input.len >= 8 {
        return Ok(None);
    }
    let size32 = u32::from_be_bytes(field(input.bytes, 0).ok_or(MediaError::MalformedHeader)?);
    let fourcc = field(input.bytes, 4).ok_or(MediaError::MalformedHeader)?;
    let (header_len, total_size) = match size32 {
        0 => (8, input.len),
        1 if input.bytes.len() < 16 && input.len >= 16 => return Ok(None),
        1 => {
            let size64 = u64::from_be_bytes(field(input.bytes, 8).ok_or(MediaError::MalformedHeader)?);
            (16, size64)
        }
        n => (8, u64::from(n)),
    };
    let (box_bytes, remaining) = input.split(total_size)?;
    Ok(Some((fourcc, box_bytes.skip(header_len)?, remaining)))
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

fn unwrap_meta_box(payload: Prefix<'_>) -> Option<Prefix<'_>> {
    // ISO BMFF `meta` is a FullBox (4-byte version+flags followed by child boxes).
    // QuickTime `meta` sometimes omits the 4-byte version+flags header.
    for offset in [4, 0] {
        let Ok(children) = payload.skip(offset) else {
            continue;
        };
        let Some(tag) = field::<4>(children.bytes, 4) else {
            continue;
        };
        if tag.iter().all(|&b| b.is_ascii_graphic() || b == b' ' || b == 0xA9) {
            return Some(children);
        }
    }
    None
}

// Both halves convert exactly, so only their sum rounds.
fn ticks_f64(ticks: u64) -> f64 {
    let [a, b, c, d, e, f, g, h] = ticks.to_le_bytes();
    let lo = u32::from_le_bytes([a, b, c, d]);
    let hi = u32::from_le_bytes([e, f, g, h]);
    f64::from(hi) * 4_294_967_296.0 + f64::from(lo)
}

fn parse_mvhd(payload: &[u8], meta: &mut MediaMetadata<'_>) {
    let Some(&version) = payload.first() else {
        return;
    };
    let (timescale, duration) = match version {
        0 => {
            let (Some(ts), Some(dur)) = (field(payload, 12), field(payload, 16)) else {
                return;
            };
            (u32::from_be_bytes(ts), u32::from_be_bytes(dur).widen_to::<u64>())
        }
        1 => {
            let (Some(ts), Some(dur)) = (field(payload, 20), field(payload, 24)) else {
                return;
            };
            (u32::from_be_bytes(ts), u64::from_be_bytes(dur))
        }
        _ => return,
    };
    if timescale > 0 {
        meta.duration_secs = Some(ticks_f64(duration) / f64::from(timescale));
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
    let (Some(width), Some(height)) = (field(payload, offset), field(payload, offset + 4)) else {
        return;
    };
    let w = u32::from_be_bytes(width) >> 16;
    let h = u32::from_be_bytes(height) >> 16;
    if w > 0 && h > 0 && meta.width.is_none() {
        meta.width = Some(w);
        meta.height = Some(h);
    }
}

fn parse_stsd(
    payload: Prefix<'_>,
    meta: &mut MediaMetadata<'_>,
    boxes_visited: &mut usize,
) -> Result<(), MediaError> {
    let mut rest = payload.skip(8)?;
    let Some(count) = field(payload.bytes, 4) else {
        return Ok(());
    };
    let entry_count = u32::from_be_bytes(count);
    if entry_count > 64 {
        return Err(MediaError::BoxLimitExceeded);
    }

    for _ in 0..entry_count {
        let Some((codec_tag, entry, remaining)) = parse_next_bmff_box(rest)? else {
            break;
        };
        if *boxes_visited >= MAX_BOX_COUNT {
            return Err(MediaError::BoxLimitExceeded);
        }
        *boxes_visited += 1;
        let entry_payload = entry.bytes;
        rest = remaining;

        if let Some(vcodec) = classify_bmff_video_codec(codec_tag) {
            if meta.video_codec.is_none() {
                meta.video_codec = Some(vcodec);
            }
            // VisualSampleEntry: 6 reserved + 2 data_ref_idx + 16 pre_defined/reserved = 24 bytes
            // followed by width(u16 BE) + height(u16 BE).
            if meta.width.is_none() {
                let (Some(width), Some(height)) = (field(entry_payload, 24), field(entry_payload, 26)) else {
                    continue;
                };
                let w = u16::from_be_bytes(width).widen_to::<u32>();
                let h = u16::from_be_bytes(height).widen_to::<u32>();
                if w > 0 && h > 0 {
                    meta.width = Some(w);
                    meta.height = Some(h);
                }
            }
        } else if meta.audio_codec.is_none() {
            meta.audio_codec = classify_bmff_audio_codec(codec_tag);
        }
    }
    Ok(())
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
) -> Result<(), MediaError> {
    // `data` box: 4-byte type indicator (1 = UTF-8, 2 = UTF-16BE) + 4-byte locale + value bytes.
    let (Some(kind), Some(value_bytes)) = (field(payload, 0), payload.get(8..)) else {
        return Ok(());
    };
    if value_bytes.len() > MAX_TAG_INPUT {
        return Ok(());
    }
    let mut out = OwnString::new_in(alloc);
    match u32::from_be_bytes(kind) {
        0 | 1 => append_lossy_utf8_bounded(value_bytes, &mut out, MAX_TAG_BYTES)?,
        2 => {
            let trimmed = value_bytes.strip_prefix(&[0xFE, 0xFF]).unwrap_or(value_bytes);
            crate::append_bounded(crate::utf16be(trimmed), &mut out, MAX_TAG_BYTES)
                .map_err(MediaError::AllocationFailed)?;
        }
        _ => return Ok(()),
    }
    if out.is_empty() {
        return Ok(());
    }

    match parent_fourcc {
        [0xA9, b'n', b'a', b'm'] if meta.title.is_none() => meta.title = Some(out),
        [0xA9, b'A', b'R', b'T'] if meta.artist.is_none() => meta.artist = Some(out),
        [0xA9, b'c', b'm', b't'] if meta.comment.is_none() => meta.comment = Some(out),
        [0xA9, b'a', b'l', b'b'] if meta.album.is_none() => meta.album = Some(out),
        [b'd', b'e', b's', b'c'] if meta.description.is_none() => meta.description = Some(out),
        _ => {}
    }
    Ok(())
}

// ============================================================================
// EBML / Matroska / WebM
// ============================================================================

#[derive(Clone, Copy)]
struct EbmlFrame<'d> {
    rest: Prefix<'d>,
}

/// Extract metadata from a WebM / Matroska (EBML) byte slice.
pub fn extract_webm_metadata<'a>(
    data: &[u8],
    alloc: SharedAlloc<'a>,
) -> Result<MediaMetadata<'a>, MediaError> {
    webm_metadata(Prefix::new(data, data.len().widen_to::<u64>())?, alloc)
}

fn webm_metadata<'a>(
    data: Prefix<'_>,
    alloc: SharedAlloc<'a>,
) -> Result<MediaMetadata<'a>, MediaError> {
    if !data.bytes.starts_with(&[0x1A, 0x45, 0xDF, 0xA3]) {
        return Err(MediaError::InvalidSignature);
    }

    let mut meta = MediaMetadata::empty();
    let mut stack = FixedVec::<EbmlFrame<'_>, MAX_BOX_DEPTH>::new();
    stack.push(EbmlFrame { rest: data }).map_err(box_depth_limit)?;

    let mut timestamp_scale_ns: u64 = 1_000_000;
    let mut raw_duration: Option<f64> = None;
    let mut elements_visited: usize = 0;

    while let Some(mut frame) = stack.pop() {
        if frame.rest.bytes.is_empty() {
            continue;
        }
        let Some((id, body, remaining)) = parse_next_ebml_element(frame.rest)? else {
            continue;
        };
        let payload = body.bytes;
        frame.rest = remaining;
        stack.push(frame).map_err(box_depth_limit)?;

        elements_visited += 1;
        if elements_visited > MAX_BOX_COUNT {
            return Err(MediaError::BoxLimitExceeded);
        }

        match id {
            // Segment, Info, Tracks, TrackEntry, Video
            0x1853_8067 | 0x1549_A966 | 0x1654_AE6B | 0xAE | 0xE0 => {
                if !payload.is_empty() {
                    stack.push(EbmlFrame { rest: body }).map_err(box_depth_limit)?;
                }
            }
            _ if body.partial() => {}
            // TimestampScale
            0x002A_D7B1 => {
                if let Some(scale) = parse_ebml_uint(payload).filter(|&scale| scale > 0) {
                    timestamp_scale_ns = scale;
                }
            }
            // Duration (f32 or f64 BE)
            0x4489 => {
                let dur = parse_ebml_float(payload).ok_or(MediaError::MalformedHeader)?;
                if !dur.is_finite() || dur < 0.0 {
                    return Err(MediaError::MalformedHeader);
                }
                raw_duration = Some(dur);
            }
            // Title (UTF-8)
            0x7BA9 => {
                if meta.title.is_none() && payload.len() <= MAX_TAG_INPUT {
                    let mut s = OwnString::new_in(alloc);
                    append_lossy_utf8_bounded(payload, &mut s, MAX_TAG_BYTES)?;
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
            // PixelWidth / PixelHeight
            0xB0 | 0xBA => {
                let dimension = if id == 0xB0 { &mut meta.width } else { &mut meta.height };
                if dimension.is_none() {
                    *dimension = parse_ebml_uint(payload)
                        .filter(|&value| value > 0)
                        .and_then(|value| value.narrow::<u32>().ok());
                }
            }
            _ => {}
        }
    }

    if let Some(dur) = raw_duration {
        let secs = dur * (ticks_f64(timestamp_scale_ns) / 1_000_000_000.0);
        if !secs.is_finite() {
            return Err(MediaError::MalformedHeader);
        }
        meta.duration_secs = Some(secs);
    }

    Ok(meta)
}

fn parse_next_ebml_element<'d>(
    input: Prefix<'d>,
) -> Result<Option<(u32, Prefix<'d>, Prefix<'d>)>, MediaError> {
    let id_first = input.bytes.first().ok_or(MediaError::MalformedHeader)?;
    let id_width = u64::from(id_first.leading_zeros()) + 1;
    if id_width > 4 || input.len <= id_width {
        return Err(MediaError::MalformedHeader);
    }
    let (id_bytes, after_id) = input.split(id_width)?;
    let Some(&first) = after_id.bytes.first() else {
        return Ok(None);
    };
    if first == 0 {
        return Err(MediaError::MalformedHeader);
    }
    let width = u64::from(first.leading_zeros()) + 1;
    let (size, body) = after_id.split(width)?;
    if size.partial() {
        return Ok(None);
    }
    let id = id_bytes.bytes.iter().fold(0u32, |acc, &b| (acc << 8) | u32::from(b));
    let unknown_sentinel = (1u64 << (7 * width)) - 1;
    let val = size.bytes.iter().fold(0u64, |acc, &b| (acc << 8) | u64::from(b)) & unknown_sentinel;
    let (payload, remaining) = body.split(if val == unknown_sentinel { body.len } else { val })?;
    Ok(Some((id, payload, remaining)))
}

fn parse_ebml_uint(bytes: &[u8]) -> Option<u64> {
    if bytes.is_empty() || bytes.len() > 8 {
        return None;
    }
    Some(bytes.iter().fold(0u64, |acc, &b| (acc << 8) | b.widen_to::<u64>()))
}

fn parse_ebml_float(bytes: &[u8]) -> Option<f64> {
    match bytes.len() {
        4 => Some(f64::from(f32::from_be_bytes(field(bytes, 0)?))),
        8 => Some(f64::from_be_bytes(field(bytes, 0)?)),
        _ => None,
    }
}

// ============================================================================
// PNG metadata extractor
// ============================================================================

const PNG_SIGNATURE: [u8; 8] = [137, 80, 78, 71, 13, 10, 26, 10];

/// Extract dimensions and text metadata (`tEXt`, `iTXt`, `zTXt`) from a PNG byte slice.
fn extract_png_metadata<'a>(
    mut rest: Prefix<'_>,
    text_entries: &mut Vec<TextEntry<'a>>,
    alloc: SharedAlloc<'a>,
) -> Result<(Option<u32>, Option<u32>), MediaError> {
    let mut width: Option<u32> = None;
    let mut height: Option<u32> = None;
    // blaze_deflate::unzlib requires a stored-allocator output vector.
    let mut inflated = blaze_own::Vec::new_in(alloc);

    let mut inflations = 0;
    for index in 0..MAX_IMAGE_CHUNKS {
        let (header, after_hdr) = rest.split(8)?;
        if header.partial() {
            return Ok((width, height));
        }
        let length = field(header.bytes, 0).ok_or(MediaError::MalformedHeader)?;
        let chunk_type = field::<4>(header.bytes, 4).ok_or(MediaError::MalformedHeader)?;
        let chunk_len = u32::from_be_bytes(length);
        if chunk_len > 0x7fff_ffff
            || (index == 0) != (&chunk_type == b"IHDR")
            || (&chunk_type == b"IHDR" && chunk_len != 13)
            || (&chunk_type == b"IEND" && chunk_len != 0)
        {
            return Err(MediaError::MalformedHeader);
        }
        let (chunk, after_payload) = after_hdr.split(u64::from(chunk_len))?;
        let (crc, remaining) = after_payload.split(4)?;
        if chunk.partial() || crc.partial() {
            return Ok((width, height));
        }
        rest = remaining;
        let payload = chunk.bytes;

        match &chunk_type {
            b"IHDR" => {
                let w = u32::from_be_bytes(field(payload, 0).ok_or(MediaError::MalformedHeader)?);
                let h = u32::from_be_bytes(field(payload, 4).ok_or(MediaError::MalformedHeader)?);
                if !(1..=0x7fff_ffff).contains(&w) || !(1..=0x7fff_ffff).contains(&h) {
                    return Err(MediaError::InvalidDimensions);
                }
                width = Some(w);
                height = Some(h);
            }
            b"tEXt" | b"zTXt" | b"iTXt"
                if text_entries.len() < MAX_TEXT_ENTRIES && payload.len() <= 2 * MAX_PNG_TEXT_DECODED => {
                let Some((kw, compressed, value)) = png_text(chunk_type, payload) else {
                    continue;
                };
                let text = if compressed {
                    // Count attempts, including empty or over-budget results.
                    if inflations >= MAX_TEXT_ENTRIES {
                        return Err(MediaError::BoxLimitExceeded);
                    }
                    inflations += 1;
                    inflated.clear();
                    let limits = DeflateLimits {
                        most_out: MAX_PNG_TEXT_DECODED.widen_to::<u64>(),
                        most_ratio: MAX_RATIO,
                        most_header: 0,
                    };
                    if let Err(error) = unzlib(value, limits, alloc, &mut inflated) {
                        // The decode budget applies independently to each text chunk.
                        if matches!(error.why, Why::OutputOver { .. } | Why::RatioOver { .. }) {
                            continue;
                        }
                        if let Why::Alloc(cause) = error.why {
                            return Err(MediaError::AllocationFailed(cause));
                        }
                        return Err(MediaError::DecompressFailed);
                    }
                    inflated.as_slice()
                } else {
                    value
                };
                push_text_entry(text_entries, kw, text, alloc)?;
            }
            b"IEND" => return Ok((width, height)),
            _ => {}
        }
    }

    Err(MediaError::BoxLimitExceeded)
}

fn png_text(kind: [u8; 4], payload: &[u8]) -> Option<(&[u8], bool, &[u8])> {
    let mut fields = payload.splitn(2, |&byte| byte == 0);
    let keyword = fields.next()?;
    let value = fields.next()?;
    match &kind {
        b"tEXt" => Some((keyword, false, value)),
        b"zTXt" => Some((keyword, true, value.strip_prefix(b"\0")?)),
        b"iTXt" => {
            let (&flag, rest) = value.split_first()?;
            let (&method, rest) = rest.split_first()?;
            if flag != 0 && (flag != 1 || method != 0) {
                return None;
            }
            // Skip language and translated keyword, preserving any NULs in the stream.
            let text = rest.splitn(3, |&byte| byte == 0).nth(2)?;
            Some((keyword, flag == 1, text))
        }
        _ => None,
    }
}

// ============================================================================
// JPEG metadata extractor
// ============================================================================

const XMP_HEADER: &[u8] = b"http://ns.adobe.com/xap/1.0/\0";

/// Extract dimensions (`SOF0`/`SOF2`), comments (`COM`), and XMP (`APP1`) metadata from JPEG bytes.
fn extract_jpeg_metadata<'a>(
    mut rest: Prefix<'_>,
    text_entries: &mut Vec<TextEntry<'a>>,
    alloc: SharedAlloc<'a>,
) -> Result<(Option<u32>, Option<u32>), MediaError> {
    let mut width: Option<u32> = None;
    let mut height: Option<u32> = None;
    let mut fill_budget = 64 * 1024usize;

    for _ in 0..MAX_IMAGE_CHUNKS {
        if rest.bytes.is_empty() && rest.partial() {
            return Ok((width, height));
        }
        if !rest.bytes.starts_with(&[0xFF]) {
            return Err(MediaError::MalformedHeader);
        }
        while rest.bytes.starts_with(&[0xFF]) {
            fill_budget = fill_budget.checked_sub(1).ok_or(MediaError::BoxLimitExceeded)?;
            rest = rest.skip(1)?;
        }
        let (code, after_marker) = rest.split(1)?;
        let Some(&marker) = code.bytes.first() else {
            return Ok((width, height));
        };
        rest = after_marker;

        match marker {
            0x00 | 0xD8 => return Err(MediaError::MalformedHeader),
            0x01 | 0xD0..=0xD7 => continue,
            0xD9 => return Ok((width, height)),
            _ => {}
        }

        let (size, _) = rest.split(2)?;
        if size.partial() {
            return Ok((width, height));
        }
        let length = field(size.bytes, 0).ok_or(MediaError::MalformedHeader)?;
        let (segment, next_rest) = rest.split(u64::from(u16::from_be_bytes(length)))?;
        let body = segment.skip(2)?;
        if body.partial() || marker == 0xDA {
            return Ok((width, height));
        }
        let payload = body.bytes;
        rest = next_rest;

        match marker {
            // SOF0 (baseline), SOF1 (extended sequential), SOF2 (progressive)
            0xC0 | 0xC1 | 0xC2 => {
                let h = u16::from_be_bytes(field(payload, 1).ok_or(MediaError::MalformedHeader)?);
                let w = u16::from_be_bytes(field(payload, 3).ok_or(MediaError::MalformedHeader)?);
                if h == 0 || w == 0 {
                    return Err(MediaError::InvalidDimensions);
                }
                width = Some(u32::from(w));
                height = Some(u32::from(h));
            }
            // COM (comment)
            0xFE if text_entries.len() < MAX_TEXT_ENTRIES => {
                push_text_entry(text_entries, b"comment", payload, alloc)?;
            }
            // APP1 (check for XMP packet)
            0xE1 if text_entries.len() < MAX_TEXT_ENTRIES => {
                if let Some(xmp) = payload.strip_prefix(XMP_HEADER) {
                    extract_xmp_text(xmp, text_entries, alloc)?;
                }
            }
            _ => {}
        }
    }

    Err(MediaError::BoxLimitExceeded)
}

fn extract_xmp_text<'a>(
    xmp: &[u8],
    out: &mut Vec<TextEntry<'a>>,
    alloc: SharedAlloc<'a>,
) -> Result<(), MediaError> {
    let initial_len = out.len();
    const TAGS: [(&[u8], &[u8], &[u8]); 3] = [
        (b"dc:title", b"<dc:title", b"</dc:title"),
        (b"dc:description", b"<dc:description", b"</dc:description"),
        (b"dc:subject", b"<dc:subject", b"</dc:subject"),
    ];
    for (tag, open, close) in TAGS {
        for body in xml_tag_values(xmp, open, close).take(16) {
            if out.len() >= MAX_TEXT_ENTRIES {
                return Ok(());
            }
            let before_count = out.len();
            push_xml_items(body, tag, out, alloc)?;
            if out.len() == before_count {
                push_xml_decoded_entry(out, tag, body, alloc)?;
            }
        }
    }
    if out.len() == initial_len {
        push_xml_items(xmp, b"rdf:li", out, alloc)?;
    }
    Ok(())
}

fn push_xml_items<'a>(
    xml: &[u8],
    keyword: &[u8],
    out: &mut Vec<TextEntry<'a>>,
    alloc: SharedAlloc<'a>,
) -> Result<(), MediaError> {
    for body in xml_tag_values(xml, b"<rdf:li", b"</rdf:li").take(32) {
        if out.len() >= MAX_TEXT_ENTRIES {
            break;
        }
        push_xml_decoded_entry(out, keyword, body, alloc)?;
    }
    Ok(())
}

fn xml_tag_values<'d>(
    mut xml: &'d [u8],
    open: &'static [u8],
    close: &'static [u8],
) -> impl Iterator<Item = &'d [u8]> {
    core::iter::from_fn(move || {
        let start = memmem::find(xml, open)?;
        let after_open = xml.get(start..)?.strip_prefix(open)?;
        let body_start = after_open.get(memchr(b'>', after_open)?.checked_add(1)?..)?;
        let end = memmem::find(body_start, close)?;
        xml = body_start.get(end..)?.strip_prefix(close)?;
        body_start.get(..end)
    })
}

fn push_xml_decoded_entry<'a>(
    out: &mut Vec<TextEntry<'a>>,
    keyword: &[u8],
    raw: &[u8],
    alloc: SharedAlloc<'a>,
) -> Result<(), MediaError> {
    let trimmed = trim_ws_bytes(raw);
    if trimmed.is_empty() {
        return Ok(());
    }
    let mut kw = OwnString::new_in(alloc);
    append_lossy_utf8_bounded(keyword, &mut kw, 128)?;
    let mut text = OwnString::new_in(alloc);
    decode_xml_entities_bounded(trimmed, &mut text, MAX_TAG_BYTES)?;
    if !kw.is_empty() && !text.is_empty() {
        with alloc = alloc.local() {
            out.try_push(TextEntry { keyword: kw, text })
                .map_err(|refused| MediaError::AllocationFailed(refused.why))?;
        }
    }
    Ok(())
}

fn decode_xml_entities_bounded(
    mut rest: &[u8],
    out: &mut OwnString<SharedAlloc<'_>>,
    max_bytes: usize,
) -> Result<(), MediaError> {
    const ENTITIES: [(&[u8], char); 5] = [
        (b"&amp;", '&'), (b"&lt;", '<'), (b"&gt;", '>'), (b"&quot;", '"'), (b"&apos;", '\''),
    ];
    while let Some((&b, tail)) = rest.split_first() {
        if out.len() >= max_bytes {
            break;
        }
        let decoded = if b == b'&' {
            ENTITIES.iter().find_map(|&(entity, ch)| rest.strip_prefix(entity).map(|r| (ch, r)))
        } else if b >= 0x80 {
            // Validate only the next scalar, avoiding repeated scans of the entire XMP tail.
            let width = b.leading_ones().widen_to::<usize>();
            rest.get(..width).and_then(|bytes| match core::str::from_utf8(bytes) {
                Ok(s) => s.chars().next().zip(rest.get(width..)),
                Err(_) => None,
            })
        } else {
            None
        };
        let (ch, remaining) = decoded.unwrap_or((char::from(b), tail));
        rest = remaining;
        if out.len().saturating_add(ch.len_utf8()) > max_bytes {
            break;
        }
        out.try_push(ch).map_err(MediaError::AllocationFailed)?;
    }
    Ok(())
}

fn push_text_entry<'a>(
    out: &mut Vec<TextEntry<'a>>,
    keyword: &[u8],
    value: &[u8],
    alloc: SharedAlloc<'a>,
) -> Result<(), MediaError> {
    let kw_trim = trim_ws_bytes(keyword);
    let val_trim = trim_ws_bytes(value);
    if kw_trim.is_empty() || val_trim.is_empty() {
        return Ok(());
    }
    let mut kw = OwnString::new_in(alloc);
    append_lossy_utf8_bounded(kw_trim, &mut kw, 128)?;
    let mut text = OwnString::new_in(alloc);
    append_lossy_utf8_bounded(val_trim, &mut text, MAX_TAG_BYTES)?;
    if !kw.is_empty() && !text.is_empty() {
        with alloc = alloc.local() {
            out.try_push(TextEntry { keyword: kw, text })
                .map_err(|refused| MediaError::AllocationFailed(refused.why))?;
        }
    }
    Ok(())
}

// ============================================================================
// SRT / WebVTT subtitle & transcript parser
// ============================================================================

/// Parse timed cues from an SRT or WebVTT subtitle/transcript byte buffer.
/// Accept up to 8 MiB of UTF-8 and 8192 cues. Skip malformed and oversized blocks.
/// Under allocation pressure return only the complete cues collected so far.
pub fn parse_subtitles<'a>(
    input: &[u8],
    max_cues: usize,
    alloc: SharedAlloc<'a>,
) -> LinearGuard<Vec<Cue<'a>>, impl FnOnce(Vec<Cue<'a>>) + use<'a>> {
    let mut cues = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc.local()));
    if max_cues == 0 || input.is_empty() || input.len() > MAX_SUBTITLE_BYTES {
        return cues;
    }

    // Strip UTF-8 BOM if present.
    let clean = input.strip_prefix(&[0xEF, 0xBB, 0xBF]).unwrap_or(input);
    let Ok(text) = core::str::from_utf8(clean) else {
        return cues;
    };

    let mut lines = text.lines();
    let mut skipping_block = false;

    while cues.len() < max_cues.min(MAX_CUES) {
        let Some(raw_line) = lines.next() else {
            break;
        };
        if raw_line.len() > MAX_SUBTITLE_LINE || raw_line.contains('\0') {
            skipping_block = true;
            continue;
        }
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
            skipping_block = line.contains("-->");
            continue;
        };

        let mut cue_text = OwnString::new_in(alloc);
        for text_line in lines.by_ref() {
            if text_line.len() > MAX_SUBTITLE_LINE || text_line.contains('\0') {
                skipping_block = true;
                break;
            }
            let trimmed = text_line.trim();
            if trimmed.is_empty() {
                break;
            }
            if !cue_text.is_empty() && cue_text.len() < MAX_CUE_TEXT_BYTES && cue_text.try_push(' ').is_err() {
                return cues;
            }
            if append_stripped_cue_line(trimmed, &mut cue_text, MAX_CUE_TEXT_BYTES).is_err() {
                return cues;
            }
        }

        let final_trim = cue_text.as_str().trim();
        if skipping_block || final_trim.is_empty() {
            continue;
        }
        let text = if final_trim.len() == cue_text.len() {
            cue_text
        } else {
            let mut normalized = OwnString::new_in(alloc);
            if normalized.try_push_str(final_trim).is_err() {
                return cues;
            }
            normalized
        };
        let pushed = with alloc = alloc.local() { cues.try_push(Cue { start_ms, end_ms, text }) };
        if pushed.is_err() {
            break;
        }
    }

    cues
}

/// Format milliseconds as `MM:SS.d` (or `H:MM:SS.d` when >= 1 hour), e.g. `83_400` -> `01:23.4`.
pub fn format_timestamp_ms(ms: u64) -> Result<FixedString<28>, core::fmt::Error> {
    let tenths = (ms / 100) % 10;
    let total_secs = ms / 1_000;
    let secs = total_secs % 60;
    let total_mins = total_secs / 60;
    let mins = total_mins % 60;
    let hours = total_mins / 60;

    // A u64 has at most 20 digits, plus the eight bytes in ":MM:SS.d".
    use core::fmt::Write;
    let mut text = FixedString::<28>::new();
    if hours > 0 {
        write!(&mut text, "{hours}:")?;
    }
    write!(&mut text, "{mins:02}:{secs:02}.{tenths}")?;
    Ok(text)
}

fn parse_timing_line(line: &str) -> Option<(u64, u64)> {
    let (left, right_all) = line.split_once("-->")?;
    let start_ms = parse_subtitle_ts(left.trim())?;
    let right_token = right_all.split_whitespace().next()?;
    let end_ms = parse_subtitle_ts(right_token)?;
    (end_ms > start_ms).then_some((start_ms, end_ms))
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
    if mins >= 60 || secs >= 60 {
        return None;
    }
    hours.checked_mul(3_600_000)?
        .checked_add(mins.checked_mul(60_000)?)?
        .checked_add(secs.checked_mul(1_000)?)?
        .checked_add(ms)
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
        acc = acc.checked_mul(10)?.checked_add(u64::from(b - b'0'))?;
    }
    Some(acc)
}

fn append_stripped_cue_line(
    line: &str,
    out: &mut OwnString<SharedAlloc<'_>>,
    max_bytes: usize,
) -> Result<(), blaze_own::AllocFailure> {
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
                    out.try_push(ch)?;
                }
            }
            _ => {}
        }
    }
    Ok(())
}

// ============================================================================
// 64-dim Perceptual Visual Descriptor (RGBA8 -> L2-normalized [f32; 64])
// ============================================================================

fn pixel_count_f32(count: u32) -> f32 {
    let [a, b, c, d] = count.to_le_bytes();
    let lo = u16::from_le_bytes([a, b]);
    let hi = u16::from_le_bytes([c, d]);
    f32::from(hi) * 65_536.0 + f32::from(lo)
}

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
            let &[r, g, b, _] = px else {
                return None;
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
            *dst = (sum / pixel_count_f32(cnt)) * 0.25;
        }
    }

    // Compute 16×16 mean luminance grid for Sobel edge orientation extraction.
    let mut luma16 = [0.0f32; 256];
    for (dst, (&sum, &cnt)) in luma16
        .iter_mut()
        .zip(grid16_sum.iter().zip(grid16_cnt.iter()))
    {
        if cnt > 0 {
            *dst = sum / pixel_count_f32(cnt);
        }
    }

    // Compute 16-bin signed Sobel edge orientation histogram over interior 14×14 cells.
    let mut edge_hist = [0.0f32; 16];
    let top_rows = luma16.chunks_exact(16);
    let mid_rows = luma16.get(16..).unwrap_or(&[]).chunks_exact(16);
    let bot_rows = luma16.get(32..).unwrap_or(&[]).chunks_exact(16);

    for ((top, mid), bot) in top_rows.zip(mid_rows).zip(bot_rows) {
        for ((t, m), b) in top.windows(3).zip(mid.windows(3)).zip(bot.windows(3)) {
            let (&[tl, tc, tr], &[ml, _, mr], &[bl, bc, br]) = (t, m, b) else {
                return None;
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
) -> Result<(), MediaError> {
    match core::str::from_utf8(bytes) {
        Ok(s) => crate::append_bounded(s.chars(), out, max_bytes),
        Err(_) => crate::append_bounded(bytes.iter().copied().map(char::from), out, max_bytes),
    }
    .map_err(MediaError::AllocationFailed)
}
