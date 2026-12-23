//! A PNG encoder and decoder (W3C, "Portable Network Graphics (PNG) Specification", third
//! edition, 2025; the same format as ISO/IEC 15948:2004): 8-bit RGBA (colour type 6), 8-bit
//! grey (colour type 0), and (on decode) 8-bit RGB (colour type 2, expanded to RGBA8), not
//! interlaced.
//!
//! The file is the signature, `IHDR`, one `IDAT` per 1 GiB of compressed data (one, for every
//! image under the shipped [`Limits`]), and `IEND`; each chunk is its data's length (big-endian),
//! its type, its data and the CRC-32 (ISO 3309, blaze-deflate's) of its type and data.
//!
//! Each row is filtered (section 7.3) with whichever of the five filters gives the least sum of
//! absolute values of its bytes read as signed (the heuristic of the specification's section
//! 12.7, libpng's default), ties to the lower filter type; the filtered rows are one zlib stream
//! (blaze-deflate, at the level asked). Every step is a function of the pixels alone, so the
//! bytes are too.

#![blaze::sans_io]

use blaze_deflate::{Crc32, DeflateError, Level, MAX_RATIO, unzlib, zlib};
use blaze_int::{Int, idx};
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, Vec, cap};
use crate::sink::Bytes;

use crate::Limits;
use crate::plant::PngPlant;

pub(crate) const SIGNATURE: [u8; 8] = [0x89, b'P', b'N', b'G', 0x0D, 0x0A, 0x1A, 0x0A];

/// The most bytes one `IDAT` carries (the format's own cap is `2^31 − 1`).
const MOST_IDAT: usize = 1 << 30;

/// The format's cap on a width or height.
const MOST_SIDE: u32 = (1 << 31) - 1;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PngKind {
    /// One byte per pixel, colour type 0.
    Grey8,
    /// Four bytes per pixel, red, green, blue, alpha, colour type 6 (alpha not premultiplied).
    Rgba8,
}

impl PngKind {
    pub fn channels(self) -> u32 {
        match self {
            PngKind::Grey8 => 1,
            PngKind::Rgba8 => 4,
        }
    }

    fn colour_type(self) -> u8 {
        match self {
            PngKind::Grey8 => 0,
            PngKind::Rgba8 => 6,
        }
    }
}

/// Pixels row by row from the top, each row left to right, `channels` bytes each.
#[derive(Clone, Copy, Debug)]
pub struct Image<'p> {
    pub width: u32,
    pub height: u32,
    pub kind: PngKind,
    pub pixels: &'p [u8],
}

#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct PngOpts<'a, 's> {
    pub level: Level,
    pub limits: Limits,
    pub alloc: Alloc<'a>,
    pub scratch: Alloc<'s>,
}

/// Pixels decoded from a PNG file, row by row from the top, left to right.
#[derive(PartialEq, Eq, Debug)]
#[blaze::linear]
pub struct DecodedPng {
    pub width: u32,
    pub height: u32,
    pub kind: PngKind,
    pub pixels: cap::Vec<u8>,
}

impl DropWith<Alloc<'_>> for DecodedPng {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.pixels.drop_with(alloc);
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PngError {
    /// A width or height of zero, which PNG does not allow.
    Empty { width: u32, height: u32 },
    /// A width or height past `2^31 − 1`.
    TooWide { width: u32, height: u32 },
    TooManyPixels { pixels: u64, most: u64 },
    /// `pixels` is not `width · height · channels` bytes long.
    Length { want: u64, got: usize },
    Deflate(DeflateError),
    Alloc(AllocFailure),
    /// Missing or wrong 8-byte PNG signature.
    BadSignature,
    /// Input ended inside a chunk header, data, or CRC.
    Truncated { at: usize },
    /// A chunk's stored CRC-32 did not match its type and data.
    CrcMismatch { chunk: [u8; 4], stored: u32, computed: u32 },
    /// A chunk appeared out of order (e.g. `IHDR` not first, `IDAT` split, or `IEND` non-empty).
    BadChunkOrder { chunk: [u8; 4] },
    /// Malformed `IHDR` chunk (wrong length, compression method, or filter method).
    BadIhdr,
    /// Unsupported bit depth, colour type, or interlacing.
    UnsupportedFormat { bit_depth: u8, colour_type: u8, interlace: u8 },
    /// An unrecognised critical chunk.
    UnsupportedChunk { chunk: [u8; 4] },
    /// File ended without `IHDR`.
    MissingIhdr,
    /// File had no `IDAT` chunk.
    MissingIdat,
    /// File ended without `IEND`.
    MissingIend,
    /// Bytes appeared after `IEND`.
    TrailingBytes { extra: usize },
    /// Zlib decompression of `IDAT` failed.
    Inflate(blaze_deflate::Error),
    /// Inflated `IDAT` payload length did not match `height · (1 + width · bpp)`.
    InflatedLength { want: usize, got: usize },
    /// Unknown PNG scanline filter type (must be 0..=4).
    BadFilter { row: u32, filter: u8 },
}

impl From<AllocFailure> for PngError {
    fn from(error: AllocFailure) -> Self {
        Self::Alloc(error)
    }
}

/// Encode an image and release its bytes through the output allocator when the guard drops.
pub fn png<'a>(
    image: Image<'_>,
    opts: PngOpts<'a, '_>,
) -> Result<LinearGuard<cap::Vec<u8>, impl FnOnce(cap::Vec<u8>) + use<'a>>, PngError> {
    Ok(crate::guard(png_planted(image, opts, NoPlant)?, opts.alloc))
}

/// One row and the row above it (zeros above the first), `bpp` bytes per pixel.
struct Rows<'r, P> {
    row: &'r [u8],
    prior: &'r [u8],
    bpp: usize,
    plant: P,
}

impl<P: Planted<PngPlant>> Rows<'_, P> {
    /// The row filtered with filter `kind` (section 9.2) into `out`.
    fn filter(&self, kind: u8, out: &mut [u8]) {
        let (row, prior, bpp) = (self.row, self.prior, self.bpp);
        for (i, ((&x, &b), dst)) in row.iter().zip(prior).zip(out).enumerate() {
            let left = i.checked_sub(bpp);
            let a = left.and_then(|j| row.get(j)).copied().unwrap_or(0);
            let c = left.and_then(|j| prior.get(j)).copied().unwrap_or(0);
            *dst = match kind {
                0 => x,
                1 => x.wrapping_sub(a),
                2 => x.wrapping_sub(b),
                3 => x.wrapping_sub(byte_mean(a, b)),
                _ => x.wrapping_sub(paeth_predict(self.plant, a, b, c)),
            };
        }
    }
}

/// The heuristic's cost: each byte read as signed, its magnitude summed.
fn cost(bytes: &[u8]) -> u64 {
    bytes.iter().map(|&x| u64::from(if x < 128 { x } else { x.wrapping_neg() })).sum()
}

/// The file as its chunks are appended.
struct Chunks<'o, 'a, P> {
    out: Bytes<'o, 'a>,
    plant: P,
}

impl<P: Planted<PngPlant>> Chunks<'_, '_, P> {
    /// A chunk: length, type, data, CRC of type and data.
    fn put(&mut self, kind: &[u8; 4], data: &[u8]) -> Result<(), PngError> {
        // At most `MOST_IDAT` bytes (13 for IHDR): below `2^31`.
        let len: u32 = crate::checked_int(data.len(), PngError::Length {
            want: MOST_IDAT.widen_to::<u64>(),
            got: data.len(),
        })?;
        self.out.raw(&len.to_be_bytes());
        self.out.raw(kind);
        self.out.raw(data);
        let mut crc = Crc32::new();
        if !self.plant.has(PngPlant::CrcWithoutType) {
            crc.update(kind);
        }
        crc.update(data);
        self.out.raw(&crc.finish().to_be_bytes());
        Ok(())
    }
}

/// [`png`] with a planted bug, for the tests' controls.
pub fn png_planted<'a>(
    image: Image<'_>,
    opts: PngOpts<'a, '_>,
    plant: impl Planted<PngPlant>,
) -> Result<cap::Vec<u8>, PngError> {
    let mut out = crate::work_vec(0, opts.alloc)?;
    write_png(image, opts, plant, Bytes::new(&mut out, opts.alloc))?;
    Ok(LinearGuard::dismiss(out))
}

fn write_png(
    image: Image<'_>,
    opts: PngOpts<'_, '_>,
    plant: impl Planted<PngPlant>,
    mut out: Bytes<'_, '_>,
) -> Result<(), PngError> {
    let (width, height) = (image.width, image.height);
    if width == 0 || height == 0 {
        return Err(PngError::Empty { width, height });
    }
    if width > MOST_SIDE || height > MOST_SIDE {
        return Err(PngError::TooWide { width, height });
    }
    let pixels = u64::from(width) * u64::from(height);
    if pixels > opts.limits.most_pixels {
        return Err(PngError::TooManyPixels { pixels, most: opts.limits.most_pixels });
    }
    let channels = image.kind.channels();
    let want = pixels * u64::from(channels);
    if want != image.pixels.len().widen_to::<u64>() {
        return Err(PngError::Length { want, got: image.pixels.len() });
    }
    // `want` equals a slice's length, so a row and the whole fit in `usize`.
    let stride = idx(width) * idx(channels);
    let bpp = idx(channels);
    let s = opts.scratch;

    // The filtered rows: a filter byte, then the row.
    let raw_len = image.pixels.len().checked_add(idx(height)).ok_or(PngError::TooWide { width, height })?;
    let mut raw = crate::work_vec::<u8>(raw_len, s)?;
    let zeroed_row = || {
        let mut row = crate::work_vec::<u8>(stride, s)?;
        with alloc = s { row.try_resize(stride, 0) }?;
        Ok::<_, AllocFailure>(row)
    };
    let zeros = zeroed_row()?;
    // Keep only the winning row and the candidate. Five strides can overflow
    // usize even when a single complete input row fits on a 32-bit host.
    let mut trial = zeroed_row()?;
    let mut winner = zeroed_row()?;
    let mut prior = zeros.as_slice();
    for row in image.pixels.chunks_exact(stride) {
        let rows = Rows { row, prior, bpp, plant };
        let mut best = (u64::MAX, 0u8);
        for kind in 0..5u8 {
            rows.filter(kind, &mut trial);
            let c = cost(&trial);
            if c < best.0 {
                best = (c, kind);
                core::mem::swap(&mut winner, &mut trial);
            }
        }
        with alloc = s {
            raw.try_extend_from_slice(&[best.1])?;
            raw.try_extend_from_slice(&winner)?;
        }
        prior = row;
    }
    let mut compressed: Vec<u8, Alloc<'_>> = Vec::new_in(s);
    zlib(&raw, opts.level, s, &mut compressed).map_err(PngError::Deflate)?;

    let capacity = compressed.len().checked_add(8 + 25 + 12 + 12).ok_or(PngError::TooWide { width, height })?;
    out.reserve(capacity)?;
    out.raw(&SIGNATURE);
    let [w0, w1, w2, w3] = width.to_be_bytes();
    let [h0, h1, h2, h3] = height.to_be_bytes();
    // Bit depth 8, the colour type, compression 0 (zlib), filter method 0, no interlace.
    let ihdr = [w0, w1, w2, w3, h0, h1, h2, h3, 8, image.kind.colour_type(), 0, 0, 0];
    let mut chunks = Chunks { out, plant };
    chunks.put(b"IHDR", &ihdr)?;
    for piece in compressed.chunks(MOST_IDAT) {
        chunks.put(b"IDAT", piece)?;
    }
    chunks.put(b"IEND", &[])?;
    chunks.out.finish().map_err(PngError::Alloc)
}

fn chunk_word(bytes: &[u8], at: usize) -> Result<[u8; 4], PngError> {
    let truncated = PngError::Truncated { at };
    let slice = at.checked_add(4).and_then(|end| bytes.get(at..end)).ok_or(truncated)?;
    let mut word = [0u8; 4];
    word.copy_from_slice(slice);
    Ok(word)
}

// Floor of the average without overflowing a byte.
fn byte_mean(a: u8, b: u8) -> u8 {
    (a & b) + ((a ^ b) >> 1)
}

/// The Paeth predictor (section 9.4), its ties as the specification breaks them: left, then
/// up, then upper-left.
fn paeth_predict(plant: impl Planted<PngPlant>, a: u8, b: u8, c: u8) -> u8 {
    let p = i16::from(a) + i16::from(b) - i16::from(c);
    let (pa, pb, pc) = ((p - i16::from(a)).abs(), (p - i16::from(b)).abs(), (p - i16::from(c)).abs());
    if pa <= pb && pa <= pc {
        a
    } else if plant.has(PngPlant::PaethTie) {
        if pc <= pb { c } else { b }
    } else if pb <= pc {
        b
    } else {
        c
    }
}

fn unfilter_predict(filter: u8, a: u8, b: u8, c: u8, row: u32) -> Result<u8, PngError> {
    match filter {
        0 => Ok(0),
        1 => Ok(a),
        2 => Ok(b),
        // The mean of two bytes fits in a byte.
        3 => Ok(byte_mean(a, b)),
        4 => Ok(paeth_predict(NoPlant, a, b, c)),
        _ => Err(PngError::BadFilter { row, filter }),
    }
}

/// Decode a PNG image (non-interlaced 8-bit `Grey8`, `Rgba8`, or `Rgb8` expanded to `Rgba8`).
/// Verifies the signature, `IHDR`, every chunk's CRC-32, zlib framing and Adler-32, `limits.most_pixels`,
/// and exact scanline byte length.
pub fn decode_png<'a>(
    bytes: &[u8],
    limits: Limits,
    alloc: Alloc<'a>,
    scratch: Alloc<'_>,
) -> Result<DecodedPng, PngError> {
    if !bytes.starts_with(&SIGNATURE) {
        return Err(PngError::BadSignature);
    }
    let mut i = 8usize;
    let mut ihdr: Option<(u32, u32, u8)> = None;
    let mut seen_palette = false;
    let mut idat = crate::work_vec::<u8>(0, scratch)?;
    let mut seen_idat = false;
    let mut after_idat = false;
    let mut ended = false;

    while i < bytes.len() {
        if ended {
            return Err(PngError::TrailingBytes { extra: bytes.len() - i });
        }
        if bytes.len() - i < 12 {
            return Err(PngError::Truncated { at: i });
        }
        let len_u32 = u32::from_be_bytes(chunk_word(bytes, i)?);
        if len_u32 > MOST_SIDE {
            return Err(PngError::Truncated { at: i });
        }
        let len = idx(len_u32);
        if bytes.len() - i - 12 < len {
            return Err(PngError::Truncated { at: i });
        }
        let kind = chunk_word(bytes, i + 4)?;
        let data = bytes.get(i + 8..i + 8 + len).ok_or(PngError::Truncated { at: i })?;
        let stored_crc = u32::from_be_bytes(chunk_word(bytes, i + 8 + len)?);
        let mut crc = Crc32::new();
        crc.update(&kind);
        crc.update(data);
        let computed = crc.finish();
        if computed != stored_crc {
            return Err(PngError::CrcMismatch { chunk: kind, stored: stored_crc, computed });
        }

        match &kind {
            b"IHDR" => {
                if i != 8 || ihdr.is_some() {
                    return Err(PngError::BadChunkOrder { chunk: kind });
                }
                let &[w0, w1, w2, w3, h0, h1, h2, h3, bit_depth, colour_type, compression, filter_method, interlace] =
                    data
                else {
                    return Err(PngError::BadIhdr);
                };
                let width = u32::from_be_bytes([w0, w1, w2, w3]);
                let height = u32::from_be_bytes([h0, h1, h2, h3]);
                if width == 0 || height == 0 {
                    return Err(PngError::Empty { width, height });
                }
                if width > MOST_SIDE || height > MOST_SIDE {
                    return Err(PngError::TooWide { width, height });
                }
                let pixels = u64::from(width) * u64::from(height);
                if pixels > limits.most_pixels {
                    return Err(PngError::TooManyPixels { pixels, most: limits.most_pixels });
                }
                if compression != 0 || filter_method != 0 {
                    return Err(PngError::BadIhdr);
                }
                if bit_depth != 8 || interlace != 0 || !matches!(colour_type, 0 | 2 | 6) {
                    return Err(PngError::UnsupportedFormat { bit_depth, colour_type, interlace });
                }
                ihdr = Some((width, height, colour_type));
            }
            b"PLTE" => {
                if ihdr.is_none() || seen_palette || seen_idat {
                    return Err(PngError::BadChunkOrder { chunk: kind });
                }
                // RGB/RGBA may suggest a palette of 1–256 RGB triples.
                if !matches!(ihdr, Some((_, _, 2 | 6))) || len == 0 || len > 768 || len % 3 != 0 {
                    return Err(PngError::UnsupportedChunk { chunk: kind });
                }
                seen_palette = true;
            }
            b"IDAT" => {
                if ihdr.is_none() || after_idat {
                    return Err(PngError::BadChunkOrder { chunk: kind });
                }
                seen_idat = true;
                with alloc = scratch { idat.try_extend_from_slice(data) }?;
            }
            b"IEND" => {
                if ihdr.is_none() || len != 0 {
                    return Err(PngError::BadChunkOrder { chunk: kind });
                }
                ended = true;
            }
            // A transparent colour key changes pixel values. Skipping it as
            // ancillary would silently turn transparent texels opaque.
            b"tRNS" => return Err(PngError::UnsupportedChunk { chunk: kind }),
            _ => {
                if ihdr.is_none() {
                    return Err(PngError::BadChunkOrder { chunk: kind });
                }
                if seen_idat {
                    after_idat = true;
                }
                // Bit 5 of the first byte is 0 for critical chunks, 1 for ancillary chunks.
                let [first, ..] = kind;
                if (first & 0x20) == 0 {
                    return Err(PngError::UnsupportedChunk { chunk: kind });
                }
            }
        }
        i += 12 + len;
    }

    let Some((width, height, colour_type)) = ihdr else {
        return Err(PngError::MissingIhdr);
    };
    if !ended {
        return Err(PngError::MissingIend);
    }
    if !seen_idat {
        return Err(PngError::MissingIdat);
    }

    let src_bpp: usize = match colour_type {
        0 => 1,
        2 => 3,
        _ => 4,
    };
    let pixels_total = u64::from(width) * u64::from(height);
    let Some(stride) = idx(width).checked_mul(src_bpp) else {
        return Err(PngError::TooManyPixels { pixels: pixels_total, most: limits.most_pixels });
    };
    let Some(raw_row) = stride.checked_add(1) else {
        return Err(PngError::TooManyPixels { pixels: pixels_total, most: limits.most_pixels });
    };
    let Some(raw_len) = raw_row.checked_mul(idx(height)) else {
        return Err(PngError::TooManyPixels { pixels: pixels_total, most: limits.most_pixels });
    };

    // IHDR bounds inflation but does not prove IDAT contains that many bytes.
    // Grow only as the inflater produces scanlines.
    let mut raw: Vec<u8, Alloc<'_>> = Vec::new_in(scratch);
    let deflate_limits = blaze_deflate::Limits { most_out: raw_len.widen_to(), most_ratio: MAX_RATIO, most_header: 0 };
    unzlib(&idat, deflate_limits, scratch, &mut raw).map_err(PngError::Inflate)?;
    if raw.len() != raw_len {
        return Err(PngError::InflatedLength { want: raw_len, got: raw.len() });
    }

    // Decode directly in the inflated rows. Each previous row remains available
    // for prediction, even when RGB output needs an extra alpha channel.
    let kind = if colour_type == 0 { PngKind::Grey8 } else { PngKind::Rgba8 };
    let out_len = idx(width)
        .checked_mul(idx(height))
        .and_then(|n| n.checked_mul(idx(kind.channels())))
        .ok_or(PngError::TooManyPixels { pixels: pixels_total, most: limits.most_pixels })?;
    let mut pixels = crate::work_vec(out_len, alloc)?;
    let mut prior: &[u8] = &[];
    let malformed = PngError::InflatedLength { want: raw_len, got: raw.len() };
    for (y, scanline) in (0..height).zip(raw.chunks_exact_mut(raw_row)) {
        let (filter, row) = scanline.split_first_mut().ok_or(malformed)?;
        for x in 0..stride {
            let left = x.checked_sub(src_bpp);
            let a = left.and_then(|j| row.get(j)).copied().unwrap_or(0);
            let b = prior.get(x).copied().unwrap_or(0);
            let c = left.and_then(|j| prior.get(j)).copied().unwrap_or(0);
            let predicted = unfilter_predict(*filter, a, b, c, y)?;
            let dst = row.get_mut(x).ok_or(malformed)?;
            *dst = dst.wrapping_add(predicted);
        }
        if colour_type == 2 {
            for rgb in row.chunks_exact(3) {
                let &[r, g, b] = rgb else { return Err(malformed) };
                with alloc = alloc { pixels.try_extend_from_slice(&[r, g, b, 255]) }?;
            }
        } else {
            with alloc = alloc { pixels.try_extend_from_slice(row) }?;
        }
        prior = row;
    }
    Ok(DecodedPng { width, height, kind, pixels: LinearGuard::dismiss(pixels) })
}
