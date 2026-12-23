//! PNG's container and filters (ISO/IEC 15948, W3C PNG): the chunks, IHDR, the five filters,
//! and the zlib stream across the IDAT chunks (`blaze_deflate`: inflated straight into the rows'
//! one buffer, and deflated at its fast level).

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_deflate::{Crc32 as Crc, Level, ZlibInto};
use blaze_own::{DropWith, Erased, LinearGuard, Vec, cap};

use super::{ChunkName, Color, Depth, Image, ImageError, Limits};
use blaze_int::{self as int, Cast};

pub(crate) const SIGNATURE: [u8; 8] = [0x89, b'P', b'N', b'G', 0x0D, 0x0A, 0x1A, 0x0A];

const IHDR: ChunkName = ChunkName(*b"IHDR");
const PLTE: ChunkName = ChunkName(*b"PLTE");
const TRNS: ChunkName = ChunkName(*b"tRNS");
const IDAT: ChunkName = ChunkName(*b"IDAT");
const IEND: ChunkName = ChunkName(*b"IEND");

/// The most a chunk's length may say (2^31 - 1).
const CHUNK_MOST: u32 = (1 << 31) - 1;
/// The most data an IDAT chunk [`encode`] writes holds.
const IDAT_MOST: usize = 1 << 20;

/// One chunk: its name, its data, and the byte its length field starts at.
struct Chunk<'a> {
    name: ChunkName,
    data: &'a [u8],
    at: usize,
}

/// The chunks after the signature, each checked (length, bounds, CRC) as it is read.
struct Chunks<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Chunks<'a> {
    /// The next chunk, or `None` once the input is used up.
    fn next(&mut self) -> Result<Option<Chunk<'a>>, ImageError> {
        let at = self.at;
        let Some(rest) = self.bytes.get(at..) else { return Ok(None) };
        if rest.is_empty() {
            return Ok(None);
        }
        let (Some(len), Some(name)) = (rest.get(0..4), rest.get(4..8)) else {
            return Err(ImageError::Truncated { what: "a chunk's length and name", at });
        };
        let len = u32::from_be_bytes([len[0], len[1], len[2], len[3]]);
        let name = ChunkName([name[0], name[1], name[2], name[3]]);
        if len > CHUNK_MOST {
            return Err(ImageError::ChunkTooLong { chunk: name, at, len });
        }
        let end = 8 + int::idx(len);
        let (Some(data), Some(crc)) = (rest.get(8..end), rest.get(end..end + 4)) else {
            return Err(ImageError::Truncated { what: "a chunk's data and CRC", at });
        };
        let mut sum = Crc::new();
        sum.update(&name.0);
        sum.update(data);
        if sum.finish() != u32::from_be_bytes([crc[0], crc[1], crc[2], crc[3]]) {
            return Err(ImageError::Crc { chunk: name, at });
        }
        self.at = at + end + 4;
        Ok(Some(Chunk { name, data, at }))
    }
}

/// What IHDR says, checked.
struct Header {
    width: u32,
    height: u32,
    color: Color,
    depth: Depth,
    bits: u8,
    indexed: bool,
    adam7: bool,
}

fn header(chunk: &Chunk<'_>) -> Result<Header, ImageError> {
    if chunk.name != IHDR {
        return Err(ImageError::Order { chunk: chunk.name, at: chunk.at, why: "the first chunk must be IHDR" });
    }
    let d = chunk.data;
    if d.len() != 13 {
        return Err(ImageError::Header { field: "length", value: Cast::<usize, u32>::truncate(d.len()) });
    }
    let width = u32::from_be_bytes([d[0], d[1], d[2], d[3]]);
    let height = u32::from_be_bytes([d[4], d[5], d[6], d[7]]);
    let (bits, kind, compression, filter, interlace) = (d[8], d[9], d[10], d[11], d[12]);
    if !(1..=super::MAX_SIDE).contains(&width) {
        return Err(ImageError::Header { field: "width", value: width });
    }
    if !(1..=super::MAX_SIDE).contains(&height) {
        return Err(ImageError::Header { field: "height", value: height });
    }
    let color = match kind {
        0 | 3 => Color::Grey, // indices are a single sample
        2 => Color::Rgb,
        4 => Color::GreyAlpha,
        6 => Color::Rgba,
        other => return Err(ImageError::Header { field: "colour type", value: u32::from(other) }),
    };
    let depth = match (bits, kind) {
        (8, _) => Depth::Eight,
        (16, 0 | 2 | 4 | 6) => Depth::Sixteen,
        (1 | 2 | 4, 0 | 3) => Depth::Eight,
        (other, _) => return Err(ImageError::Header { field: "bit depth", value: u32::from(other) }),
    };
    if compression != 0 {
        return Err(ImageError::Header { field: "compression method", value: u32::from(compression) });
    }
    if filter != 0 {
        return Err(ImageError::Header { field: "filter method", value: u32::from(filter) });
    }
    match interlace {
        0 | 1 => {}
        other => return Err(ImageError::Header { field: "interlace method", value: u32::from(other) }),
    }
    Ok(Header { width, height, color, depth, bits, indexed: kind == 3, adam7: interlace == 1 })
}

struct Data<'a> {
    idats: usize,
    palette: &'a [u8],
    transparency: &'a [u8],
}

/// Check order and CRCs before allocating. Palette and transparency borrow the input.
fn data<'a>(bytes: &'a [u8], from: usize, h: &Header) -> Result<Data<'a>, ImageError> {
    let mut chunks = Chunks { bytes, at: from };
    let (mut idats, mut idat_ended, mut palette, mut transparency) = (0usize, false, &[][..], &[][..]);
    loop {
        let Some(chunk) = chunks.next()? else {
            return Err(ImageError::Missing { chunk: IEND });
        };
        let (name, at) = (chunk.name, chunk.at);
        if name == IEND {
            break;
        }
        if name == IDAT {
            if idat_ended {
                return Err(ImageError::Order { chunk: name, at, why: "IDAT chunks must be consecutive" });
            }
            idats += 1;
            continue;
        }
        if idats > 0 {
            idat_ended = true;
        }
        if name == IHDR {
            return Err(ImageError::Order { chunk: name, at, why: "IHDR may appear only once, first" });
        }
        if name == PLTE {
            if !h.indexed && matches!(h.color, Color::Grey | Color::GreyAlpha) {
                return Err(ImageError::Order { chunk: name, at, why: "a grey image may not have PLTE" });
            }
            if !palette.is_empty() || !transparency.is_empty() || idats > 0 {
                return Err(ImageError::Order { chunk: name, at, why: "PLTE comes once, before IDAT" });
            }
            let len = chunk.data.len();
            let max = if h.indexed { 1usize << h.bits } else { 256 };
            if len == 0 || len % 3 != 0 || len / 3 > max {
                return Err(ImageError::Order { chunk: name, at, why: "invalid number of PLTE entries" });
            }
            palette = chunk.data;
            continue;
        }
        if name == TRNS {
            let len = chunk.data.len();
            let valid = if h.indexed {
                len > 0 && len <= palette.len() / 3
            } else {
                match h.color {
                    Color::Grey => len == 2,
                    Color::Rgb => len == 6,
                    Color::GreyAlpha | Color::Rgba => false,
                }
            };
            if !valid || !transparency.is_empty() || idats > 0 {
                return Err(ImageError::Order { chunk: name, at, why: "invalid or misplaced transparency" });
            }
            transparency = chunk.data;
            continue;
        }
        if name.0[0] & 0x20 == 0 {
            return Err(ImageError::UnknownCritical { chunk: name, at });
        }
    }
    if idats == 0 {
        return Err(ImageError::Missing { chunk: IDAT });
    }
    if h.indexed && palette.is_empty() {
        return Err(ImageError::Missing { chunk: PLTE });
    }
    Ok(Data { idats, palette, transparency })
}

#[blaze::pure(trusted = "blaze_deflate::ZlibInto::feed is deterministic pure inflation; only Huffman::build's Iterator::sum lacks an expect row")]
pub(crate) fn decode<A: Allocator>(bytes: &[u8], alloc: A, limits: Limits, rgba: Option<u64>) -> Result<Image<A>, ImageError> {
    if bytes.get(..8) != Some(SIGNATURE.as_slice()) {
        return Err(ImageError::NotPng);
    }
    let mut chunks = Chunks { bytes, at: 8 };
    let first = chunks.next()?.ok_or(ImageError::Missing { chunk: IHDR })?;
    let h = header(&first)?;
    let (width, height) = (h.width, h.height);
    if width > limits.width {
        return Err(ImageError::Limit { limit: "width", asked: u64::from(width), most: u64::from(limits.width) });
    }
    if height > limits.height {
        return Err(ImageError::Limit { limit: "height", asked: u64::from(height), most: u64::from(limits.height) });
    }
    let pixels = u64::from(width) * u64::from(height);
    if let Some(most) = rgba {
        if pixels > most {
            return Err(ImageError::Limit { limit: "pixels", asked: pixels, most });
        }
    }
    let data = data(bytes, chunks.at, &h)?;
    let (color, depth) = if rgba.is_some() {
        (Color::Rgba, Depth::Eight)
    } else if h.indexed {
        (Color::Rgba, Depth::Eight)
    } else if !data.transparency.is_empty() {
        (if h.color == Color::Grey { Color::GreyAlpha } else { Color::Rgba }, h.depth)
    } else {
        (h.color, h.depth)
    };
    let direct = !h.adam7 && !h.indexed && h.bits >= 8 && (color, depth) == (h.color, h.depth);
    let bpp = color.channels() * depth.bytes();
    let passes = if h.adam7 { &ADAM7[..] } else { &PLAIN[..] };
    let mut raw = 0u64;
    for pass in passes {
        let (stride, rows) = pass.shape(&h);
        raw = raw.saturating_add((stride + 1).saturating_mul(u64::from(rows)));
    }
    // For conversion and interlacing reserve a disjoint destination in the same allocation.
    let output = pixels.saturating_mul(u64::from(bpp));
    let asked = if direct { raw } else { raw.saturating_add(output) };
    let most = Cast::<usize, u64>::widen(limits.bytes).min(Cast::<usize, u64>::widen(usize::MAX / 2));
    if asked > most {
        return Err(ImageError::Limit { limit: "bytes", asked, most });
    }
    let mut buf = zeroed(Cast::<u64, usize>::truncate(asked), alloc, "the image's rows")?;
    let raw = Cast::<u64, usize>::truncate(raw);
    let output = Cast::<u64, usize>::truncate(output);
    let (source, dest) = buf.split_at_mut(raw);
    inflate_rows(bytes, chunks.at, data.idats, source)?;
    let mut at = 0;
    let size = int::idx(bpp);
    for pass in passes {
        let (stride, rows) = pass.shape(&h);
        if rows == 0 {
            continue;
        }
        let stride = Cast::<u64, usize>::truncate(stride);
        let end = at + (stride + 1) * int::idx(rows);
        let block = &mut source[at..end];
        at = end;
        unfilter(block, rows, stride, int::idx(h.color.channels() * h.depth.bytes()))?;
        for r in 0..int::idx(rows) {
            let start = r * (stride + 1) + 1;
            if direct {
                block.copy_within(start..start + stride, r * stride);
                continue;
            }
            let row = &block[start..start + stride];
            let y = int::idx(pass.y) + r * int::idx(pass.dy);
            for (i, x) in (int::idx(pass.x)..int::idx(width)).step_by(int::idx(pass.dx)).enumerate() {
                let offset = (y * int::idx(width) + x) * size;
                h.pixel(&data, row, i, depth, &mut dest[offset..offset + size])?;
            }
        }
    }
    if !direct {
        buf.copy_within(raw.., 0);
    }
    buf.truncate(output);
    Image::new(width, height, color, depth, buf)
}

struct Pass {
    x: u32,
    y: u32,
    dx: u32,
    dy: u32,
}

const PLAIN: [Pass; 1] = [Pass { x: 0, y: 0, dx: 1, dy: 1 }];
const ADAM7: [Pass; 7] = [
    Pass { x: 0, y: 0, dx: 8, dy: 8 },
    Pass { x: 4, y: 0, dx: 8, dy: 8 },
    Pass { x: 0, y: 4, dx: 4, dy: 8 },
    Pass { x: 2, y: 0, dx: 4, dy: 4 },
    Pass { x: 0, y: 2, dx: 2, dy: 4 },
    Pass { x: 1, y: 0, dx: 2, dy: 2 },
    Pass { x: 0, y: 1, dx: 1, dy: 2 },
];

impl Pass {
    /// Empty passes have no filter bytes. Each other row is padded to a byte boundary.
    fn shape(&self, h: &Header) -> (u64, u32) {
        if self.x >= h.width || self.y >= h.height {
            return (0, 0);
        }
        let columns = (h.width - self.x).div_ceil(self.dx);
        let bits = u64::from(columns) * u64::from(h.color.channels()) * u64::from(h.bits);
        (bits.div_ceil(8), (h.height - self.y).div_ceil(self.dy))
    }
}

impl Header {
    fn pixel(&self, data: &Data<'_>, row: &[u8], i: usize, depth: Depth, out: &mut [u8]) -> Result<(), ImageError> {
        let bits = usize::from(self.bits);
        let mut samples = [0u16; 4];
        let channels = int::idx(self.color.channels());
        if bits < 8 {
            let per = 8 / bits;
            let shift = (per - 1 - i % per) * bits;
            samples[0] = u16::from(row[i / per] >> shift) & ((1 << bits) - 1);
        } else {
            for c in 0..channels {
                let j = i * channels + c;
                samples[c] = if bits == 8 {
                    u16::from(row[j])
                } else {
                    u16::from_be_bytes([row[j * 2], row[j * 2 + 1]])
                };
            }
        }
        if self.indexed {
            let index = usize::from(samples[0]);
            let rgb = data.palette.get(index * 3..index * 3 + 3)
                .ok_or(ImageError::PaletteIndex { index, entries: data.palette.len() / 3 })?;
            out[..3].copy_from_slice(rgb);
            out[3] = data.transparency.get(index).copied().unwrap_or(255);
            return Ok(());
        }
        // Compare transparency at source precision, before scaling or stripping low bytes.
        let transparent = !data.transparency.is_empty() && data.transparency.chunks_exact(2)
            .zip(samples.iter()).all(|(key, sample)| u16::from_be_bytes([key[0], key[1]]) == *sample);
        let max = u16::MAX >> (16 - bits);
        let alpha = if transparent { 0 } else { max };
        let [a, b, c, d] = samples;
        let rgba = match self.color {
            Color::Grey => [a, a, a, alpha],
            Color::GreyAlpha => [a, a, a, b],
            Color::Rgb => [a, b, c, alpha],
            Color::Rgba => [a, b, c, d],
        };
        let bytes = int::idx(depth.bytes());
        let grey_alpha = out.len() == 2 * bytes;
        for (channel, dest) in out.chunks_exact_mut(bytes).enumerate() {
            let sample = if channel == 1 && grey_alpha { rgba[3] } else { rgba[channel] };
            match depth {
                Depth::Sixteen => dest.copy_from_slice(&sample.to_be_bytes()),
                Depth::Eight => {
                    dest[0] = if bits == 16 { sample.to_be_bytes()[0] }
                        else { Cast::<u16, u8>::truncate(sample * (255 / max)) };
                }
            }
        }
        Ok(())
    }
}

fn inflate_rows(bytes: &[u8], after_ihdr: usize, mut idats: usize, buf: &mut [u8]) -> Result<(), ImageError> {
    let asked = Cast::<usize, u64>::widen(buf.len());
    let limits = blaze_deflate::Limits { most_out: asked, most_ratio: blaze_deflate::MAX_RATIO, most_header: 0 };
    let mut inflate = ZlibInto::new(limits);
    let mut chunks = Chunks { bytes, at: after_ihdr };
    // Bytes after the stream's end are ignored, as libpng does (it warns of them).
    while idats > 0 {
        let Some(chunk) = chunks.next()? else { break };
        if chunk.name != IDAT {
            continue;
        }
        idats -= 1;
        if inflate.feed(chunk.data, buf).map_err(ImageError::Inflate)?.done {
            break;
        }
    }
    inflate.finish().map_err(ImageError::Inflate)?;
    if inflate.written() != asked {
        return Err(ImageError::DataSize { expected: asked, got: inflate.written() });
    }
    Ok(())
}

fn paeth(a: u8, b: u8, c: u8) -> u8 {
    let (ia, ib, ic) = (i16::from(a), i16::from(b), i16::from(c));
    let p = ia + ib - ic;
    let (pa, pb, pc) = ((p - ia).abs(), (p - ib).abs(), (p - ic).abs());
    if pa <= pb && pa <= pc {
        a
    } else if pb <= pc {
        b
    } else {
        c
    }
}

/// Undo each row's filter in place; each row is its filter byte, then `stride` bytes.
fn unfilter(buf: &mut [u8], height: u32, stride: usize, bpp: usize) -> Result<(), ImageError> {
    for r in 0..int::idx(height) {
        let start = r * (stride + 1);
        let kind = buf[start];
        let (before, rest) = buf.split_at_mut(start + 1);
        let cur = &mut rest[..stride];
        // The row above, already unfiltered; none above the first.
        let up: Option<&[u8]> = if r == 0 { None } else { Some(&before[start - stride..start]) };
        match kind {
            0 => {}
            1 => {
                for i in bpp..stride {
                    cur[i] = cur[i].wrapping_add(cur[i - bpp]);
                }
            }
            2 => {
                if let Some(up) = up {
                    for i in 0..stride {
                        cur[i] = cur[i].wrapping_add(up[i]);
                    }
                }
            }
            3 => {
                for i in 0..stride {
                    let a = if i >= bpp { u16::from(cur[i - bpp]) } else { 0 };
                    let b = up.map_or(0, |up| u16::from(up[i]));
                    cur[i] = cur[i].wrapping_add(Cast::<u16, u8>::truncate((a + b) / 2));
                }
            }
            4 => {
                for i in 0..stride {
                    let a = if i >= bpp { cur[i - bpp] } else { 0 };
                    let b = up.map_or(0, |up| up[i]);
                    let c = if i >= bpp { up.map_or(0, |up| up[i - bpp]) } else { 0 };
                    cur[i] = cur[i].wrapping_add(paeth(a, b, c));
                }
            }
            other => return Err(ImageError::Filter { row: Cast::<usize, u32>::truncate(r), kind: other }),
        }
    }
    Ok(())
}

/// Byte `i` of a row filtered with `kind` (0 to 4).
fn filtered(kind: u8, row: &[u8], up: Option<&[u8]>, i: usize, bpp: usize) -> u8 {
    let x = row[i];
    let a = if i >= bpp { row[i - bpp] } else { 0 };
    let b = up.map_or(0, |up| up[i]);
    let c = if i >= bpp { up.map_or(0, |up| up[i - bpp]) } else { 0 };
    match kind {
        0 => x,
        1 => x.wrapping_sub(a),
        2 => x.wrapping_sub(b),
        3 => x.wrapping_sub(Cast::<u16, u8>::truncate((u16::from(a) + u16::from(b)) / 2)),
        _ => x.wrapping_sub(paeth(a, b, c)),
    }
}

/// The filter for a row: the one whose bytes, read as signed, sum smallest in magnitude (the
/// PNG spec's suggested heuristic); the lowest kind on a tie.
fn pick_filter(row: &[u8], up: Option<&[u8]>, bpp: usize) -> u8 {
    let mut best = (u64::MAX, 0u8);
    for kind in 0..5u8 {
        let cost: u64 =
            (0..row.len()).map(|i| u64::from(i8::from_ne_bytes([filtered(kind, row, up, i, bpp)]).unsigned_abs())).sum();
        if cost < best.0 {
            best = (cost, kind);
        }
    }
    best.1
}

fn color_type(color: Color) -> u8 {
    match color {
        Color::Grey => 0,
        Color::Rgb => 2,
        Color::GreyAlpha => 4,
        Color::Rgba => 6,
    }
}

/// `len` zeroed bytes in `alloc`, its failure named `what`.
fn zeroed<A: Allocator>(len: usize, alloc: A, what: &'static str) -> Result<Vec<u8, A>, ImageError> {
    let mut v = Vec::new_in(alloc);
    v.try_reserve_exact(len).map_err(|error| ImageError::OutOfMemory { what, asked: blaze_own::allocation_bytes::<u8>(error) })?;
    v.resize(len, 0);
    Ok(v)
}

/// A chunk: its length, name, data and CRC, onto `out` (whose room is reserved).
pub(super) fn chunk<A: Allocator>(out: &mut Vec<u8, A>, name: ChunkName, data: &[u8]) {
    out.extend_from_slice(&Cast::<usize, u32>::truncate(data.len()).to_be_bytes());
    out.extend_from_slice(&name.0);
    out.extend_from_slice(data);
    let mut sum = Crc::new();
    sum.update(&name.0);
    sum.update(data);
    out.extend_from_slice(&sum.finish().to_be_bytes());
}

#[blaze::pure(trusted = "Allocator::clone copies an allocator handle without side effects")]
#[blaze::nonblocking(trusted = "Allocator::clone copies an allocator handle without blocking")]
pub(crate) fn encode<A: Allocator + Clone, B: Allocator>(image: &Image<B>, alloc: A) -> Result<Vec<u8, A>, ImageError> {
    let (width, height) = (image.width(), image.height());
    let stride = image.stride();
    let bpp = int::idx(image.color().channels() * image.depth().bytes());
    let rows = int::idx(height);
    let raw_len = rows.checked_mul(stride + 1).ok_or(ImageError::OutOfMemory {
        what: "the filtered rows",
        asked: usize::MAX,
    })?;
    let z = {
        let erased = Erased::new(&alloc);
        let scratch = erased.handle();
        let raw = with alloc = scratch { cap::Vec::<u8>::try_with_capacity(raw_len) }
            .map_err(|error| ImageError::OutOfMemory { what: "the filtered rows", asked: blaze_own::allocation_bytes::<u8>(error) })?;
        let mut raw = LinearGuard::new(raw, move |v| v.drop_with(scratch));
        let pixels = image.pixels();
        with alloc = scratch {
            for r in 0..rows {
                let row = &pixels[r * stride..(r + 1) * stride];
                let up = if r == 0 { None } else { Some(&pixels[(r - 1) * stride..r * stride]) };
                let kind = pick_filter(row, up, bpp);
                raw.push(kind);
                for i in 0..stride {
                    raw.push(filtered(kind, row, up, i, bpp));
                }
            }
        };
        let mut z = Vec::new_in(alloc.clone());
        blaze_deflate::zlib(raw.as_slice(), Level::Fast, alloc.clone(), &mut z)
            .map_err(ImageError::Deflate)?;
        z
    };

    let idats = z.len().div_ceil(IDAT_MOST).max(1);
    let most = 8 + 25 + z.len() + 12 * idats + 12;
    let mut out = Vec::new_in(alloc);
    out.try_reserve_exact(most).map_err(|error| ImageError::OutOfMemory { what: "the PNG", asked: blaze_own::allocation_bytes::<u8>(error) })?;
    out.extend_from_slice(&SIGNATURE);
    let mut ihdr = [0u8; 13];
    ihdr[0..4].copy_from_slice(&width.to_be_bytes());
    ihdr[4..8].copy_from_slice(&height.to_be_bytes());
    ihdr[8] = match image.depth() {
        Depth::Eight => 8,
        Depth::Sixteen => 16,
    };
    ihdr[9] = color_type(image.color());
    // Compression 0 (deflate), filter method 0, no interlace.
    chunk(&mut out, IHDR, &ihdr);
    for part in z.chunks(IDAT_MOST) {
        chunk(&mut out, IDAT, part);
    }
    chunk(&mut out, IEND, &[]);
    Ok(out)
}
