//! `bstd::image`: PNG decode and encode, and the deflate beneath them.
//!
//! - `decode(encode(img)) == img` for random images of every colour type at both depths,
//!   with pixels random, in runs and in ramps (so filters, matches and stored blocks all run).
//! - Deflate round-trips through the inflater for inputs of several blocks.
//! - `decode` of arbitrary bytes (random, behind a signature, and valid PNGs mutated with and
//!   without their CRCs fixed) ends in an image or an error, never a panic, and never asks its
//!   allocator for more than its limit; an image it does give is within the limits.
//! - Fixed vectors made by another encoder (Python's zlib, a dynamic-Huffman stream, every
//!   filter type, the stream split across IDAT chunks), this encoder's exact bytes for one
//!   image, interlacing, palettes, and refusals for a bad CRC and limits.
//!
//! Test-the-cause: the limit test shrinks the byte limit by one below what the image needs and
//! watches decode refuse it, where the exact limit decodes.

use blaze_mem::{Frame, Tag};
use blaze_own::{Alloc, Vec as OwnVec, testing::heap};
use blaze_sim::{Config, Tape};

use blaze_deflate::{Crc32 as Crc, Level, MAX_RATIO, ZlibInto};

use blaze_int::Int;
use crate::{Color, Depth, Image, ImageError, Limits, decode, decode_bytes, encode};

/// What a frame may round its first allocation up by: the decode limit is checked against the
/// frame's peak with this much room.
const ALIGN_SLACK: usize = 64;

/// `len` bytes drawn from the tape: random, in runs, or a ramp.
fn content(tape: &Tape, len: usize, mode: u64) -> Vec<u8> {
    match mode {
        0 => (0..len).map(|_| tape.next_u64("byte").truncate_to::<u8>()).collect(),
        1 => {
            let mut out = Vec::with_capacity(len);
            while out.len() < len {
                let byte = tape.next_u64("run byte").truncate_to::<u8>();
                let run = 1 + tape.index(300, "run len");
                out.extend(std::iter::repeat_n(byte, run.min(len - out.len())));
            }
            out
        }
        _ => {
            let step = tape.index(7, "ramp step") + 1;
            (0..len).map(|i| (i * step).truncate_to::<u8>()).collect()
        }
    }
}

/// The test heap's allocator: what every image and PNG here is made in.
fn alloc() -> Alloc<'static> {
    heap().alloc()
}

fn draw_image(tape: &Tape) -> Image<Alloc<'static>> {
    let color = *tape.one_of(&Color::ALL, "color");
    let depth = *tape.one_of(&Depth::ALL, "depth");
    let width = tape.int_in(1..=24u32, "width");
    let height = tape.int_in(1..=24u32, "height");
    let len = blaze_int::idx(width * height * color.channels() * depth.bytes());
    let mode = tape.int_in(0..=2u64, "content mode");
    let pixels = OwnVec::from_slice_in(&content(tape, len, mode), alloc());
    Image::new(width, height, color, depth, pixels).expect("a drawn image's pixels are its size")
}

#[test]
fn decode_of_encode_is_the_image() {
    blaze_sim::check(Config::cases(300), |tape| {
        let image = draw_image(tape);
        let png = encode(&image, alloc()).unwrap_or_else(|e| panic!("encode {image:?}: {e}"));
        let back = decode(&png, alloc(), Limits::DEFAULT).unwrap_or_else(|e| panic!("decode of encode {image:?}: {e}"));
        assert!(back == image, "decode(encode({image:?})) is {back:?}, with other pixels");
        let again = encode(&image, alloc()).unwrap_or_else(|e| panic!("encode {image:?} again: {e}"));
        assert_eq!(png, again, "encode {image:?} twice gave different bytes");
    });
}

#[test]
fn deflate_round_trips_through_inflate() {
    blaze_sim::check(Config::cases(60), |tape| {
        let len = tape.int_in(0..=100_000usize, "len");
        let mode = tape.int_in(0..=2u64, "content mode");
        let data = content(tape, len, mode);
        let mut z = OwnVec::new_in(alloc());
        blaze_deflate::zlib(&data, Level::Fast, alloc(), &mut z).unwrap_or_else(|e| panic!("compress {len} bytes: {e}"));
        let mut out = vec![0u8; len];
        let limits = blaze_deflate::Limits { most_out: len.widen_to::<u64>(), most_ratio: MAX_RATIO, most_header: 0 };
        let mut inflate = ZlibInto::new(limits);
        inflate.feed(&z, &mut out).unwrap_or_else(|e| panic!("inflate {len} bytes: {e}"));
        inflate.finish().unwrap_or_else(|e| panic!("the stream of {len} bytes did not end: {e}"));
        assert_eq!(inflate.written(), len.widen_to::<u64>(), "the stream of {len} bytes inflated to {}", inflate.written());
        assert!(out[..] == data[..], "the stream of {len} bytes inflated to other bytes");
    });
}

/// Every chunk's CRC recomputed, as far as the chunks parse.
fn fix_crcs(bytes: &mut [u8]) {
    let mut at = 8;
    while at + 12 <= bytes.len() {
        let len = blaze_int::idx(u32::from_be_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]]));
        let Some(end) = (at + 8).checked_add(len) else { return };
        if end + 4 > bytes.len() {
            return;
        }
        let mut sum = Crc::new();
        sum.update(&bytes[at + 4..end]);
        bytes[end..end + 4].copy_from_slice(&sum.finish().to_be_bytes());
        at = end + 4;
    }
}

fn hostile(tape: &Tape) -> Vec<u8> {
    match tape.int_in(0..=2u64, "hostile kind") {
        0 => {
            let len = tape.int_in(0..=600usize, "len");
            content(tape, len, 0)
        }
        1 => {
            let mut bytes = crate::png::SIGNATURE.to_vec();
            let len = tape.int_in(0..=600usize, "len");
            let mode = tape.int_in(0..=1u64, "content mode");
            bytes.extend(content(tape, len, mode));
            bytes
        }
        _ => {
            let image = draw_image(tape);
            let mut bytes = encode(&image, alloc()).expect("a drawn image encodes");
            for _ in 0..tape.int_in(1..=8u64, "mutations") {
                if bytes.is_empty() {
                    break;
                }
                let at = tape.int_in(0..=bytes.len() - 1, "at");
                match tape.int_in(0..=3u64, "mutation") {
                    0 => bytes[at] ^= 1 << tape.int_in(0..=7u64, "bit"),
                    1 => bytes[at] = tape.int_in(0..=255u8, "byte"),
                    2 => bytes.truncate(at),
                    _ => bytes.insert(at, tape.int_in(0..=255u8, "byte")),
                }
            }
            if tape.coin("fix crcs") {
                fix_crcs(&mut bytes);
            }
            bytes.as_slice().to_vec()
        }
    }
}

#[test]
fn decode_of_any_bytes_never_panics_nor_passes_its_limit() {
    blaze_sim::check(Config::cases(1000), |tape| {
        let bytes = hostile(tape);
        let limits = Limits {
            width: tape.int_in(1..=64u32, "width limit"),
            height: tape.int_in(1..=64u32, "height limit"),
            bytes: tape.int_in(1..=20_000usize, "bytes limit"),
        };
        let frame = Frame::with_reserve(4 * limits.bytes + (1 << 16), Tag::Other).expect("a test frame is made");
        match decode(&bytes, &frame, limits) {
            Ok(image) => {
                assert!(
                    image.width() <= limits.width && image.height() <= limits.height,
                    "decode gave {image:?}, past {limits:?}"
                );
            }
            Err(_) => {}
        }
        assert!(
            frame.peak() <= limits.bytes + ALIGN_SLACK,
            "decode of {} bytes asked its allocator for {} bytes at once, past its limit {limits:?}",
            bytes.len(),
            frame.peak()
        );
    });
}

const GREY_1X1: [u8; 67] = [
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x48, 0x44, 0x52, 0x00, 0x00, 0x00,
    0x01, 0x00, 0x00, 0x00, 0x01, 0x08, 0x00, 0x00, 0x00, 0x00, 0x3a, 0x7e, 0x9b, 0x55, 0x00, 0x00, 0x00, 0x0a, 0x49,
    0x44, 0x41, 0x54, 0x78, 0xda, 0x63, 0x68, 0x00, 0x00, 0x00, 0x82, 0x00, 0x81, 0xda, 0x45, 0x08, 0x3b, 0x00, 0x00,
    0x00, 0x00, 0x49, 0x45, 0x4e, 0x44, 0xae, 0x42, 0x60, 0x82,
];

/// `GREY_1X1` as this encoder writes it: the same deflate bits, zlib level 0 in its header.
const ENCODED_GREY_1X1: [u8; 67] = [
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x48, 0x44, 0x52, 0x00, 0x00, 0x00,
    0x01, 0x00, 0x00, 0x00, 0x01, 0x08, 0x00, 0x00, 0x00, 0x00, 0x3a, 0x7e, 0x9b, 0x55, 0x00, 0x00, 0x00, 0x0a, 0x49,
    0x44, 0x41, 0x54, 0x78, 0x01, 0x63, 0x68, 0x00, 0x00, 0x00, 0x82, 0x00, 0x81, 0x4c, 0x17, 0xd7, 0xdf, 0x00, 0x00,
    0x00, 0x00, 0x49, 0x45, 0x4e, 0x44, 0xae, 0x42, 0x60, 0x82,
];

/// 2 x 4 RGB, rows filtered Sub, Up, Average, Paeth, by Python's zlib at level 9.
const RGB_2X4: [u8; 94] = [
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x48, 0x44, 0x52, 0x00, 0x00, 0x00,
    0x02, 0x00, 0x00, 0x00, 0x04, 0x08, 0x02, 0x00, 0x00, 0x00, 0x2b, 0x8d, 0x79, 0x6e, 0x00, 0x00, 0x00, 0x25, 0x49,
    0x44, 0x41, 0x54, 0x78, 0xda, 0x63, 0xe4, 0x12, 0x91, 0xdb, 0x17, 0x20, 0xc2, 0xc4, 0xc8, 0xc4, 0x6c, 0x31, 0xdb,
    0x8f, 0xf9, 0xeb, 0xaf, 0x9f, 0x3d, 0xcd, 0xdb, 0x58, 0xd8, 0xff, 0xfe, 0x62, 0x66, 0xe6, 0x01, 0x00, 0x6f, 0x8b,
    0x09, 0x4d, 0x7c, 0x76, 0x53, 0xdb, 0x00, 0x00, 0x00, 0x00, 0x49, 0x45, 0x4e, 0x44, 0xae, 0x42, 0x60, 0x82,
];
const RGB_2X4_PIXELS: [u8; 24] = [10, 20, 30, 200, 100, 50, 11, 22, 33, 0, 255, 128, 250, 5, 9, 9, 5, 250, 1, 2, 3, 4, 5, 6];

/// `RGB_2X4`'s stream split across three IDAT chunks of 1, 2 and 34 bytes.
const RGB_2X4_SPLIT: [u8; 118] = [
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x48, 0x44, 0x52, 0x00, 0x00, 0x00,
    0x02, 0x00, 0x00, 0x00, 0x04, 0x08, 0x02, 0x00, 0x00, 0x00, 0x2b, 0x8d, 0x79, 0x6e, 0x00, 0x00, 0x00, 0x01, 0x49,
    0x44, 0x41, 0x54, 0x78, 0x76, 0xe6, 0x84, 0xe6, 0x00, 0x00, 0x00, 0x02, 0x49, 0x44, 0x41, 0x54, 0xda, 0x63, 0xd3,
    0x97, 0xa0, 0xcd, 0x00, 0x00, 0x00, 0x22, 0x49, 0x44, 0x41, 0x54, 0xe4, 0x12, 0x91, 0xdb, 0x17, 0x20, 0xc2, 0xc4,
    0xc8, 0xc4, 0x6c, 0x31, 0xdb, 0x8f, 0xf9, 0xeb, 0xaf, 0x9f, 0x3d, 0xcd, 0xdb, 0x58, 0xd8, 0xff, 0xfe, 0x62, 0x66,
    0xe6, 0x01, 0x00, 0x6f, 0x8b, 0x09, 0x4d, 0x4b, 0xa7, 0x40, 0x40, 0x00, 0x00, 0x00, 0x00, 0x49, 0x45, 0x4e, 0x44,
    0xae, 0x42, 0x60, 0x82,
];

/// 3 x 2 grey with alpha at 16 bits, rows filtered Average and Paeth.
const GREY_ALPHA16_3X2: [u8; 92] = [
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x48, 0x44, 0x52, 0x00, 0x00, 0x00,
    0x03, 0x00, 0x00, 0x00, 0x02, 0x10, 0x04, 0x00, 0x00, 0x00, 0x67, 0xed, 0x72, 0xd2, 0x00, 0x00, 0x00, 0x23, 0x49,
    0x44, 0x41, 0x54, 0x78, 0xda, 0x63, 0x16, 0x32, 0xf9, 0xff, 0xff, 0xfb, 0x73, 0xc6, 0xc6, 0xd5, 0x67, 0x0f, 0x30,
    0xb0, 0xbc, 0x3d, 0x25, 0xa8, 0xc8, 0xc8, 0xf4, 0x81, 0x21, 0xcc, 0x94, 0x99, 0x05, 0x00, 0xa4, 0x44, 0x0a, 0x52,
    0xfb, 0xb1, 0x72, 0x0d, 0x00, 0x00, 0x00, 0x00, 0x49, 0x45, 0x4e, 0x44, 0xae, 0x42, 0x60, 0x82,
];
const GREY_ALPHA16_3X2_PIXELS: [u8; 24] = [
    0x12, 0x34, 0xff, 0xff, 0x00, 0x01, 0x80, 0x00, 0xab, 0xcd, 0x00, 0x00, 0xff, 0xfe, 0x10, 0x20, 0x00, 0x00, 0x00,
    0x00, 0x01, 0x02, 0x03, 0x04,
];

/// A 1 x 1 grey image with Adam7 interlacing in its header.
const INTERLACED: [u8; 67] = [
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x48, 0x44, 0x52, 0x00, 0x00, 0x00,
    0x01, 0x00, 0x00, 0x00, 0x01, 0x08, 0x00, 0x00, 0x00, 0x01, 0x4d, 0x79, 0xab, 0xc3, 0x00, 0x00, 0x00, 0x0a, 0x49,
    0x44, 0x41, 0x54, 0x78, 0x9c, 0x63, 0x68, 0x00, 0x00, 0x00, 0x82, 0x00, 0x81, 0x77, 0xcd, 0x72, 0xb6, 0x00, 0x00,
    0x00, 0x00, 0x49, 0x45, 0x4e, 0x44, 0xae, 0x42, 0x60, 0x82,
];

/// A 1 x 1 image with a palette (colour type 3).
const PALETTE: [u8; 82] = [
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x48, 0x44, 0x52, 0x00, 0x00, 0x00,
    0x01, 0x00, 0x00, 0x00, 0x01, 0x08, 0x03, 0x00, 0x00, 0x00, 0x28, 0xcb, 0x34, 0xbb, 0x00, 0x00, 0x00, 0x03, 0x50,
    0x4c, 0x54, 0x45, 0x00, 0x00, 0x00, 0xa7, 0x7a, 0x3d, 0xda, 0x00, 0x00, 0x00, 0x0a, 0x49, 0x44, 0x41, 0x54, 0x78,
    0x9c, 0x63, 0x60, 0x00, 0x00, 0x00, 0x02, 0x00, 0x01, 0x48, 0xaf, 0xa4, 0x71, 0x00, 0x00, 0x00, 0x00, 0x49, 0x45,
    0x4e, 0x44, 0xae, 0x42, 0x60, 0x82,
];

fn image(width: u32, height: u32, color: Color, depth: Depth, pixels: &[u8]) -> Image<Alloc<'static>> {
    Image::new(width, height, color, depth, OwnVec::from_slice_in(pixels, alloc())).expect("a fixed vector's pixels are its size")
}

#[test]
fn fixed_vectors_decode_to_their_pixels() {
    let cases: [(&str, &[u8], Image<Alloc<'static>>); 4] = [
        ("GREY_1X1", &GREY_1X1, image(1, 1, Color::Grey, Depth::Eight, &[0x80])),
        ("RGB_2X4", &RGB_2X4, image(2, 4, Color::Rgb, Depth::Eight, &RGB_2X4_PIXELS)),
        ("RGB_2X4_SPLIT", &RGB_2X4_SPLIT, image(2, 4, Color::Rgb, Depth::Eight, &RGB_2X4_PIXELS)),
        (
            "GREY_ALPHA16_3X2",
            &GREY_ALPHA16_3X2,
            image(3, 2, Color::GreyAlpha, Depth::Sixteen, &GREY_ALPHA16_3X2_PIXELS),
        ),
    ];
    for (name, png, want) in &cases {
        let got = decode(png, alloc(),Limits::DEFAULT).unwrap_or_else(|e| panic!("{name}: {e}"));
        assert!(got == *want, "{name} decoded to {got:?}, not {want:?}");
    }
}

#[test]
fn the_encoder_writes_known_bytes() {
    let png = encode(&image(1, 1, Color::Grey, Depth::Eight, &[0x80]), alloc()).expect("a 1x1 image encodes");
    assert_eq!(png[..], ENCODED_GREY_1X1[..], "a 1x1 grey 0x80 encodes to other bytes");
}

#[test]
fn refusals_name_what_they_refuse() {
    let mut bad_crc = GREY_1X1;
    bad_crc[54] ^= 1;
    assert_eq!(
        decode(&bad_crc, alloc(),Limits::DEFAULT).map(|_| ()),
        Err(ImageError::Crc { chunk: crate::ChunkName(*b"IDAT"), at: 33 })
    );
    assert_eq!(decode(&INTERLACED, alloc(), Limits::DEFAULT).unwrap().pixels(), &[128]);
    assert_eq!(decode(&PALETTE, alloc(), Limits::DEFAULT).unwrap().pixels(), &[0, 0, 0, 255]);
    assert_eq!(decode(&GREY_1X1[1..], alloc(),Limits::DEFAULT).map(|_| ()), Err(ImageError::NotPng));
    assert_eq!(
        decode(&GREY_1X1[..45], alloc(),Limits::DEFAULT).map(|_| ()),
        Err(ImageError::Truncated { what: "a chunk's data and CRC", at: 33 })
    );
}

#[test]
fn the_byte_limit_is_exact() {
    let asked = decode_bytes(2, 4, Color::Rgb, Depth::Eight);
    let need = usize::try_from(asked).expect("tiny image");
    let exact = Limits { bytes: need, ..Limits::DEFAULT };
    assert!(decode(&RGB_2X4, alloc(),exact).is_ok(), "RGB_2X4 does not decode within exactly the {need} bytes it needs");
    let short = Limits { bytes: need - 1, ..Limits::DEFAULT };
    assert_eq!(
        decode(&RGB_2X4, alloc(),short).map(|_| ()),
        Err(ImageError::Limit { limit: "bytes", asked, most: asked - 1 })
    );
    let narrow = Limits { width: 1, ..Limits::DEFAULT };
    assert_eq!(
        decode(&RGB_2X4, alloc(),narrow).map(|_| ()),
        Err(ImageError::Limit { limit: "width", asked: 2, most: 1 })
    );
}

fn fixture(header: [u8; 13], palette: &[u8], alpha: &[u8], rows: &[u8]) -> OwnVec<u8, Alloc<'static>> {
    use crate::png::chunk;
    use crate::ChunkName;
    let mut bytes = OwnVec::from_slice_in(&crate::png::SIGNATURE, alloc());
    chunk(&mut bytes, ChunkName(*b"IHDR"), &header);
    if !palette.is_empty() {
        chunk(&mut bytes, ChunkName(*b"PLTE"), palette);
    }
    if !alpha.is_empty() {
        chunk(&mut bytes, ChunkName(*b"tRNS"), alpha);
    }
    let mut z = OwnVec::new_in(alloc());
    blaze_deflate::zlib(rows, Level::Fast, alloc(), &mut z).expect("compress test rows");
    chunk(&mut bytes, ChunkName(*b"IDAT"), &z);
    chunk(&mut bytes, ChunkName(*b"IEND"), &[]);
    bytes
}

#[test]
fn adam7_resets_up_at_each_pass() {
    let rows = [
        2, 0, 2, 4, 2, 20, 24, 2, 2, 2, 20, 2, 10, 12, 14,
        2, 1, 3, 2, 10, 10, 2, 10, 10,
        2, 5, 6, 7, 8, 9, 2, 10, 10, 10, 10, 10,
    ];
    let png = fixture([0,0,0,5, 0,0,0,5, 8,0,0,0,1], &[], &[], &rows);
    let img = decode(&png, alloc(), Limits::DEFAULT).expect("seven passes");
    assert!(img.pixels().iter().copied().eq(0u8..25));
}

#[test]
fn packed_samples_and_alpha() {
    let grey = fixture([0,0,0,3, 0,0,0,1, 2,0,0,0,0], &[], &[0,2], &[0,0x6f]);
    let img = crate::decode_rgba8(&grey, alloc(), Limits::DEFAULT, 3).expect("two-bit grey");
    assert_eq!(img.pixels(), &[85,85,85,255, 170,170,170,0, 255,255,255,255]);
    let png = fixture([0,0,0,2, 0,0,0,1, 1,3,0,0,0], &[5,6,7,8,9,10], &[20], &[0,0x80]);
    let img = decode(&png, alloc(), Limits::DEFAULT).expect("one-bit indexed");
    assert_eq!(img.pixels(), &[8,9,10,255, 5,6,7,20]);
    let bad = fixture([0,0,0,1, 0,0,0,1, 4,3,0,0,0], &[1,2,3], &[], &[0,0x10]);
    assert!(matches!(decode(&bad, alloc(), Limits::DEFAULT), Err(ImageError::PaletteIndex { .. })));
    let short = Limits { bytes: 9, ..Limits::DEFAULT };
    assert!(matches!(decode(&png, alloc(), short), Err(ImageError::Limit { asked: 10, .. })));
    assert!(matches!(crate::decode_rgba8(&png, alloc(), short, 1), Err(ImageError::Limit { limit: "pixels", .. })));
}
