//! The crate's promises, each stated once with its oracle and a planted bug the oracle catches:
//!
//! - inflate of deflate is the input, for every level, shape and split of either side;
//! - deflate's bytes are a function of the input and the level, never of the split;
//! - both directions agree with the reference (`miniz_oxide`, a dev-dependency);
//! - a stream that would pass the caller's bounds is refused at them, and only then: the bounds
//!   are drawn down to their least legal values (D165) and each refusal is reached;
//! - each frame's checksum is checked.

use core::fmt;

use blaze_own::{Alloc, Vec, text::format};
use blaze_sim::{Broken, Config, Expect, NoPlant, Plant, Planted, Plants, Point, PointId, Tape, check, controls};

use crate::{
    Adler32, Crc32, DeflatePlant, Error, Fed, Level, Limits, MAX_RATIO, PlantedDeflate, PlantedGzipDecoder,
    PlantedInflate, PlantedInflateInto, RATIO_SLACK, Tree, Why, ZlibDecoder, ZlibInto, adler32, crc32, gunzip,
    gzip, inflate, unzlib, unzlib_prefix, zlib,
};

/// The test's allocator (D102): the process heap's handle, never `Global`.
fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

const LOOSE: Limits = Limits { most_out: 1 << 30, most_ratio: 1 << 11, most_header: 1 << 12 };

type Buffer<T> = Vec<T, Alloc<'static>>;
type Message = blaze_own::String<Alloc<'static>>;

fn harness<E>(error: crate::DeflateError) -> Broken<E> {
    Broken::Harness(format(heap(), format_args!("{error}")).as_str().into())
}

fn empty() -> Buffer<u8> {
    Vec::new_in(heap())
}

#[test]
fn zlib_window_limits_matches_in_both_readers() {
    // Stored block of 257 zeros, then fixed codes for length 3, distance 257, EOB.
    let mut stream = Vec::from_array_in([0x08, 0x1d, 0, 1, 1, 0xfe, 0xfe], heap());
    stream.extend_from_slice(&[0; 257]);
    stream.extend_from_slice(&[3, 6, 0, 0]);
    stream.extend_from_slice(&adler32(&[0; 260]).to_be_bytes());
    let mut into = ZlibInto::new(LOOSE);
    let mut out = [0; 260];
    into.feed(&stream[..1], &mut out).expect("partial header");
    let error = into.feed(&stream[1..], &mut out).expect_err("256-byte window");
    assert!(matches!(error.why, Why::TooFar { distance: 257, .. }));
    assert_eq!(into.finish(), Err(error));
    let result = unzlib(&stream, LOOSE, heap(), &mut empty());
    assert!(matches!(result, Err(Error { why: Why::TooFar { distance: 257, .. }, .. })));
    stream[..2].copy_from_slice(&[0x78, 0x01]);
    unzlib(&stream, LOOSE, heap(), &mut empty()).expect("32 KiB window");
}

#[test]
fn frame_errors_survive_retries_and_read_ahead() {
    let mut decoder = ZlibDecoder::new_in(LOOSE, heap());
    let error = decoder.feed(&[0x78, 0x9d], &mut empty()).expect_err("FCHECK");
    assert_eq!(decoder.feed(&[3, 0, 0, 0, 0, 1], &mut empty()), Err(error));
    assert_eq!(decoder.finish(), Err(error));

    // Empty fixed block and bad Adler, followed by bytes from the next stream.
    let bytes = [0x78, 1, 3, 0, 0, 0, 0, 0, 42, 43];
    let mut decoder = ZlibDecoder::new_in(LOOSE, heap());
    let error = decoder.feed(&bytes, &mut empty()).expect_err("bad Adler");
    assert_eq!(error.at, 4);
    assert_eq!(decoder.stream_len(), 8);
    assert_eq!(decoder.finish(), Err(error));
    let mut into = ZlibInto::new(LOOSE);
    assert_eq!(into.feed(&bytes, &mut []), Err(error));
    assert_eq!(into.stream_len(), 8);

    let mut gzip = crate::GzipDecoder::new_in(LOOSE, heap());
    let error = gzip.feed(&[0x1f, 0x8c], &mut empty()).expect_err("bad magic");
    assert_eq!(gzip.feed(&[0x8b], &mut empty()), Err(error));
    assert_eq!(gzip.finish(), Err(error));
}

#[test]
fn gzip_optional_fields_and_trailer_split_at_every_byte() {
    let mut member = Vec::from_array_in([0x1f, 0x8b, 8, 0x1e, 0, 0, 0, 0, 0, 3], heap());
    member.extend_from_slice(&[4, 0, b'A', b'B', 0, 0]);
    member.extend_from_slice(b"file\0comment\0");
    let [lo, hi, ..] = crc32(&member).to_le_bytes();
    member.extend_from_slice(&[lo, hi]);
    member.extend_from_slice(&[3, 0]); // Empty final fixed block.
    let trailer = member.len();
    member.extend_from_slice(&[0; 8]);
    let limits = Limits { most_header: u32::try_from(trailer - 12).expect("short header"), ..LOOSE };
    let mut decoder = crate::GzipDecoder::new_in(limits, heap());
    let mut out = empty();
    for byte in member.chunks(1) {
        assert_eq!(decoder.finish().map_err(|e| e.why), Err(Why::Truncated));
        assert_eq!(decoder.feed(byte, &mut out).expect("split member").consumed, 1);
    }
    decoder.finish().expect("complete member");
    for offset in [0, 4] {
        member[trailer + offset] = 1;
        let mut decoder = crate::GzipDecoder::new_in(limits, heap());
        let error = decoder.feed(&member, &mut out).expect_err("corrupt trailer");
        let expected = if offset == 0 {
            Why::Crc32 { stored: 1, computed: 0 }
        } else {
            Why::Size { stored: 1, computed: 0 }
        };
        assert_eq!(error.why, expected);
        assert_eq!(error.at, crate::byte_count(trailer + offset));
        assert_eq!(decoder.stream_len(), crate::byte_count(member.len()));
        assert_eq!(decoder.feed(&[], &mut out), Err(error));
        assert_eq!(decoder.finish(), Err(error));
        member[trailer + offset] = 0;
    }
}

/// `data` deflated, written in pieces of the sizes `splits` gives (the rest in one).
fn compress(data: &[u8], level: Level, splits: &[usize], plant: impl Planted<DeflatePlant>) -> Buffer<u8> {
    let mut d = PlantedDeflate::new_planted(level, heap(), plant);
    let mut out = empty();
    let mut at = 0;
    for &size in splits {
        let end = (at + size).min(data.len());
        d.write(&data[at..end], &mut out).expect("deflate writes");
        at = end;
    }
    d.write(&data[at..], &mut out).expect("deflate writes");
    d.finish(&mut out).expect("deflate finishes");
    out
}

/// `stream` inflated, fed in pieces of the sizes `splits` gives.
fn decompress(
    stream: &[u8],
    limits: Limits,
    splits: &[usize],
    plant: impl Planted<DeflatePlant>,
) -> Result<Buffer<u8>, Error> {
    let mut i = PlantedInflate::new_planted(limits, heap(), plant);
    let mut out = empty();
    let mut at = 0usize;
    let mut sizes = splits.iter().copied().chain(core::iter::repeat(usize::MAX));
    while at < stream.len() && !i.is_done() {
        let end = at.saturating_add(sizes.next().unwrap_or(usize::MAX).max(1)).min(stream.len());
        let fed = i.feed(&stream[at..end], &mut out)?;
        // Until the stream ends, a feed takes all it is given (into the output or the bits).
        assert!(fed.done || fed.consumed == end - at, "a feed left input before the stream's end");
        at += fed.consumed;
    }
    i.finish()?;
    Ok(out)
}

/// `stream` inflated into `out` with [`crate::InflateInto`], fed in pieces; the bytes written.
fn decompress_into(stream: &[u8], out: &mut [u8], splits: &[usize]) -> Result<usize, Error> {
    let mut i = crate::InflateInto::new(LOOSE);
    let mut at = 0usize;
    let mut sizes = splits.iter().copied().chain(core::iter::repeat(usize::MAX));
    while at < stream.len() && !i.is_done() {
        let end = at.saturating_add(sizes.next().unwrap_or(usize::MAX).max(1)).min(stream.len());
        at += i.feed(&stream[at..end], out)?.consumed;
    }
    i.finish()?;
    Ok(usize::try_from(i.written()).expect("written into a slice"))
}

/// Input of a shape that tests one edge of the matcher.
fn shaped(tape: &Tape) -> Buffer<u8> {
    let len = tape.int_in(0usize..=200_000, "len");
    match tape.below(6, "shape") {
        // Random bytes: incompressible, so blocks are stored.
        0 => Vec::from_iter_in(tape.bytes(0..=len.min(70_000), "random"), heap()),
        // All one byte: matches of 258 at distance 1, overlapping their own output.
        1 => {
            let byte = tape.int_in(0u8..=255, "byte");
            Vec::from_elem_in(byte, len, heap())
        }
        // A short period: overlapping matches of every distance below it.
        2 => {
            let period = tape.bytes(1..=40, "period");
            Vec::from_iter_in(period.iter().copied().cycle().take(len), heap())
        }
        // A piece repeated at the window's edge: 32768 back is a match, 32769 is not.
        3 => {
            let piece = tape.bytes(3..=600, "piece");
            let gap = tape.int_in(32_760usize..=32_775, "gap");
            let mut data = Vec::from_slice_in(&piece, heap());
            data.extend(tape.bytes(gap..=gap, "filler"));
            data.extend_from_slice(&piece);
            data
        }
        // Text-like: few symbols, uneven counts, many short matches.
        4 => {
            let words: [&[u8]; 8] = [b"the ", b"crate ", b"blaze ", b"fn ", b"{\n", b"}\n", b"let x = ", b"0;\n"];
            let mut data = Vec::new_in(heap());
            while data.len() < len.min(60_000) {
                data.extend_from_slice(words[tape.index(words.len(), "word")]);
            }
            data
        }
        // A mix: runs, then random, then a copy of an earlier run: blocks of each kind.
        _ => {
            let mut data = Vec::from_elem_in(7u8, len.min(30_000), heap());
            data.extend(tape.bytes(0..=5_000, "noise"));
            for index in 0..data.len().min(1_000) {
                let byte = data[index];
                data.push(byte);
            }
            data
        }
    }
}

fn level(tape: &Tape) -> Level {
    *tape.pick(&[Level::Store, Level::Fast, Level::Default], "level").expect("three levels")
}

fn splits(tape: &Tape, label: &'static str) -> Buffer<usize> {
    Vec::from_iter_in(tape.vec(0..=6, label, |t| t.int_in(0usize..=70_000, label)), heap())
}

/// The round trip's invariants.
#[derive(Clone, PartialEq, Eq, Debug)]
enum TripBroken {
    /// deflate wrote other bytes for the same input split another way.
    SplitDepends { whole: usize, split: usize },
    /// Our inflater refused our own stream.
    Refused { why: Why },
    /// Our inflater read our stream as other bytes.
    Differs { len: usize, back: usize },
    /// The slice inflater refused our stream.
    SliceRefused { why: Why },
    /// The slice inflater read our stream as other bytes.
    SliceDiffers { len: usize, back: usize },
    /// A slice one byte short of the output was not refused as `OutputOver`.
    ShortNotRefused { got: Result<usize, Error> },
    /// The reference refused our stream.
    ReferenceRefuses { error: Message },
    /// The reference read our stream as other bytes.
    ReferenceDiffers,
    /// We refused the reference's stream.
    TheirsRefused { why: Why },
    /// We read the reference's stream as other bytes.
    TheirsDiffers,
}

impl fmt::Display for TripBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TripBroken::SplitDepends { whole, split } => {
                write!(f, "deflate's bytes depend on the split ({whole} vs {split} bytes)")
            }
            TripBroken::Refused { why } => write!(f, "round trip refused: {why}"),
            TripBroken::Differs { len, back } => write!(f, "round trip differs: {len} bytes in, {back} back"),
            TripBroken::SliceRefused { why } => write!(f, "the slice inflater refused: {why}"),
            TripBroken::SliceDiffers { len, back } => {
                write!(f, "the slice inflater differs: {len} bytes in, {back} back")
            }
            TripBroken::ShortNotRefused { got: Err(error) } => {
                write!(f, "a slice one byte short gave {error} instead of OutputOver")
            }
            TripBroken::ShortNotRefused { got: Ok(n) } => write!(f, "a slice one byte short accepted {n} bytes"),
            TripBroken::ReferenceRefuses { error } => write!(f, "the reference refuses our stream: {error}"),
            TripBroken::ReferenceDiffers => write!(f, "the reference reads our stream differently"),
            TripBroken::TheirsRefused { why } => write!(f, "we refuse the reference's stream: {why}"),
            TripBroken::TheirsDiffers => write!(f, "we read the reference's stream differently"),
        }
    }
}

/// The bugs planted in the round trip, each with the invariant that must catch it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum TripPlant {
    /// The deflater as it is.
    None,
    /// Every match one byte farther back: the inflater reads other bytes, or, where the match
    /// reached the stream's first byte, refuses the distance as too far.
    DistanceOffByOne,
}

impl Plants for TripPlant {}

impl Plant<TripBroken> for TripPlant {
    const NONE: Self = Self::None;
    const ALL: &'static [Self] = &[Self::DistanceOffByOne];

    fn name(self) -> &'static str {
        match self {
            Self::None => "None",
            Self::DistanceOffByOne => "DistanceOffByOne",
        }
    }

    fn breaks(self) -> Expect<TripBroken> {
        match self {
            Self::None => Expect::new("no invariant", |_| false),
            Self::DistanceOffByOne => Expect::new("wrong bytes or invalid distance", |broken| {
                matches!(broken, TripBroken::Differs { .. } | TripBroken::Refused { why: Why::TooFar { .. } })
            }),
        }
    }
}

impl TripPlant {
    /// The codec's plant this control plants.
    fn planted(self) -> DeflatePlant {
        match self {
            TripPlant::None => DeflatePlant::None,
            TripPlant::DistanceOffByOne => DeflatePlant::DistanceOffByOne,
        }
    }
}

/// The round trip's oracle.
fn round_trip(tape: &Tape, plant: impl Planted<DeflatePlant>) -> Result<(), Broken<TripBroken>> {
    let data = shaped(tape);
    let level = level(tape);
    let whole = compress(&data, level, &[], plant);
    let split = compress(&data, level, &splits(tape, "write splits"), plant);
    if whole[..] != split[..] {
        return Err(Broken::Oracle(TripBroken::SplitDepends { whole: whole.len(), split: split.len() }));
    }
    let back = decompress(&whole, LOOSE, &splits(tape, "read splits"), NoPlant)
        .map_err(|e| Broken::Oracle(TripBroken::Refused { why: e.why }))?;
    if back[..] != data[..] {
        return Err(Broken::Oracle(TripBroken::Differs { len: data.len(), back: back.len() }));
    }
    let mut flat = Vec::from_elem_in(0u8, data.len(), heap());
    let n = decompress_into(&whole, &mut flat, &splits(tape, "slice splits"))
        .map_err(|e| Broken::Oracle(TripBroken::SliceRefused { why: e.why }))?;
    if n != data.len() || flat != data {
        return Err(Broken::Oracle(TripBroken::SliceDiffers { len: data.len(), back: n }));
    }
    if !data.is_empty() {
        let mut short = Vec::from_elem_in(0u8, data.len() - 1, heap());
        let got = decompress_into(&whole, &mut short, &[]);
        if !matches!(got, Err(Error { why: Why::OutputOver { .. }, .. })) {
            return Err(Broken::Oracle(TripBroken::ShortNotRefused { got }));
        }
    }
    let theirs = miniz_oxide::inflate::decompress_to_vec(&whole)
        .map_err(|e| Broken::Oracle(TripBroken::ReferenceRefuses { error: format(heap(), format_args!("{e:?}")) }))?;
    if theirs[..] != data[..] {
        return Err(Broken::Oracle(TripBroken::ReferenceDiffers));
    }
    let reference = miniz_oxide::deflate::compress_to_vec(&data, 6);
    let ours = decompress(&reference, LOOSE, &splits(tape, "reference splits"), NoPlant)
        .map_err(|e| Broken::Oracle(TripBroken::TheirsRefused { why: e.why }))?;
    if ours[..] != data[..] {
        return Err(Broken::Oracle(TripBroken::TheirsDiffers));
    }
    Ok(())
}

#[test]
fn inflate_of_deflate_is_the_input() {
    check(Config::cases(96), |tape| round_trip(tape, NoPlant));
}

#[test]
fn every_round_trip_plant_is_caught_by_its_invariant() {
    controls(Config::cases(96), |tape, plant: TripPlant| round_trip(tape, plant.planted()));
}

#[test]
fn known_answers_from_rfc_1951() {
    let read = |bytes: &[u8]| decompress(bytes, LOOSE, &[], NoPlant);
    // A final stored block of five bytes.
    assert_eq!(&read(&[0x01, 0x05, 0x00, 0xfa, 0xff, b'h', b'e', b'l', b'l', b'o']).expect("stored")[..], b"hello");
    // A final fixed block: the literal 'a' (8 bits, 0x30 + 0x61) then the end (7 zero bits).
    assert_eq!(&read(&[0x4b, 0x04, 0x00]).expect("fixed")[..], b"a");
    // An empty final fixed block: 1, 01, then seven zero bits.
    assert_eq!(read(&[0x03, 0x00]).expect("empty").len(), 0);
    // Block type 3.
    assert_eq!(read(&[0x07]).map_err(|e| e.why).map(|_| ()), Err(Why::BlockType));
    // A stored length whose complement is wrong.
    assert_eq!(
        read(&[0x01, 0x05, 0x00, 0x00, 0x00]).map_err(|e| e.why).map(|_| ()),
        Err(Why::StoredLength { len: 5, nlen: 0 })
    );
    // A fixed block whose first symbol is a match of 3 at distance 1: nothing to copy.
    assert_eq!(read(&[0x03, 0x02]).map_err(|e| e.why).map(|_| ()), Err(Why::TooFar { distance: 1, have: 0 }));
    // The 'a' block cut short.
    assert_eq!(read(&[0x4b, 0x04]).map_err(|e| e.why).map(|_| ()), Err(Why::Truncated));
    // A dynamic block whose code-length code is one code of length 1: incomplete.
    // Header 1,10; HLIT 0, HDIST 0, HCLEN 0 (four lengths: 16, 17, 18, 0 -> 1, 0, 0, 0).
    let bits: &[(u32, u32)] = &[(1, 1), (2, 2), (0, 5), (0, 5), (0, 4), (1, 3), (0, 3), (0, 3), (0, 3)];
    assert_eq!(read(&pack_bits(bits)).map_err(|e| e.why).map(|_| ()), Err(Why::Incomplete(Tree::Precode)));
}

#[test]
fn stored_blocks_cover_empty_and_exact_boundaries() {
    for (len, blocks) in [(0, 1), (65_535, 1), (65_536, 2), (131_070, 2)] {
        let data = Vec::from_elem_in(42u8, len, heap());
        let stream = compress(&data, Level::Store, &[], NoPlant);
        assert_eq!(stream.len(), len + 5 * blocks);
        let mut out = empty();
        inflate(&stream, LOOSE, heap(), &mut out).expect("stored blocks");
        assert_eq!(&out[..], &data[..]);
    }
}

#[test]
fn ignored_alignment_bits_do_not_hide_trailing_bytes() {
    // RFC 1951 ignores the five bits after the stored block header.
    let raw = [0xf9, 0, 0, 0xff, 0xff, 42];
    let mut out = empty();
    assert_eq!(crate::inflate_prefix(&raw, LOOSE, heap(), &mut out), Ok(5));
    let literal = [0x4b, 0x04, 0x00, 42];
    assert_eq!(crate::inflate_prefix(&literal, LOOSE, heap(), &mut out), Ok(3));
    assert_eq!(out.as_slice(), b"a");
    let extra = Err(Why::AfterEnd { extra: 1 });
    assert_eq!(inflate(&raw, LOOSE, heap(), &mut empty()).map_err(|e| e.why), extra);
    let z = [0x78, 1, 3, 0, 0, 0, 0, 1, 42];
    assert_eq!(unzlib_prefix(&z, LOOSE, heap(), &mut empty()), Ok(8));
    assert_eq!(unzlib(&z, LOOSE, heap(), &mut empty()).map_err(|e| e.why), extra);
    let mut g = empty();
    gzip(&[], Level::Store, heap(), &mut g).expect("empty member");
    g.push(42);
    assert_eq!(gunzip(&g, LOOSE, heap(), &mut empty()).map_err(|e| e.why), extra);
}

/// `(value, bits)` pairs packed lowest bit first, as DEFLATE sends its fields.
fn pack_bits(fields: &[(u32, u32)]) -> Buffer<u8> {
    let (mut out, mut acc, mut n) = (Vec::new_in(heap()), 0u64, 0u32);
    for &(value, bits) in fields {
        acc |= u64::from(value) << n;
        n += bits;
        while n >= 8 {
            out.push(acc.to_le_bytes()[0]);
            acc >>= 8;
            n -= 8;
        }
    }
    if n > 0 {
        out.push(acc.to_le_bytes()[0]);
    }
    out
}

#[test]
fn checksums_known_answers() {
    assert_eq!(adler32(b"Wikipedia"), 0x11e6_0398);
    assert_eq!(adler32(b""), 1);
    assert_eq!(crc32(b"123456789"), 0xcbf4_3926);
    assert_eq!(crc32(b""), 0);
    let data = Vec::from_iter_in((0..100_000u32).map(|i| (i * 7 + i / 13).to_le_bytes()[0]), heap());
    let (mut a, mut c) = (Adler32::new(), Crc32::new());
    for piece in data.chunks(997) {
        a.update(piece);
        c.update(piece);
    }
    assert_eq!(a.finish(), adler32(&data));
    assert_eq!(c.finish(), crc32(&data));
}

/// The bomb's invariants.
#[derive(Clone, PartialEq, Eq, Debug)]
enum BombBroken {
    /// A run of zeros past the ratio was read to its end.
    NotRefused { out: usize, stream: usize },
    /// The bomb was refused, but not as `RatioOver` at its ratio.
    OtherRefusal { why: Why },
}

impl fmt::Display for BombBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BombBroken::NotRefused { out, stream } => write!(f, "bomb not refused: {out} bytes out of {stream}"),
            BombBroken::OtherRefusal { why } => write!(f, "the bomb was refused for another reason: {why}"),
        }
    }
}

/// The bugs planted in the bomb bound.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum BombPlant {
    /// The inflater as it is.
    None,
    /// The ratio is never checked: the bomb is read whole.
    RatioUnchecked,
}

impl Plants for BombPlant {}

impl Plant<BombBroken> for BombPlant {
    const NONE: Self = Self::None;
    const ALL: &'static [Self] = &[Self::RatioUnchecked];

    fn name(self) -> &'static str {
        match self {
            Self::None => "None",
            Self::RatioUnchecked => "RatioUnchecked",
        }
    }

    fn breaks(self) -> Expect<BombBroken> {
        match self {
            Self::None => Expect::new("no invariant", |_| false),
            Self::RatioUnchecked => Expect::new("BombBroken::NotRefused { .. }", |broken| {
                matches!(broken, BombBroken::NotRefused { .. })
            }),
        }
    }
}

impl BombPlant {
    /// The codec's plant this control plants.
    fn planted(self) -> DeflatePlant {
        match self {
            BombPlant::None => DeflatePlant::None,
            BombPlant::RatioUnchecked => DeflatePlant::RatioUnchecked,
        }
    }
}

/// A bomb: a long run of zeros, read with a ratio bound below its own.
fn bomb(tape: &Tape, plant: impl Planted<DeflatePlant>) -> Result<(), Broken<BombBroken>> {
    let len = tape.int_in(1usize << 20..=4 << 20, "bomb size");
    let stream = compress(&Vec::from_elem_in(0u8, len, heap()), Level::Default, &[], NoPlant);
    let limits = Limits { most_out: 1 << 30, most_ratio: 64, most_header: 0 };
    match decompress(&stream, limits, &splits(tape, "bomb splits"), plant) {
        Err(Error { why: Why::RatioOver { output, input, most_ratio: 64 }, .. })
            if output <= input * 64 + RATIO_SLACK + 258 =>
        {
            Ok(())
        }
        Err(e) => Err(Broken::Oracle(BombBroken::OtherRefusal { why: e.why })),
        Ok(out) => Err(Broken::Oracle(BombBroken::NotRefused { out: out.len(), stream: stream.len() })),
    }
}

#[test]
fn a_bomb_is_refused_at_the_ratio() {
    check(Config::cases(8), |tape| bomb(tape, NoPlant));
}

#[test]
fn every_bomb_plant_is_caught_by_its_invariant() {
    controls(Config::cases(8), |tape, plant: BombPlant| bomb(tape, plant.planted()));
}

#[test]
fn output_past_the_most_is_refused() {
    let stream = compress(&[9u8; 100_000], Level::Fast, &[], NoPlant);
    let limits = Limits { most_out: 50_000, most_ratio: 1 << 20, most_header: 0 };
    let mut out = empty();
    let got = inflate(&stream, limits, heap(), &mut out).map_err(|e| e.why);
    assert_eq!(got, Err(Why::OutputOver { most: 50_000 }));
    assert!(out.len() <= 50_000, "{} bytes written past the bound", out.len());
}

#[test]
fn ratio_excludes_read_ahead_in_both_loops() {
    // One fixed literal and seventeen matches of length 258 at distance 1.
    // The last match ends at bit 232, just before the end code.
    let mut fields = Vec::from_array_in([(3, 3), (0x89, 8)], heap());
    for _ in 0..17 {
        fields.extend_from_slice(&[(0xa3, 8), (0, 5)]);
    }
    fields.push((0, 7));
    let mut raw = pack_bits(&fields);
    let limits = Limits { most_ratio: 9, ..LOOSE };
    let why = Why::RatioOver { input: 29, output: 4387, most_ratio: 9 };
    let mut member = Vec::from_array_in([0x1f, 0x8b, 8, 0, 0, 0, 0, 0, 0, 3], heap());
    member.extend_from_slice(&raw);
    member.extend_from_slice(&crc32(&[b'a'; 4387]).to_le_bytes());
    member.extend_from_slice(&4387u32.to_le_bytes());
    assert_eq!(gunzip(&member, limits, heap(), &mut empty()).map_err(|e| e.why), Err(why));
    gunzip(&member, Limits { most_ratio: 11, ..LOOSE }, heap(), &mut empty()).expect("within ratio");

    raw.extend_from_slice(&[0; 16]);
    assert_eq!(crate::inflate_prefix(&raw, limits, heap(), &mut empty()).map_err(|e| e.why), Err(why));
    assert_eq!(decompress(&raw, limits, &[1; 30], NoPlant).map(|_| ()).map_err(|e| e.why), Err(why));
    let mut out = [0xcc; 4500];
    let mut decoder = crate::InflateInto::new(limits);
    assert_eq!(decoder.feed(&raw, &mut out).expect_err("ratio").why, why);
    assert_eq!(decoder.written(), 4129);
    assert_eq!(&out[4129..], &[0xcc; 371]);
}

#[test]
fn empty_zlib_requires_the_complete_checksum_even_at_zero_limit() {
    let limits = Limits { most_out: 0, ..LOOSE };
    let frame = [0x08, 0x1d, 3, 0, 0, 0, 0, 1];
    for keep in 0..frame.len() {
        let mut decoder = ZlibInto::new(limits);
        decoder.feed(&frame[..keep], &mut []).expect("valid prefix");
        assert_eq!(decoder.finish().map_err(|e| e.why), Err(Why::Truncated));
    }
    unzlib(&frame, limits, heap(), &mut empty()).expect("empty frame");
    let mut corrupt = frame;
    corrupt[7] = 0;
    let mut decoder = ZlibInto::new(limits);
    decoder.feed(&corrupt[..7], &mut []).expect("partial checksum");
    let error = decoder.feed(&corrupt[7..], &mut []).expect_err("Adler-32");
    assert_eq!(error.why, Why::Adler32 { stored: 0, computed: 1 });
    let err = unzlib(&[0x88, 0x1c], limits, heap(), &mut empty()).expect_err("64 KiB window");
    assert_eq!(err.why, Why::ZlibHeader { cmf: 0x88, flg: 0x1c });
    let literal = [0x08, 0x1d, 0x4b, 4, 0, 0, 0x62, 0, 0x62];
    let mut out = [0xcc];
    let err = ZlibInto::new(limits).feed(&literal, &mut out).expect_err("zero limit");
    assert_eq!(err.why, Why::OutputOver { most: 0 });
    assert_eq!(out, [0xcc]);
}

/// The bounds' invariants: a reader refuses at a bound only when the stream passes it, and
/// never reads past one.
#[derive(Clone, PartialEq, Eq, Debug)]
enum BoundBroken {
    /// A member that passes a bound was read whole.
    Passed { bound: &'static str, limits: Limits, out: usize, body: usize, name: Option<usize> },
    /// A member was refused at a bound it does not pass.
    RefusedEarly { why: Why, limits: Limits, out: usize, body: usize, name: Option<usize> },
    /// A member within its bounds was refused for another reason.
    Refused { why: Why },
    /// A member was read as other bytes.
    Differs { len: usize, back: usize },
}

impl fmt::Display for BoundBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BoundBroken::Passed { bound, limits, out, body, name } => write!(
                f,
                "a member past its {bound} was read: {out} bytes from a {body}-byte body, name {name:?}, \
                 limits {limits:?}"
            ),
            BoundBroken::RefusedEarly { why, limits, out, body, name } => write!(
                f,
                "a member refused ({why}) within its bounds: {out} bytes from a {body}-byte body, name \
                 {name:?}, limits {limits:?}"
            ),
            BoundBroken::Refused { why } => write!(f, "a member was refused: {why}"),
            BoundBroken::Differs { len, back } => write!(f, "a member of {len} bytes read back as {back}"),
        }
    }
}

impl blaze_sim::Limits for Limits {
    /// The bounds the crate's tests read with; the crate itself ships none (every field is its
    /// caller's choice).
    const SHIPPED: Limits = LOOSE;

    fn draw(tape: &Tape) -> Limits {
        Limits {
            most_out: tape.limit(LOOSE.most_out, 0, "most out"),
            most_ratio: tape.limit(LOOSE.most_ratio, 0, "most ratio"),
            most_header: tape.limit(LOOSE.most_header, 0, "most header"),
        }
    }
}

/// Where the bounds' simulation has to get: each bound refusing a member.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum BoundPoint {
    /// `Limits::most_out` refused the output.
    OutputOver,
    /// `Limits::most_ratio` refused the output.
    RatioOver,
    /// `Limits::most_header` refused a gzip header.
    GzipHeaderOver,
}

impl BoundPoint {
    const fn point_id(self) -> PointId {
        PointId::from_points_macro(match self {
            Self::OutputOver => concat!(module_path!(), "::BoundPoint::OutputOver"),
            Self::RatioOver => concat!(module_path!(), "::BoundPoint::RatioOver"),
            Self::GzipHeaderOver => concat!(module_path!(), "::BoundPoint::GzipHeaderOver"),
        })
    }
}

impl Point for BoundPoint {
    const ALL: &'static [Self] = &[Self::OutputOver, Self::RatioOver, Self::GzipHeaderOver];
    const IDS: &'static [PointId] = &[
        Self::OutputOver.point_id(),
        Self::RatioOver.point_id(),
        Self::GzipHeaderOver.point_id(),
    ];

    fn id(self) -> PointId {
        self.point_id()
    }
}

/// One member, written here with a name of a drawn length or none, read under drawn bounds.
fn bounds(tape: &Tape) -> Result<(), Broken<BoundBroken>> {
    let limits: Limits = tape.limits();
    let data = match tape.coin("zeros or random") {
        true => Vec::from_elem_in(0u8, tape.int_in(0usize..=20_000, "zeros"), heap()),
        false => Vec::from_iter_in(tape.bytes(0..=2_000, "random"), heap()),
    };
    let name = match tape.coin("named") {
        true => Some(tape.int_in(0usize..=40, "name length")),
        false => None,
    };
    let mut body = empty();
    crate::deflate(&data, level(tape), heap(), &mut body).map_err(harness)?;
    let flags = match name {
        Some(_) => 0x08,
        None => 0,
    };
    let mut member = Vec::from_array_in([0x1f, 0x8b, 8, flags, 0, 0, 0, 0, 0, 3], heap());
    if let Some(len) = name {
        member.extend(core::iter::repeat(b'n').take(len));
        member.push(0);
    }
    member.extend_from_slice(&body);
    member.extend_from_slice(&crc32(&data).to_le_bytes());
    member.extend_from_slice(&u32::try_from(data.len()).expect("bounded test input").to_le_bytes());

    let (out, body) = (data.len(), body.len());
    let out_len = crate::byte_count(out);
    // The trailer contributes no DEFLATE input to the ratio.
    let most_by_ratio = crate::byte_count(body).saturating_mul(limits.most_ratio).saturating_add(RATIO_SLACK);
    let header_past = name.is_some_and(|len| crate::byte_count(len + 1) > u64::from(limits.most_header));
    let early = |why| Broken::Oracle(BoundBroken::RefusedEarly { why, limits, out, body, name });
    let mut back = empty();
    match gunzip(&member, limits, heap(), &mut back) {
        Ok(()) => {
            let passed = |bound| Err(Broken::Oracle(BoundBroken::Passed { bound, limits, out, body, name }));
            if header_past {
                return passed("most header");
            }
            if out_len > limits.most_out {
                return passed("most out");
            }
            if out_len > most_by_ratio {
                return passed("most ratio");
            }
            if back[..] != data[..] {
                return Err(Broken::Oracle(BoundBroken::Differs { len: out, back: back.len() }));
            }
            Ok(())
        }
        Err(Error { why: why @ Why::GzipHeaderOver { most }, .. }) => {
            tape.reach(BoundPoint::GzipHeaderOver);
            match header_past && most == limits.most_header {
                true => Ok(()),
                false => Err(early(why)),
            }
        }
        Err(Error { why: why @ Why::OutputOver { most }, .. }) => {
            tape.reach(BoundPoint::OutputOver);
            match out_len > limits.most_out && most == limits.most_out && crate::byte_count(back.len()) <= most {
                true => Ok(()),
                false => Err(early(why)),
            }
        }
        Err(Error { why: why @ Why::RatioOver { input, output, most_ratio }, .. }) => {
            tape.reach(BoundPoint::RatioOver);
            let said = input.saturating_mul(most_ratio).saturating_add(RATIO_SLACK);
            match most_ratio == limits.most_ratio && output > said && crate::byte_count(back.len()) <= said {
                true => Ok(()),
                false => Err(early(why)),
            }
        }
        Err(e) => Err(Broken::Oracle(BoundBroken::Refused { why: e.why })),
    }
}

#[test]
fn each_bound_refuses_at_itself_and_nowhere_else() {
    check(Config::cases(256).must_reach_points(<BoundPoint as Point>::IDS), bounds);
}

#[test]
fn zlib_round_trip_and_prefix() {
    check(Config::cases(32), |tape| -> Result<(), Broken<TripBroken>> {
        let data = shaped(tape);
        let level = level(tape);
        let mut first = empty();
        zlib(&data, level, heap(), &mut first).map_err(harness)?;
        let theirs = miniz_oxide::inflate::decompress_to_vec_zlib(&first)
            .map_err(|e| Broken::Oracle(TripBroken::ReferenceRefuses { error: format(heap(), format_args!("{e:?}")) }))?;
        if theirs[..] != data[..] {
            return Err(Broken::Oracle(TripBroken::ReferenceDiffers));
        }
        let refused = |e: Error| Broken::Oracle(TripBroken::Refused { why: e.why });
        // Two streams end to end, as a git pack has them: the first's length is found.
        let mut both = Vec::from_slice_in(&first, heap());
        zlib(b"second", Level::Fast, heap(), &mut both).map_err(harness)?;
        let mut out = empty();
        let len = unzlib_prefix(&both, LOOSE, heap(), &mut out).map_err(refused)?;
        if len != first.len() || out[..] != data[..] {
            return Err(Broken::Oracle(TripBroken::Differs { len: first.len(), back: len }));
        }
        let mut second = empty();
        unzlib(&both[len..], LOOSE, heap(), &mut second).map_err(refused)?;
        if &second[..] != b"second" {
            return Err(Broken::Oracle(TripBroken::Differs { len: 6, back: second.len() }));
        }
        // Fed a byte at a time, the same.
        let mut z = ZlibDecoder::new_in(LOOSE, heap());
        let mut piecewise = empty();
        for byte in first.iter() {
            z.feed(core::slice::from_ref(byte), &mut piecewise).map_err(refused)?;
        }
        z.finish().map_err(refused)?;
        if piecewise[..] != data[..] {
            return Err(Broken::Oracle(TripBroken::Differs { len: data.len(), back: piecewise.len() }));
        }
        // Into a slice, a byte at a time, the same; the bytes after it stay its next thing's.
        let mut z = ZlibInto::new(LOOSE);
        let mut flat = Vec::from_elem_in(0u8, data.len(), heap());
        let mut at = 0;
        while !z.finish().is_ok() && at < both.len() {
            at += z.feed(&both[at..at + 1], &mut flat).map_err(refused)?.consumed;
        }
        z.finish().map_err(refused)?;
        let written = usize::try_from(z.written()).expect("written into a slice");
        if flat != data || written != data.len() || z.stream_len() != crate::byte_count(first.len()) {
            return Err(Broken::Oracle(TripBroken::SliceDiffers { len: data.len(), back: written }));
        }
        Ok(())
    });
}

#[test]
fn zlib_checks_its_adler32() {
    let mut stream = empty();
    zlib(b"some bytes to check", Level::Default, heap(), &mut stream).expect("zlib");
    let last = stream.len() - 1;
    stream[last] ^= 1;
    let got = unzlib(&stream, LOOSE, heap(), &mut empty()).map_err(|e| e.why);
    assert!(matches!(got, Err(Why::Adler32 { .. })), "{got:?}");
    assert_eq!(
        unzlib(&[0x78, 0x9d, 0x03, 0x00], LOOSE, heap(), &mut empty()).map_err(|e| e.why),
        Err(Why::ZlibHeader { cmf: 0x78, flg: 0x9d })
    );
}

/// The gzip reader's invariants.
#[derive(Clone, PartialEq, Eq, Debug)]
enum GzipBroken {
    /// A member read as other bytes.
    Differs { len: usize, back: usize },
    /// A good member refused.
    Refused { why: Why },
    /// A member whose CRC was corrupted read as good.
    CorruptAccepted,
    /// A member whose CRC was corrupted refused, but not for its CRC.
    CorruptRefusedOtherwise { why: Why },
}

impl fmt::Display for GzipBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            GzipBroken::Differs { len, back } => write!(f, "gzip round trip differs: {len} bytes in, {back} back"),
            GzipBroken::Refused { why } => write!(f, "gzip round trip refused: {why}"),
            GzipBroken::CorruptAccepted => write!(f, "corrupt CRC not refused: the member was read"),
            GzipBroken::CorruptRefusedOtherwise { why } => write!(f, "corrupt CRC refused for another reason: {why}"),
        }
    }
}

/// The bugs planted in the gzip reader.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum GzipPlant {
    /// The reader as it is.
    None,
    /// Any trailer CRC is taken: a corrupted one is read as good.
    GzipCrcUnchecked,
}

impl Plants for GzipPlant {}

impl Plant<GzipBroken> for GzipPlant {
    const NONE: Self = Self::None;
    const ALL: &'static [Self] = &[Self::GzipCrcUnchecked];

    fn name(self) -> &'static str {
        match self {
            Self::None => "None",
            Self::GzipCrcUnchecked => "GzipCrcUnchecked",
        }
    }

    fn breaks(self) -> Expect<GzipBroken> {
        match self {
            Self::None => Expect::new("no invariant", |_| false),
            Self::GzipCrcUnchecked => Expect::new("GzipBroken::CorruptAccepted", |broken| {
                matches!(broken, GzipBroken::CorruptAccepted)
            }),
        }
    }
}

impl GzipPlant {
    /// The codec's plant this control plants.
    fn planted(self) -> DeflatePlant {
        match self {
            GzipPlant::None => DeflatePlant::None,
            GzipPlant::GzipCrcUnchecked => DeflatePlant::GzipCrcUnchecked,
        }
    }
}

/// gzip: a member written here or by hand, read back in pieces, its CRC checked.
fn gzip_case(tape: &Tape, plant: impl Planted<DeflatePlant>) -> Result<(), Broken<GzipBroken>> {
    let data = shaped(tape);
    let mut member = empty();
    gzip(&data, level(tape), heap(), &mut member).map_err(harness)?;
    let corrupt = tape.coin("corrupt the CRC");
    if corrupt {
        let at = member.len() - 8 + tape.index(4, "CRC byte");
        member[at] ^= 1 << tape.below(8, "bit");
    }
    let mut g = PlantedGzipDecoder::new_planted(LOOSE, heap(), plant);
    let mut out = empty();
    let mut at = 0usize;
    let mut result = Ok(());
    for size in splits(tape, "gzip splits").into_iter().chain(core::iter::once(usize::MAX)) {
        let end = at.saturating_add(size.max(1)).min(member.len());
        match g.feed(&member[at..end], &mut out) {
            Ok(fed) => at += fed.consumed,
            Err(e) => {
                result = Err(e);
                break;
            }
        }
    }
    let result = result.and_then(|()| g.finish());
    match (corrupt, result) {
        (false, Ok(())) if out[..] == data[..] => Ok(()),
        (false, Ok(())) => Err(Broken::Oracle(GzipBroken::Differs { len: data.len(), back: out.len() })),
        (false, Err(e)) => Err(Broken::Oracle(GzipBroken::Refused { why: e.why })),
        (true, Err(Error { why: Why::Crc32 { .. }, .. })) => Ok(()),
        (true, Ok(())) => Err(Broken::Oracle(GzipBroken::CorruptAccepted)),
        (true, Err(e)) => Err(Broken::Oracle(GzipBroken::CorruptRefusedOtherwise { why: e.why })),
    }
}

#[test]
fn gzip_round_trip_and_crc() {
    check(Config::cases(48), |tape| gzip_case(tape, NoPlant));
}

#[test]
fn every_gzip_plant_is_caught_by_its_invariant() {
    controls(Config::cases(48), |tape, plant: GzipPlant| gzip_case(tape, plant.planted()));
}

#[test]
fn gzip_header_fields_and_bounds() {
    // A member with every optional field, as other writers make it.
    let mut body = empty();
    crate::deflate(b"payload", Level::Fast, heap(), &mut body).expect("deflate");
    let mut member = Vec::from_array_in([0x1f, 0x8b, 8, 0x02 | 0x04 | 0x08 | 0x10, 1, 2, 3, 4, 0, 3], heap());
    member.extend_from_slice(&[3, 0, b'x', b'y', b'z']);
    member.extend_from_slice(b"name.tar\0a comment\0");
    let [lo, hi, ..] = crc32(&member).to_le_bytes();
    member.extend_from_slice(&[lo, hi]);
    member.extend_from_slice(&body);
    member.extend_from_slice(&crc32(b"payload").to_le_bytes());
    member.extend_from_slice(&7u32.to_le_bytes());
    let mut out = empty();
    gunzip(&member, LOOSE, heap(), &mut out).expect("a member with every field");
    assert_eq!(&out[..], b"payload");

    // The header bound: a name with no end is refused at it, not buffered.
    let mut endless = Vec::from_array_in([0x1f, 0x8b, 8, 0x08, 0, 0, 0, 0, 0, 3], heap());
    endless.extend(core::iter::repeat(b'n').take(10_000));
    let limits = Limits { most_header: 100, ..LOOSE };
    let got = gunzip(&endless, limits, heap(), &mut empty()).map_err(|e| e.why);
    assert_eq!(got, Err(Why::GzipHeaderOver { most: 100 }));

    // A wrong header CRC, a wrong magic, a reserved flag.
    let at = member.len() - body.len() - 9;
    member[at] ^= 0xff;
    assert!(matches!(gunzip(&member, LOOSE, heap(), &mut empty()).map_err(|e| e.why), Err(Why::GzipHeaderCrc { .. })));
    assert_eq!(
        gunzip(&[0x1f, 0x8c], LOOSE, heap(), &mut empty()).map_err(|e| e.why),
        Err(Why::GzipMagic { id1: 0x1f, id2: 0x8c })
    );
    assert_eq!(gunzip(&[0x1f, 0x8b, 8, 0x20], LOOSE, heap(), &mut empty()).map_err(|e| e.why), Err(Why::GzipFlags(0x20)));
}

#[test]
fn encoder_refusals_are_terminal() {
    use blaze_own::testing::FailAt;
    // Fail each of the input, hash, chain and symbol allocations in turn.
    for at in 0..4 {
        let alloc = FailAt::at(heap(), at);
        let mut encoder = crate::Deflate::new_in(Level::Fast, &alloc);
        let mut out = empty();
        let result = encoder.write(b"abc", &mut out).and_then(|()| encoder.finish(&mut out));
        assert!(matches!(result, Err(crate::DeflateError::Alloc(_))));
        assert_eq!(encoder.finish(&mut out), result);
        assert!(out.is_empty());
    }
    let fail = FailAt::at(heap(), 0);
    let mut out = Vec::new_in(&fail);
    let mut encoder = crate::Deflate::new_in(Level::Store, heap());
    let result = encoder.write(&Vec::from_elem_in(0, 140_000, heap()), &mut out);
    assert!(matches!(result, Err(crate::DeflateError::Alloc(_))));
    assert_eq!(encoder.write(b"more", &mut out), result);
    assert_eq!(encoder.finish(&mut out), result);
    assert!(out.is_empty());
}

#[test]
fn inflater_scratch_refusals_are_terminal() {
    for at in 0..2 {
        let fail = blaze_own::testing::FailAt::at(heap(), at);
        let mut decoder = crate::Inflate::new_in(LOOSE, &fail);
        let mut out = empty();
        let error = decoder.feed(&[3, 0], &mut out).expect_err("scratch");
        assert!(matches!(error.why, Why::Alloc(_)));
        assert_eq!(decoder.finish(), Err(error));
        assert_eq!(decoder.feed(&[], &mut out), Err(error));
        assert!(out.is_empty());
        assert_eq!(fail.seen(), at + 1);
    }
}

#[test]
fn split_gzip_matches_one_shot() {
    let mut encoder = crate::GzipEncoder::new_in(Level::Default, heap());
    let mut out = empty();
    encoder.write(b"one", &mut out).expect("first piece");
    encoder.write(b"two", &mut out).expect("second piece");
    encoder.finish(&mut out).expect("trailer");
    let mut whole = empty();
    gzip(b"onetwo", Level::Default, heap(), &mut whole).expect("member");
    assert_eq!(out.as_slice(), whole.as_slice());
}

#[test]
fn a_large_write_keeps_only_bounded_scratch() {
    let scratch = blaze_own::testing::Counting::new(heap());
    let mut encoder = crate::Deflate::new_in(Level::Store, &scratch);
    let mut out = empty();
    let data = Vec::from_elem_in(0, 2_000_000, heap());
    encoder.write(&data, &mut out).expect("write");
    assert!(scratch.live_bytes() < data.len());
    encoder.finish(&mut out).expect("finish");
    assert_eq!(decompress(&out, LOOSE, &[], NoPlant).expect("inflate")[..], data[..]);
}

#[test]
fn framing_preserves_fault_at_max_offset() {
    let error = Error::new(crate::Format::Deflate, u64::MAX - 1, Why::Truncated);
    assert_eq!(error.framed(crate::Format::Zlib, 2), Error::new(crate::Format::Zlib, u64::MAX, Why::Truncated));
}

#[test]
fn vector_helpers_bound_extreme_arguments() {
    use crate::simd::{adler_run, adler_run_scalar, match_len, match_len_scalar};
    for (a, from, expected) in [(0, 0, 17), (usize::MAX, 0, 0), (0, usize::MAX, 17)] {
        assert_eq!(match_len(&[1; 18], a, 1, from, usize::MAX), expected);
        assert_eq!(match_len_scalar(&[1; 18], a, 1, from, usize::MAX), expected);
    }
    assert_eq!(adler_run(u32::MAX, u32::MAX, &[1; 33]), (32, 527));
    assert_eq!(adler_run_scalar(u32::MAX, u32::MAX, &[1; 33]), (32, 527));
}

#[test]
fn deflate_is_deterministic_across_runs() {
    // Equal input and level, equal bytes: the record keys of compressed records rest on it.
    let data = Vec::from_iter_in((0..300_000u32).map(|i| (i.wrapping_mul(i) >> 7).to_le_bytes()[0]), heap());
    for level in [Level::Store, Level::Fast, Level::Default] {
        let a = compress(&data, level, &[], NoPlant);
        let b = compress(&data, level, &[1, 2, 3, 65_536, 100_000], NoPlant);
        assert!(a[..] == b[..], "{level:?}: bytes differ by split");
    }
}

/// What one decoder made of a stream fed in pieces: each feed's answer, then the output.
fn run_into<P: Planted<DeflatePlant>>(
    mut i: PlantedInflateInto<P>,
    stream: &[u8],
    room: usize,
    splits: &[usize],
) -> (Buffer<Result<Fed, Error>>, Buffer<u8>) {
    let mut out = Vec::from_elem_in(0u8, room, heap());
    let mut feeds = Vec::new_in(heap());
    let mut at = 0usize;
    let mut sizes = splits.iter().copied().chain(core::iter::repeat(usize::MAX));
    while at < stream.len() && !i.is_done() {
        let end = at.saturating_add(sizes.next().unwrap_or(usize::MAX).max(1)).min(stream.len());
        let fed = i.feed(&stream[at..end], &mut out);
        feeds.push(fed);
        match fed {
            Ok(fed) => {
                assert!(fed.consumed <= end - at);
                assert_eq!(fed.done, i.is_done());
                assert!(fed.done || fed.consumed == end - at, "a feed left input before the stream's end");
                at += fed.consumed;
            }
            Err(_) => break,
        }
    }
    feeds.push(i.finish().map(|()| Fed { consumed: 0, done: true }));
    out.truncate(usize::try_from(i.written()).expect("written into a slice"));
    (feeds, out)
}

/// The fast loop's invariants against its twin.
#[derive(Clone, PartialEq, Eq, Debug)]
enum FastBroken {
    /// The fast loop answered a feed otherwise than the careful decoder.
    Answers { fast: Message, careful: Message },
    /// The fast loop wrote other bytes.
    Bytes { fast: usize, careful: usize },
}

impl fmt::Display for FastBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FastBroken::Answers { fast, careful } => {
                write!(f, "the fast loop answers {fast}, the careful decoder {careful}")
            }
            FastBroken::Bytes { fast, careful } => {
                write!(f, "the fast loop wrote other bytes ({fast} and {careful})")
            }
        }
    }
}

/// The bugs planted in the fast loop.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum FastPlant {
    /// The fast loop as it is.
    None,
    /// Every match copied from one byte farther back: the answers agree, the bytes do not.
    FastDistanceOffByOne,
}

impl Plants for FastPlant {}

impl Plant<FastBroken> for FastPlant {
    const NONE: Self = Self::None;
    const ALL: &'static [Self] = &[Self::FastDistanceOffByOne];

    fn name(self) -> &'static str {
        match self {
            Self::None => "None",
            Self::FastDistanceOffByOne => "FastDistanceOffByOne",
        }
    }

    fn breaks(self) -> Expect<FastBroken> {
        match self {
            Self::None => Expect::new("no invariant", |_| false),
            Self::FastDistanceOffByOne => Expect::new("FastBroken::Bytes { .. }", |broken| {
                matches!(broken, FastBroken::Bytes { .. })
            }),
        }
    }
}

impl FastPlant {
    /// The codec's plant this control plants.
    fn planted(self) -> DeflatePlant {
        match self {
            FastPlant::None => DeflatePlant::None,
            FastPlant::FastDistanceOffByOne => DeflatePlant::FastDistanceOffByOne,
        }
    }
}

/// The fast loop's oracle: the careful decoder alone, fed the same, answers the same at every
/// feed (equal errors at equal offsets) and writes the same bytes.
fn fast_equals_careful(
    stream: &[u8],
    limits: Limits,
    room: usize,
    splits: &[usize],
    plant: impl Planted<DeflatePlant>,
) -> Result<(), Broken<FastBroken>> {
    let fast = run_into(PlantedInflateInto::new_planted(limits, plant), stream, room, splits);
    let careful = run_into(crate::InflateInto::careful(limits), stream, room, splits);
    if fast.0 != careful.0 {
        return Err(Broken::Oracle(FastBroken::Answers {
            fast: format(heap(), format_args!("{:?}", fast.0)),
            careful: format(heap(), format_args!("{:?}", careful.0)),
        }));
    }
    if fast.1 != careful.1 {
        return Err(Broken::Oracle(FastBroken::Bytes { fast: fast.1.len(), careful: careful.1.len() }));
    }
    Ok(())
}

/// The streams the twin test reads: the crate's own source by every encoder at hand.
fn corpus() -> Buffer<Buffer<u8>> {
    let files: [&[u8]; 4] =
        [include_bytes!("inflate.rs"), include_bytes!("deflate.rs"), include_bytes!("tables.rs"), include_bytes!("tests.rs")];
    let mut streams = Vec::new_in(heap());
    for file in files {
        for level in [Level::Store, Level::Fast, Level::Default] {
            streams.push(compress(file, level, &[], NoPlant));
        }
        for level in [1, 6, 9] {
            streams.push(Vec::from_iter_in(miniz_oxide::deflate::compress_to_vec(file, level), heap()));
        }
    }
    streams
}

#[test]
fn the_fast_loop_equals_the_careful_decoder() {
    let streams = corpus();
    check(Config::cases(300), |tape| {
        let mut stream = match tape.coin("corpus or shaped") {
            true => Vec::from_slice_in(&streams[tape.index(streams.len(), "stream")], heap()),
            false => compress(&shaped(tape), level(tape), &[], NoPlant),
        };
        // A truncation, a corrupted byte, both or neither.
        if tape.coin("truncate") && !stream.is_empty() {
            stream.truncate(tape.index(stream.len(), "keep"));
        }
        if tape.coin("corrupt") && !stream.is_empty() {
            let at = tape.index(stream.len(), "corrupt at");
            stream[at] ^= 1 + tape.int_in(0u8..=254, "by");
        }
        // Room short of, at, or past the output, and bounds the stream may meet.
        let room = tape.int_in(0usize..=400_000, "room");
        let limits = Limits {
            most_out: tape.int_in(0u64..=400_000, "most out"),
            most_ratio: *tape.pick(&[1u64, 4, 64, MAX_RATIO], "ratio").expect("ratios"),
            most_header: 0,
        };
        fast_equals_careful(&stream, limits, room, &splits(tape, "feed splits"), NoPlant)
    });
}

/// The fast loop's control: a periodic input at the fast level, all matches of short distance.
fn fast_periodic(tape: &Tape, plant: impl Planted<DeflatePlant>) -> Result<(), Broken<FastBroken>> {
    let period = tape.bytes(2..=15, "period");
    let len = tape.int_in(2_000usize..=20_000, "len");
    let data = Vec::from_iter_in(period.iter().copied().cycle().take(len), heap());
    let stream = compress(&data, Level::Fast, &[], NoPlant);
    fast_equals_careful(&stream, LOOSE, data.len() + 300, &[], plant)
}

#[test]
fn every_fast_loop_plant_is_caught_by_its_invariant() {
    controls(Config::cases(64), |tape, plant: FastPlant| fast_periodic(tape, plant.planted()));
}

#[test]
fn the_fast_loop_equals_the_careful_decoder_at_every_truncation() {
    let file = include_bytes!("tables.rs");
    let ours = compress(file, Level::Default, &[], NoPlant);
    let theirs = miniz_oxide::deflate::compress_to_vec(file, 9);
    for stream in [ours.as_slice(), theirs.as_slice()] {
        for keep in 0..=stream.len() {
            if let Err(why) = fast_equals_careful(&stream[..keep], LOOSE, file.len() + 300, &[], NoPlant) {
                panic!("cut at {keep} of {}: {why}", stream.len());
            }
        }
    }
}

#[test]
fn dynamic_lengths_reject_invalid_precodes_and_repeats() {
    // Final dynamic block, 257 literal/length and one distance length.
    // Precode order is 16, 17, 18, 0. A one-bit code for both 16 and 18
    // leaves no space for 17. Otherwise bit 0 repeats the previous length
    // and bit 1 emits 11 to 138 zeros.
    for (len17, runs, expected) in [
        (1, &[][..], Why::Oversubscribed(Tree::Precode)),
        (0, &[(0, 1), (0, 2)][..], Why::RepeatFirst),
        (0, &[(1, 1), (127, 7), (1, 1), (110, 7)][..], Why::RepeatPastEnd),
        (0, &[(1, 1), (127, 7), (1, 1), (109, 7)][..], Why::NoEndOfBlock),
    ] {
        let mut fields = Vec::from_array_in([(5, 3), (0, 14), (1, 3), (len17, 3), (1, 3), (0, 3)], heap());
        fields.extend_from_slice(runs);
        let stream = pack_bits(&fields);
        let splits = [1; 6];
        assert_eq!(decompress(&stream, LOOSE, &splits, NoPlant).map(|_| ()).map_err(|e| e.why), Err(expected));
        assert_eq!(decompress_into(&stream, &mut [], &[]).map_err(|e| e.why), Err(expected));
    }
}

#[test]
fn short_repeats_cannot_cross_the_end_of_the_distance_table() {
    // Precode 1 emits 138 + 118 zeros, leaving only two lengths.
    // Precode 0 is either 16 or 17, both repeating at least three.
    for (len16, len17, extra) in [(1, 0, 2), (0, 1, 3)] {
        let stream = pack_bits(&[
            (5, 3), (0, 14), (len16, 3), (len17, 3), (1, 3), (0, 3),
            (1, 1), (127, 7), (1, 1), (107, 7), (0, 1), (0, extra),
        ]);
        assert_eq!(decompress_into(&stream, &mut [], &[1; 6]).map_err(|e| e.why), Err(Why::RepeatPastEnd));
        assert_eq!(inflate(&stream, LOOSE, heap(), &mut empty()).map_err(|e| e.why), Err(Why::RepeatPastEnd));
    }
}

#[test]
fn reserved_fixed_literals_stop_both_decoders() {
    for (symbol, bits) in [(286, 0x63), (287, 0xe3)] {
        // Give the fast loop enough input and output for a full match.
        let mut stream = pack_bits(&[(3, 3), (bits, 8)]);
        stream.resize(16, 0);
        let why = Why::BadSymbol { tree: Tree::Literals, symbol };
        assert_eq!(inflate(&stream, LOOSE, heap(), &mut empty()).map_err(|e| e.why), Err(why));
        assert_eq!(decompress_into(&stream, &mut [0; 258], &[]).map_err(|e| e.why), Err(why));
    }
}

/// The vector routines' invariant: each equals its scalar twin.
#[derive(Clone, PartialEq, Eq, Debug)]
enum SimdBroken {
    MatchLen { vector: usize, scalar: usize, a: usize, b: usize, from: usize, most: usize },
    AdlerRun { vector: (u32, u32), scalar: (u32, u32), len: usize },
}

impl fmt::Display for SimdBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SimdBroken::MatchLen { vector, scalar, a, b, from, most } => {
                write!(f, "match_len {vector}, its twin {scalar} (a {a}, b {b}, from {from}, most {most})")
            }
            SimdBroken::AdlerRun { vector, scalar, len } => {
                write!(f, "adler_run {vector:?}, its twin {scalar:?} over {len} bytes")
            }
        }
    }
}

/// Each vector routine equals its scalar twin on random input at every alignment.
#[test]
fn vector_routines_equal_their_scalar_twins() {
    use crate::simd::{adler_run, adler_run_scalar, match_len, match_len_scalar};
    check(Config::cases(400), |tape| -> Result<(), Broken<SimdBroken>> {
        // Two copies of a piece with a few bytes changed: long agreements that end anywhere.
        let piece = tape.bytes(0..=600, "piece");
        let skew = tape.int_in(0usize..=31, "skew");
        let mut data = tape.bytes(skew..=skew, "lead");
        let a = data.len();
        data.extend_from_slice(&piece);
        let b = data.len() + tape.int_in(0usize..=17, "gap");
        data.resize(b, 0);
        data.extend_from_slice(&piece);
        for _ in 0..tape.int_in(0usize..=3, "changes") {
            if !piece.is_empty() {
                let at = b + tape.index(piece.len(), "changed at");
                data[at] = data[at].wrapping_add(1 + tape.int_in(0u8..=254, "by"));
            }
        }
        let most = piece.len();
        let from = tape.int_in(0usize..=most.min(3), "from");
        let (vector, scalar) = (match_len(&data, a, b, from, most), match_len_scalar(&data, a, b, from, most));
        if vector != scalar {
            return Err(Broken::Oracle(SimdBroken::MatchLen { vector, scalar, a, b, from, most }));
        }
        let run = &data[skew..data.len().min(skew + 5_552)];
        let start = (tape.int_in(1u32..=65_520, "a"), tape.int_in(0u32..=65_520, "b"));
        let (vector, scalar) = (adler_run(start.0, start.1, run), adler_run_scalar(start.0, start.1, run));
        if vector != scalar {
            return Err(Broken::Oracle(SimdBroken::AdlerRun { vector, scalar, len: run.len() }));
        }
        Ok(())
    });
}

#[test]
fn dynamic_distance_slots_and_missing_codes() {
    // Precode 0 sends length 1, precode 1 sends 11..138 zeros.
    for hdist in [30, 31] {
        for (hlit, bit, bad) in [
            (0, 0, None),
            (0, 1, Some(Tree::Literals)),
            (1, 1, Some(Tree::Distances)),
        ] {
            let mut fields = Vec::from_array_in([
                (5, 3), (hlit, 5), (hdist, 5), (14, 4),
                (0, 6), (1, 3), (0, 32), (0, 10), (1, 3),
                (1, 1), (127, 7), (1, 1), (107, 7), // 256 zeros
                (0, 1 + hlit), // end, optionally length 3
                (1, 1), (hdist - 10, 7), // no distance codes
            ], heap());
            fields.push((bit, 1));
            let stream = pack_bits(&fields);
            let expected = match bad {
                None => Ok(0),
                Some(tree) => Err(Why::BadCode(tree)),
            };
            assert_eq!(decompress_into(&stream, &mut [], &[1; 16]).map_err(|e| e.why), expected);
            assert_eq!(decompress(&stream, LOOSE, &[], NoPlant).map(|v| v.len()).map_err(|e| e.why), expected);
        }
    }
    for (symbol, bits) in [(30, 15), (31, 31)] {
        let stream = pack_bits(&[(3, 3), (64, 7), (bits, 5)]);
        let err = decompress_into(&stream, &mut [], &[]).expect_err("reserved distance");
        assert_eq!(err.why, Why::BadSymbol { tree: Tree::Distances, symbol });
    }
}

#[test]
fn fast_matches_leave_the_unwritten_suffix_untouched() {
    for dist_bits in [0, 16] {
        // Fixed literals 'a', 'b', length 258, distance 1 or 2, EOB.
        let mut stream = pack_bits(&[(3, 3), (0x89, 8), (0x49, 8), (0xa3, 8), (dist_bits, 5), (0, 7)]);
        stream.resize(24, 0);
        let mut out = [0xcc; 300];
        let mut decoder = crate::InflateInto::new(Limits { most_out: 260, ..LOOSE });
        assert!(decoder.feed(&stream, &mut out).expect("fixed").done);
        assert_eq!(decoder.written(), 260);
        assert_eq!(&out[260..], &[0xcc; 40]);
    }
}

#[test]
fn inflate_refusals_are_terminal() {
    let mut decoder = crate::InflateInto::new(LOOSE);
    let mut out = [0; 1];
    decoder.feed(&[0x4b, 0x04], &mut out).expect("literal");
    let err = decoder.feed(&[0], &mut []).expect_err("shortened buffer");
    assert_eq!(err.why, Why::OutputOver { most: 0 });
    assert_eq!(decoder.feed(&[0], &mut out), Err(err));
    assert_eq!(decoder.finish(), Err(err));

    let mut decoder = crate::Inflate::new_in(LOOSE, heap());
    let fail = blaze_own::testing::FailAt::at(heap(), 0);
    let mut out = Vec::new_in(&fail);
    let err = decoder.feed(&[0x4b, 0x04, 0], &mut out).expect_err("final flush");
    assert!(matches!(err.why, Why::Alloc(_)));
    assert!(!decoder.is_done());
    assert_eq!(decoder.written(), 0);
    assert_eq!(decoder.feed(&[], &mut out), Err(err));
    assert_eq!(decoder.finish(), Err(err));
    assert_eq!(fail.seen(), 1);
}
