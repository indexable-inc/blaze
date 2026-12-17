//! The decoder's promises, each stated once with its oracle and, where a bug can be planted, a
//! control that the oracle catches it:
//!
//! - it reads what bzip2 1.0.8 wrote (`vectors/`, made by `/usr/bin/bzip2` from the generators
//!   below; each output's SHA-256 is pinned): one byte, a run through the first run-length code,
//!   every byte value, six tables with 190 and 256 selectors, three blocks at level 1, and two
//!   streams concatenated; and the empty stream, whose 14 bytes the format fixes;
//! - it reads back what the test encoder (`crate::testing`) writes, for random inputs of every
//!   shape (long runs, every byte value, lengths around the 100k block of level 1, concatenated
//!   streams), whatever the input's split and the output's room;
//! - each bound refuses its planted violation with its own typed error, at its place;
//! - no prefix of a stream decodes, and no flipped bit gives other bytes;
//! - its working set is three allocations, whatever the number of blocks.
//!
//! NOT proven here: that the test encoder and the decoder do not share a misreading of the
//! format. The reference vectors show agreement for what they cover; the check that closes the
//! rest is the real archive (blaze-fetch's native input for CEF, its tree digest against the pin).

use core::fmt;

use blaze_own::{Alloc, DropWith, LinearGuard, Vec, cap};
use blaze_sim::{Broken, Config, Expect, NoPlant, Plant, Planted, Plants, Tape, check, controls};

use crate::{
    At, Bzip2Error, Bzip2Plant, DecoderOpts, Limits, PlantedDecoder, Status, Why, crc32_msb, decode::BLOCK_MAGIC,
    decompress,
    testing::{EncodeOpts, Fault, encode_in},
};

/// The test's allocator (D102): the process heap's handle, never `Global`.
fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

type Bytes = LinearGuard<cap::Vec<u8>, fn(cap::Vec<u8>)>;

fn bytes(iter: impl IntoIterator<Item = u8>) -> Bytes {
    let mut out = Bytes::new(cap::Vec::new(), |v| v.drop_with(heap()));
    with alloc = heap() {
        out.extend_from_iter(iter);
    }
    out
}

const LOOSE: Limits = Limits { most_level: 9, most_out: 1 << 32 };

#[test]
fn invalid_tables_cannot_reuse_a_previous_code() {
    let mut table = crate::huffman::Table::EMPTY;
    table.build(&[1, 20]);
    assert_eq!(table.decode(0), Some((0, 1)));
    assert_eq!(table.decode(1 << 19), Some((1, 20)));
    assert_eq!(table.decode((1 << 19) + 1), None);
    assert_eq!(table.decode(1 << 20), None);
    table.build(&[1, 1, 1, 20]);
    assert!(table.oversubscribed);
    assert_eq!(table.decode(1 << 19), None);
    table.build(&[1, 0]);
    assert_eq!(table.decode(0), None);
    table.build(&[1, 21]);
    assert_eq!(table.decode(0), None);
    table.build(&[10; crate::huffman::MAX_ALPHA + 1]);
    assert_eq!(table.decode(0), None);
}

#[test]
fn a_single_group_uses_the_incomplete_table() {
    let stream = encode(b"a", 1, 6, 0, Fault::IncompleteTable);
    // At bit 187, unary 111110 selects the sixth table.
    assert_eq!(stream[23] & 0x1f, 0x1f);
    assert_eq!(stream[24] & 0x80, 0);
    assert_eq!(decode(&stream).expect("incomplete code").as_slice(), b"a");
}

#[test]
fn encoder_clamps_the_header_and_block_level_together() {
    for (level, digit) in [(0, b'1'), (u8::MAX, b'9')] {
        let data = [b'x'; 259];
        let stream = encode(&data, level, 2, 0, Fault::None);
        assert_eq!(stream[3], digit);
        assert_eq!(decode(&stream).expect("maximum run").as_slice(), &data[..]);
    }
}

/// `stream` decoded with the input fed in pieces of the sizes `splits` gives (cycled; one piece
/// when empty) and an output slice of `room` bytes.
fn decode_with(
    stream: &[u8],
    limits: Limits,
    splits: &[usize],
    room: usize,
    plant: impl Planted<Bzip2Plant>,
) -> Result<Bytes, Bzip2Error> {
    let mut decoder = PlantedDecoder::new_planted(DecoderOpts { alloc: heap(), limits }, plant);
    let mut out = bytes([]);
    let mut piece = bytes(core::iter::repeat(0).take(room.max(1)));
    let mut at = 0usize;
    let mut k = 0usize;
    // Bounded: each pass takes input or writes output (asserted), and there is a finite amount
    // of each.
    loop {
        let size = splits.get(k % splits.len().max(1)).copied().unwrap_or(usize::MAX).max(1);
        k += 1;
        let end = at.saturating_add(size).min(stream.len());
        let step = decoder.step(&stream[at..end], &mut piece)?;
        assert!(step.consumed <= end - at && step.produced <= piece.len());
        match step.status {
            Status::NeedsInput | Status::Done => {
                assert_eq!(step.consumed, end - at, "a step that stops for input took all of it");
            }
            Status::OutputFull => assert_eq!(step.produced, piece.len(), "a step that stops for room filled it"),
        }
        assert!(step.consumed > 0 || step.produced > 0 || end == at, "a step made no progress");
        at += step.consumed;
        with alloc = heap() {
            out.extend_from_slice(&piece[..step.produced]);
        }
        if step.status != Status::OutputFull && at >= stream.len() {
            break;
        }
    }
    decoder.finish()?;
    Ok(out)
}

fn decode(stream: &[u8]) -> Result<Vec<u8, Alloc<'static>>, Bzip2Error> {
    let mut out = Vec::new_in(heap());
    decompress(stream, LOOSE, heap(), &mut out)?;
    Ok(out)
}

fn encode(
    data: &[u8],
    level: u8,
    tables: u8,
    seed: u64,
    fault: Fault,
) -> Vec<u8, Alloc<'static>> {
    encode_in(data, EncodeOpts { level, tables, seed, fault }, heap()).expect("the encoder's room")
}

// --- the generators of the reference vectors (the same as the script that made them) --------

fn lcg(x: &mut u64) -> u64 {
    *x = x.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
    *x >> 33
}

const WORDS: [&[u8]; 8] = [b"the ", b"crate ", b"blaze ", b"fn ", b"{\n", b"}\n", b"let x = ", b"0;\n"];

fn text(n: usize, seed: u64) -> Bytes {
    let mut x = seed;
    let mut d = bytes([]);
    with alloc = heap() {
        while d.len() < n {
            let [index, ..] = lcg(&mut x).to_le_bytes();
            d.extend_from_slice(WORDS[usize::from(index % 8)]);
        }
    }
    d.truncate(n);
    d
}

/// Text with one byte in 16 replaced by a random one: every byte value, uneven counts.
fn noisy(n: usize, seed: u64) -> Bytes {
    let mut x = seed;
    let mut d = text(n, seed.wrapping_add(1));
    for i in (0..n).step_by(16) {
        d[i] = lcg(&mut x).to_le_bytes()[0];
    }
    d
}

/// Bytes from a seed, for inputs too long to draw byte by byte.
fn seeded(n: usize, seed: u64) -> Bytes {
    let mut x = seed;
    bytes((0..n).map(|_| lcg(&mut x).to_le_bytes()[0]))
}

fn hex32(text: &str) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (i, slot) in out.iter_mut().enumerate() {
        *slot = u8::from_str_radix(&text[2 * i..2 * i + 2], 16).expect("hex");
    }
    out
}

// --- (a) known answers -------------------------------------------------------------------------

/// The empty file: `BZh9`, the end magic, a CRC of 0. Certain from the format.
const EMPTY: [u8; 14] = [0x42, 0x5a, 0x68, 0x39, 0x17, 0x72, 0x45, 0x38, 0x50, 0x90, 0x00, 0x00, 0x00, 0x00];

#[test]
fn the_crc_is_crc32_bzip2() {
    // The CRC catalogue's check value for CRC-32/BZIP2 (not zlib's 0xCBF43926).
    assert_eq!(crc32_msb(b"123456789"), 0xFC89_1918);
    assert_eq!(crc32_msb(b""), 0);
}

#[test]
fn the_empty_stream_is_nothing() {
    assert_eq!(decode(&EMPTY).expect("the empty stream").len(), 0);
    let mut out = Vec::from_slice_in(b"prefix", heap());
    decompress(&EMPTY, LOOSE, heap(), &mut out).expect("empty append");
    decompress(include_bytes!("vectors/one.bz2"), LOOSE, heap(), &mut out).expect("append one");
    assert_eq!(out.as_slice(), b"prefixa");
    // The test encoder writes exactly these bytes for no input.
    assert_eq!(encode(&[], 9, 2, 0, Fault::None).as_slice(), &EMPTY[..]);
}

#[test]
fn what_bzip2_wrote_is_read() {
    let all256 = bytes((0..4).flat_map(|_| 0..=255u8));
    let cases: [(&str, &[u8], Bytes, &str); 6] = [
        ("one", include_bytes!("vectors/one.bz2"), bytes([b'a']), "ca978112ca1bbdcafac231b39a23dc4da786eff8147c4e72b9807785afee48bb"),
        ("run300", include_bytes!("vectors/run300.bz2"), bytes([b'a'; 300]), "9835fa6bf4e20a9b9ea812506302e98982721a6cf8d2cae67af57129bf21ae90"),
        ("all256", include_bytes!("vectors/all256.bz2"), all256, "785b0751fc2c53dc14a4ce3d800e69ef9ce1009eb327ccf458afe09c242c26c9"),
        ("text20k", include_bytes!("vectors/text20k.bz2"), text(20_000, 7), "47c7835d6110c6392db382f19fe6a54efd78f6b3a559ab9558000fbefa600ca2"),
        ("noisy20k", include_bytes!("vectors/noisy20k.bz2"), noisy(20_000, 11), "da91cc3f8e9784c898d9514ba1d4ff92dc892c80a802298009708e9b242d7d3f"),
        ("blocks250k", include_bytes!("vectors/blocks250k.bz2"), text(250_000, 3), "aa9bbb2c1d2c0d75d3e89a15ac7bfbae4c5fd07132ffcece4a5119d3d357d876"),
    ];
    for (name, stream, generated, sha256) in cases {
        let got = decode(stream).unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_eq!(blaze_sha256::digest(&got), hex32(sha256), "{name}: the bytes bzip2 compressed");
        assert_eq!(got.as_slice(), &generated[..], "{name}: the generator agrees with the pinned digest");
    }
}

#[test]
fn concatenated_streams_are_read_in_order() {
    let one: &[u8] = include_bytes!("vectors/one.bz2");
    let run300: &[u8] = include_bytes!("vectors/run300.bz2");
    let both = bytes(one.iter().chain(&EMPTY).chain(run300).copied());
    let want = [b'a'; 301];
    assert_eq!(decode(&both).expect("three streams").as_slice(), &want[..]);
    // Fed a byte at a time into a byte of room: the same.
    assert_eq!(decode_with(&both, LOOSE, &[1], 1, NoPlant).expect("three streams").as_slice(), &want[..]);
}

#[test]
fn an_immediate_end_of_block_has_no_valid_original_pointer() {
    let mut stream = *include_bytes!("vectors/one.bz2");
    // The first symbol at bit 208 is RUNA (10). Replace it with end-of-block (0).
    stream[26] &= 0x7f;
    let error = decode(&stream).expect_err("empty block");
    assert_eq!(error.why, Why::OrigPtr { orig_ptr: 0, len: 0 });
    assert_eq!(error.at.bit, 113);
}

#[test]
fn every_end_marker_and_crc_bit_is_checked_after_a_stream() {
    let one = include_bytes!("vectors/one.bz2");
    let start = one.len();
    let mut both = bytes(one.iter().chain(&EMPTY).copied());
    for bit in 0..80 {
        let byte = start + 4 + bit / 8;
        let mask = 0x80u8 >> (bit % 8);
        both[byte] ^= mask;
        let Err(error) = decode_with(&both, LOOSE, &[1], 1, NoPlant) else { panic!("damaged trailer") };
        assert_eq!(error.at.stream, 1);
        if bit < 48 {
            assert_eq!(error.why, Why::BlockMagic { got: crate::decode::END_MAGIC ^ (1u64 << (47 - bit)) });
        } else {
            assert_eq!(error.why, Why::StreamCrc { stored: 1u32 << (79 - bit), computed: 0 });
        }
        both[byte] ^= mask;
    }
}

#[test]
fn bytes_after_the_last_stream_are_refused() {
    let extra = bytes(EMPTY.iter().chain(b"junk").copied());
    let e = decode(&extra).expect_err("bytes after the stream");
    assert_eq!(e.why, Why::Magic { got: *b"jun" });
    assert_eq!(e.at, At { stream: 1, block: 0, bit: 14 * 8 });
    // Fewer than a header's four: the input ends inside the next stream.
    let short = bytes(EMPTY.iter().copied().chain(core::iter::once(0)));
    assert_eq!(decode(&short).map(|_| ()).map_err(|e| e.why), Err(Why::Truncated));
    // No input at all is no stream.
    assert_eq!(decode(&[]).map(|_| ()).map_err(|e| e.why), Err(Why::Truncated));
}

// --- (c) streaming -------------------------------------------------------------------------------

#[test]
fn a_byte_at_a_time_is_the_same_as_all_at_once() {
    for stream in [&include_bytes!("vectors/text20k.bz2")[..], &include_bytes!("vectors/noisy20k.bz2")[..]] {
        let whole = decode(stream).expect("whole");
        for (splits, room) in [(&[1usize][..], 1usize), (&[1][..], 4096), (&[usize::MAX][..], 1), (&[3, 1, 700][..], 13)] {
            let got = decode_with(stream, LOOSE, splits, room, NoPlant).expect("in pieces");
            assert_eq!(got.as_slice(), whole.as_slice(), "splits {splits:?}, room {room}");
        }
    }
}

#[test]
fn the_working_set_is_three_allocations() {
    let counting = blaze_own::testing::Counting::new(heap());
    let mut out = Vec::new_in(heap());
    decompress(include_bytes!("vectors/blocks250k.bz2"), LOOSE, &counting, &mut out).expect("three blocks");
    // The bounded block array, selectors and tables are reused across blocks.
    assert_eq!(counting.allocations(), 3);
    // A level the limit refuses allocates nothing.
    let counting = blaze_own::testing::Counting::new(heap());
    let tight = Limits { most_level: 8, most_out: 1 << 32 };
    let got = decompress(include_bytes!("vectors/one.bz2"), tight, &counting, &mut out).map_err(|e| e.why);
    assert_eq!(got, Err(Why::LevelOver { level: 9, most: 8 }));
    assert_eq!(counting.allocations(), 0);
}

// --- the round trip ------------------------------------------------------------------------------

/// Input of a shape that tests one part of the format.
fn shaped(tape: &Tape) -> (Bytes, u8) {
    match tape.below(7, "shape") {
        // Random bytes: many symbols, few runs.
        0 => (bytes(tape.bytes(0..=3000, "random")), tape.int_in(1u8..=9, "level")),
        // One byte: the first run-length code's longest runs, and RUNA/RUNB runs of the front.
        1 => {
            let byte = tape.int_in(0u8..=255, "byte");
            (bytes(core::iter::repeat(byte).take(tape.int_in(0usize..=40_000, "len"))), tape.int_in(1u8..=9, "level"))
        }
        // Every byte value, in a stride.
        2 => {
            let len = tape.int_in(256usize..=5000, "len");
            let stride = 2 * tape.int_in(0usize..=100, "stride") + 1;
            (bytes((0..len).map(|i| (i * stride).to_le_bytes()[0])), tape.int_in(1u8..=9, "level"))
        }
        // Runs of every length around the code's 4 and 259.
        3 => {
            let mut data = bytes([]);
            for _ in 0..tape.int_in(1usize..=60, "runs") {
                let byte = tape.int_in(0u8..=3, "run byte");
                let len = tape.int_in(1usize..=600, "run len");
                with alloc = heap() {
                    data.extend_from_iter(core::iter::repeat(byte).take(len));
                }
            }
            (data, tape.int_in(1u8..=9, "level"))
        }
        // Text: few symbols, uneven counts.
        4 => (text(tape.int_in(0usize..=30_000, "len"), tape.next_u64("seed")), tape.int_in(1u8..=9, "level")),
        // Around level 1's block (99,981 bytes of the first code; random bytes rarely run):
        // one block, two, three.
        5 => {
            let blocks = tape.int_in(1usize..=2, "blocks");
            let len = tape.int_in(blocks * 99_981 - 40..=blocks * 99_981 + 40, "len");
            (seeded(len, tape.next_u64("seed")), 1)
        }
        // A short period: identical rotations in the sort.
        _ => {
            let period = tape.bytes(1..=40, "period");
            let len = tape.int_in(0usize..=30_000, "len");
            (bytes(period.iter().copied().cycle().take(len)), tape.int_in(1u8..=9, "level"))
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
enum TripBroken {
    /// The decoder refused the encoder's stream.
    Refused { why: Why, at: At },
    /// The decoder read the stream as other bytes.
    Differs { len: usize, back: usize },
}

impl fmt::Display for TripBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TripBroken::Refused { why, at } => {
                write!(f, "the decoder refused the encoder's stream: {}", blaze_text::Shown(&Bzip2Error { at: *at, why: *why }))
            }
            TripBroken::Differs { len, back } => write!(f, "round trip differs: {len} bytes in, {back} back"),
        }
    }
}

/// The bugs planted in the round trip, each with the invariant that must catch it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum TripPlant {
    /// The decoder as it is.
    None,
    /// The move-to-front list kept for index 1: other bytes, which the block's CRC refuses.
    MtfOneKept,
}

impl Plants for TripPlant {}

impl Plant<TripBroken> for TripPlant {
    const NONE: Self = Self::None;
    const ALL: &'static [Self] = &[Self::MtfOneKept];

    fn name(self) -> &'static str {
        match self {
            Self::None => "None",
            Self::MtfOneKept => "MtfOneKept",
        }
    }

    fn breaks(self) -> Expect<TripBroken> {
        match self {
            Self::None => Expect::new("no invariant", |_| false),
            Self::MtfOneKept => Expect::new("wrong bytes or invalid block CRC", |broken| {
                matches!(broken, TripBroken::Refused { why: Why::BlockCrc { .. }, .. } | TripBroken::Differs { .. })
            }),
        }
    }
}

impl TripPlant {
    fn planted(self) -> Bzip2Plant {
        match self {
            TripPlant::None => Bzip2Plant::None,
            TripPlant::MtfOneKept => Bzip2Plant::MtfOneKept,
        }
    }
}

fn round_trip(tape: &Tape, plant: impl Planted<Bzip2Plant>) -> Result<(), Broken<TripBroken>> {
    let (data, level) = shaped(tape);
    let tables = tape.int_in(2u8..=6, "tables");
    let seed = tape.next_u64("selectors");
    let mut stream = encode(&data, level, tables, seed, Fault::None);
    let mut want = bytes(data.iter().copied());
    if tape.coin("concatenated") {
        let more = tape.bytes(0..=2000, "second stream");
        let second = encode(&more, tape.int_in(1u8..=9, "second level"), 2, seed ^ 1, Fault::None);
        stream.extend_from_slice(&second);
        with alloc = heap() {
            want.extend_from_slice(&more);
        }
    }
    let splits = tape.vec(0..=4, "input splits", |t| t.int_in(1usize..=70_000, "split"));
    let room = *tape.pick(&[1usize, 7, 4096, 65_536], "room").expect("four sizes");
    let back = decode_with(&stream, LOOSE, &splits, room, plant)
        .map_err(|e| Broken::Oracle(TripBroken::Refused { why: e.why, at: e.at }))?;
    if back.as_slice() != &want[..] {
        return Err(Broken::Oracle(TripBroken::Differs { len: want.len(), back: back.len() }));
    }
    Ok(())
}

#[test]
fn decode_of_encode_is_the_input() {
    check(Config::cases(32), |tape| round_trip(tape, NoPlant));
}

#[test]
fn every_round_trip_plant_is_caught_by_its_invariant() {
    controls(Config::cases(32), |tape, plant: TripPlant| round_trip(tape, plant.planted()));
}

// --- (b) hostile input: each bound and its planted violation ------------------------------------

fn faulted(data: &[u8], level: u8, fault: Fault) -> Result<Vec<u8, Alloc<'static>>, Bzip2Error> {
    decode(&encode(data, level, 3, 5, fault))
}

fn why_of(got: Result<Vec<u8, Alloc<'static>>, Bzip2Error>) -> Result<usize, Why> {
    got.map(|out| out.len()).map_err(|e| e.why)
}

#[test]
fn each_bound_refuses_its_violation() {
    let small = seeded(3000, 9);
    assert_eq!(why_of(faulted(&small, 9, Fault::Magic)), Err(Why::Magic { got: *b"BZx" }));
    assert_eq!(why_of(faulted(&small, 9, Fault::Level(b'0'))), Err(Why::Level { byte: b'0' }));
    assert_eq!(why_of(faulted(&small, 9, Fault::Level(b'a'))), Err(Why::Level { byte: b'a' }));
    assert_eq!(why_of(faulted(&small, 9, Fault::BlockMagic)), Err(Why::BlockMagic { got: BLOCK_MAGIC ^ 1 }));
    assert_eq!(why_of(faulted(&small, 9, Fault::Randomised)), Err(Why::Randomised));
    assert_eq!(why_of(faulted(&small, 9, Fault::NoSymbols)), Err(Why::NoSymbols));
    for tables in [0u8, 1, 7] {
        assert_eq!(why_of(faulted(&small, 9, Fault::Tables(tables))), Err(Why::Tables { tables }));
    }
    assert_eq!(why_of(faulted(&small, 9, Fault::NoSelectors)), Err(Why::NoSelectors));
    assert_eq!(why_of(faulted(&small, 9, Fault::SelectorIndex)), Err(Why::Selector { selector: 0, tables: 3 }));
    for length in [0u8, 21, 31] {
        assert_eq!(
            why_of(faulted(&small, 9, Fault::StartLength(length))),
            Err(Why::CodeLength { table: 0, symbol: 0, length })
        );
    }
    assert_eq!(why_of(faulted(&small, 9, Fault::Oversubscribed)), Err(Why::Oversubscribed { table: 0 }));
    assert_eq!(why_of(faulted(&small, 9, Fault::BadCode)), Err(Why::BadCode { table: 0 }));
    assert!(matches!(why_of(faulted(&small, 9, Fault::SelectorsShort)), Err(Why::SelectorsShort { .. })));
    assert!(matches!(why_of(faulted(&small, 2, Fault::RunPastBlock)), Err(Why::BlockOver { most: 200_000, .. })));
    let orig = why_of(faulted(&small, 9, Fault::OrigPtr));
    assert!(matches!(orig, Err(Why::OrigPtr { orig_ptr, len }) if orig_ptr == len), "{orig:?}");
    assert_eq!(why_of(faulted(b"aaaa", 9, Fault::RunWithoutCount)), Err(Why::RunWithoutCount));
    assert!(matches!(why_of(faulted(&small, 9, Fault::BlockCrc)), Err(Why::BlockCrc { .. })));
    assert!(matches!(why_of(faulted(&small, 9, Fault::StreamCrc)), Err(Why::StreamCrc { .. })));
    // The controls: what the format allows is read.
    assert_eq!(why_of(faulted(&small, 9, Fault::None)), Ok(small.len()));
    assert_eq!(why_of(faulted(&small, 9, Fault::IncompleteTable)), Ok(small.len()), "an incomplete table is a valid code");
    assert_eq!(why_of(faulted(&small, 9, Fault::ExtraSelectors(20_000))), Ok(small.len()), "selectors past 18,002 are read, not kept");
    assert_eq!(why_of(faulted(b"aaaa", 9, Fault::None)), Ok(4));
}

#[test]
fn each_refusal_names_its_place() {
    let small = seeded(3000, 9);
    let at = |fault| faulted(&small, 9, fault).expect_err("refused").at;
    assert_eq!(at(Fault::Magic), At { stream: 0, block: 0, bit: 0 });
    assert_eq!(at(Fault::BlockMagic), At { stream: 0, block: 0, bit: 32 });
    // The CRC's field, after the header and the block's magic.
    assert_eq!(at(Fault::BlockCrc), At { stream: 0, block: 0, bit: 80 });
    assert_eq!(at(Fault::Randomised), At { stream: 0, block: 0, bit: 112 });
    // The stream's CRC of a two-block stream (level 1, 150,000 random bytes): after block 1.
    let input = seeded(150_000, 4);
    let two = encode(&input, 1, 2, 0, Fault::StreamCrc);
    let e = decode(&two).expect_err("the stream's CRC");
    assert!(matches!(e.why, Why::StreamCrc { .. }) && e.at.stream == 0 && e.at.block == 2, "{e}");
    // A fault in the second of two concatenated streams names stream 1, at its first bit.
    let second = encode(&small, 9, 2, 0, Fault::Randomised);
    let both = bytes(EMPTY.iter().chain(second.iter()).copied());
    let e = decode(&both).expect_err("the second stream's block");
    assert_eq!((e.why, e.at), (Why::Randomised, At { stream: 1, block: 0, bit: (14 + 14) * 8 }), "{e}");
}

#[test]
fn output_past_the_most_is_refused_at_the_most() {
    let data = seeded(1000, 2);
    let stream = encode(&data, 9, 2, 0, Fault::None);
    let exact = Limits { most_level: 9, most_out: 1000 };
    assert_eq!(decode_with(&stream, exact, &[], 4096, NoPlant).expect("exactly the most").len(), 1000);
    let short = Limits { most_level: 9, most_out: 999 };
    assert_eq!(decode_with(&stream, short, &[], 4096, NoPlant).map(|_| ()).map_err(|e| e.why), Err(Why::OutputOver { most: 999 }));
}

#[test]
fn a_full_slice_cannot_hide_a_spent_stream_budget() {
    let first = encode(b"x", 1, 2, 0, Fault::None);
    let limits = Limits { most_level: 1, most_out: 5 };
    // Five BWT entries fit the remaining budget of four bytes. The fifth entry
    // is a literal, a positive count or a zero count respectively.
    for data in [&b"abcde"[..], &b"aaaaa"[..], &b"aaaa"[..]] {
        let second = encode(data, 1, 2, 0, Fault::None);
        let mut decoder = crate::Decoder::new(DecoderOpts { alloc: heap(), limits });
        assert_eq!(decoder.step(&first, &mut [0; 1]).expect("first stream").status, Status::Done);
        let mut out = [0; 4];
        let result = decoder.step(&second, &mut out);
        assert_eq!(decoder.written(), 5);
        assert_eq!(&out[..], &data[..4]);
        if data.len() == 4 {
            assert_eq!(result.expect("zero count").status, Status::Done);
            decoder.finish().expect("exact budget");
        } else {
            let error = result.expect_err("more room cannot help");
            assert_eq!(error.why, Why::OutputOver { most: 5 });
            assert_eq!(error.at.stream, 1);
            assert_eq!(decoder.finish(), Err(error));
        }
    }
}

#[test]
fn a_second_stream_rechecks_its_level_tables_and_crc() {
    let first = encode(b"a", 1, 2, 0, Fault::None);
    let limits = Limits { most_level: 1, most_out: 1 };
    let second = encode(b"a", 1, 2, 0, Fault::BadCode);
    let empty = encode(b"", 1, 2, 0, Fault::None);
    let corrupt = encode(b"", 1, 2, 0, Fault::StreamCrc);
    for (tail, why) in [
        (&EMPTY[..], Why::LevelOver { level: 9, most: 1 }),
        (second.as_slice(), Why::BadCode { table: 0 }),
        (&empty[..13], Why::Truncated),
        (corrupt.as_slice(), Why::StreamCrc { stored: 1, computed: 0 }),
    ] {
        let both = bytes(first.iter().chain(tail).copied());
        let error = decode_with(&both, limits, &[1], 1, NoPlant).map(|_| ()).expect_err("bad second stream");
        assert_eq!((error.at.stream, error.why), (1, why));
    }
    let both = bytes(first.iter().chain(empty.iter()).copied());
    assert_eq!(decode_with(&both, limits, &[1], 1, NoPlant).expect("empty tail").as_slice(), b"a");
}

#[derive(Clone, PartialEq, Eq, Debug)]
enum BombBroken {
    /// A stream past the output bound was read whole.
    NotRefused { out: usize },
    /// It was refused, but not as `OutputOver` at the bound.
    OtherRefusal { why: Why },
}

impl fmt::Display for BombBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BombBroken::NotRefused { out } => write!(f, "bomb not refused: {out} bytes out"),
            BombBroken::OtherRefusal { why } => write!(f, "bomb refused for another reason: {why:?}"),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum BombPlant {
    None,
    /// The output is never held to the bound.
    OutputUnbounded,
}

impl Plants for BombPlant {}

impl Plant<BombBroken> for BombPlant {
    const NONE: Self = Self::None;
    const ALL: &'static [Self] = &[Self::OutputUnbounded];

    fn name(self) -> &'static str {
        match self {
            Self::None => "None",
            Self::OutputUnbounded => "OutputUnbounded",
        }
    }

    fn breaks(self) -> Expect<BombBroken> {
        match self {
            Self::None => Expect::new("no invariant", |_| false),
            Self::OutputUnbounded => Expect::new("BombBroken::NotRefused { .. }", |broken| {
                matches!(broken, BombBroken::NotRefused { .. })
            }),
        }
    }
}

fn bomb(tape: &Tape, plant: impl Planted<Bzip2Plant>) -> Result<(), Broken<BombBroken>> {
    let len = tape.int_in(1usize << 20..=4 << 20, "bomb size");
    let input = bytes(core::iter::repeat(0).take(len));
    let stream = encode(&input, 9, 2, 0, Fault::None);
    let most = u64::try_from(len / 2).unwrap_or(u64::MAX);
    let limits = Limits { most_level: 9, most_out: most };
    match decode_with(&stream, limits, &[], 65_536, plant) {
        Err(e) if e.why == (Why::OutputOver { most }) => Ok(()),
        Err(e) => Err(Broken::Oracle(BombBroken::OtherRefusal { why: e.why })),
        Ok(out) => Err(Broken::Oracle(BombBroken::NotRefused { out: out.len() })),
    }
}

#[test]
fn a_bomb_is_refused_at_the_bound() {
    check(Config::cases(4), |tape| bomb(tape, NoPlant));
}

#[test]
fn every_bomb_plant_is_caught_by_its_invariant() {
    controls(Config::cases(4), |tape, plant: BombPlant| {
        bomb(
            tape,
            match plant {
                BombPlant::None => Bzip2Plant::None,
                BombPlant::OutputUnbounded => Bzip2Plant::OutputUnbounded,
            },
        )
    });
}

#[derive(Clone, PartialEq, Eq, Debug)]
enum CrcBroken {
    /// A block whose stored CRC is wrong was read.
    Accepted,
    /// It was refused, but not for its CRC.
    OtherRefusal { why: Why },
}

impl fmt::Display for CrcBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CrcBroken::Accepted => f.write_str("a block with a wrong CRC was read"),
            CrcBroken::OtherRefusal { why } => write!(f, "refused for another reason: {why:?}"),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum CrcPlant {
    None,
    /// The block's CRC is never compared.
    BlockCrcUnchecked,
}

impl Plants for CrcPlant {}

impl Plant<CrcBroken> for CrcPlant {
    const NONE: Self = Self::None;
    const ALL: &'static [Self] = &[Self::BlockCrcUnchecked];

    fn name(self) -> &'static str {
        match self {
            Self::None => "None",
            Self::BlockCrcUnchecked => "BlockCrcUnchecked",
        }
    }

    fn breaks(self) -> Expect<CrcBroken> {
        match self {
            Self::None => Expect::new("no invariant", |_| false),
            Self::BlockCrcUnchecked => Expect::new("CrcBroken::Accepted", |broken| {
                matches!(broken, CrcBroken::Accepted)
            }),
        }
    }
}

fn crc_flip(tape: &Tape, plant: impl Planted<Bzip2Plant>) -> Result<(), Broken<CrcBroken>> {
    let data = tape.bytes(1..=3000, "data");
    let stream = encode(&data, 9, tape.int_in(2u8..=6, "tables"), tape.next_u64("seed"), Fault::BlockCrc);
    match decode_with(&stream, LOOSE, &[], 4096, plant) {
        Err(e) if matches!(e.why, Why::BlockCrc { .. }) && e.at.block == 0 => Ok(()),
        Err(e) => Err(Broken::Oracle(CrcBroken::OtherRefusal { why: e.why })),
        Ok(_) => Err(Broken::Oracle(CrcBroken::Accepted)),
    }
}

#[test]
fn a_wrong_block_crc_is_refused() {
    check(Config::cases(16), |tape| crc_flip(tape, NoPlant));
}

#[test]
fn every_crc_plant_is_caught_by_its_invariant() {
    controls(Config::cases(16), |tape, plant: CrcPlant| {
        crc_flip(
            tape,
            match plant {
                CrcPlant::None => Bzip2Plant::None,
                CrcPlant::BlockCrcUnchecked => Bzip2Plant::BlockCrcUnchecked,
            },
        )
    });
}

#[test]
fn no_prefix_of_a_stream_decodes() {
    let streams: [(&[u8], usize); 4] = [
        (include_bytes!("vectors/one.bz2"), 1),
        (include_bytes!("vectors/run300.bz2"), 1),
        (include_bytes!("vectors/all256.bz2"), 1),
        // Every 11th prefix: each decode zeroes a 3.6 MB block array.
        (include_bytes!("vectors/text20k.bz2"), 11),
    ];
    for (stream, every) in streams {
        assert!(decode(stream).is_ok());
        for len in (0..stream.len()).step_by(every) {
            // Whole, and a byte at a time: a typed refusal (most often `Truncated`), never a pass.
            assert!(decode(&stream[..len]).is_err(), "a prefix of {len} bytes decoded");
            if len % 97 == 0 {
                assert!(decode_with(&stream[..len], LOOSE, &[1], 3, NoPlant).is_err(), "a prefix of {len} bytes decoded in pieces");
            }
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
enum FlipBroken {
    /// A stream with a flipped bit decoded to other bytes, its CRCs passed.
    OtherBytes { bit: usize },
}

impl fmt::Display for FlipBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FlipBroken::OtherBytes { bit } => write!(f, "bit {bit} flipped gave other bytes"),
        }
    }
}

#[test]
fn a_flipped_bit_never_gives_other_bytes() {
    check(Config::cases(64), |tape| -> Result<(), Broken<FlipBroken>> {
        let (data, level) = shaped(tape);
        let mut stream = encode(&data, level, tape.int_in(2u8..=6, "tables"), tape.next_u64("seed"), Fault::None);
        let bit = tape.index(stream.len() * 8, "bit");
        stream[bit / 8] ^= 1 << (bit % 8);
        // A refusal is expected; a pass only where the bit is padding, with the same bytes.
        match decode(&stream) {
            Ok(back) if back.as_slice() != &data[..] => Err(Broken::Oracle(FlipBroken::OtherBytes { bit })),
            Ok(_) | Err(_) => Ok(()),
        }
    });
}

#[test]
fn empty_and_header_only_streams_do_not_allocate_a_block() {
    let counting = blaze_own::testing::Counting::new(heap());
    let mut out = Vec::new_in(heap());
    decompress(&EMPTY, LOOSE, &counting, &mut out).expect("empty");
    let err = decompress(b"BZh9", LOOSE, &counting, &mut out).expect_err("header only");
    assert_eq!(err.why, Why::Truncated);
    assert_eq!(counting.allocations(), 0);
}

#[test]
fn block_budget_includes_zero_count_bytes() {
    let stream = encode(b"aaaabbbb", 9, 2, 0, Fault::None);
    // Eight output bytes require ten BWT entries, including two zero counts.
    for most_out in [0u64, 7, 8, u64::MAX] {
        let limits = Limits { most_level: 9, most_out };
        let got = decode_with(&stream, limits, &[1], 1, NoPlant).map(|out| out.len()).map_err(|e| e.why);
        if most_out < 8 {
            assert_eq!(got, Err(Why::OutputOver { most: most_out }));
        } else {
            assert_eq!(got, Ok(8));
        }
    }
}

#[test]
fn split_fields_report_their_first_bit() {
    // A one-byte alphabet has one 16-bit range and one 16-bit byte map.
    // The first selector starts at 137 + 32 + 18. Six unary ones cross a byte.
    for (fault, bit) in [
        (Fault::Level(b'0'), 24),
        (Fault::OrigPtr, 113),
        (Fault::SelectorIndex, 187),
        (Fault::Oversubscribed, 188), // the encoder selects table zero with one bit
    ] {
        let stream = encode(b"a", 1, 6, 0, fault);
        let whole = decode(&stream).expect_err("bad field");
        let Err(split) = decode_with(&stream, LOOSE, &[1], 1, NoPlant) else { panic!("bad split field") };
        assert_eq!(whole, split);
        assert_eq!(whole.at.bit, bit);
    }
}
