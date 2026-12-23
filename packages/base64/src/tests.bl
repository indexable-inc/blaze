//! RFC 4648 section 10's vectors, both alphabets, every refusal by its offset, and the round
//! trip as a property with its planted-bug control.

use core::fmt::{self, Write as _};

use blaze_own::{Alloc, String, Vec};
use blaze_sim::{Broken, Config, Expect, NoPlant, Plant, Planted, Tape, check, controls};

use crate::{
    Base64Plant, DecodeError, Engine, OutputTooSmall, Padding, STANDARD, STANDARD_FORGIVING,
    STANDARD_NO_PAD, URL_SAFE, URL_SAFE_NO_PAD,
};

/// The test's allocator (D102): the process heap's handle, never `Global`.
fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

type Text = String<Alloc<'static>>;
type Bytes = Vec<u8, Alloc<'static>>;

fn enc(engine: Engine, input: &[u8]) -> Text {
    engine.encode_in(input, heap())
}

fn dec(engine: Engine, input: &str) -> Result<Bytes, DecodeError> {
    engine.decode_in(input.as_bytes(), heap())
}

#[test]
fn rfc_4648_section_10_vectors() {
    let vectors: [(&str, &str, &str); 7] = [
        ("", "", ""),
        ("f", "Zg==", "Zg"),
        ("fo", "Zm8=", "Zm8"),
        ("foo", "Zm9v", "Zm9v"),
        ("foob", "Zm9vYg==", "Zm9vYg"),
        ("fooba", "Zm9vYmE=", "Zm9vYmE"),
        ("foobar", "Zm9vYmFy", "Zm9vYmFy"),
    ];
    for (plain, padded, unpadded) in vectors {
        assert_eq!(enc(STANDARD, plain.as_bytes()), padded, "{plain:?} padded");
        assert_eq!(enc(STANDARD_NO_PAD, plain.as_bytes()), unpadded, "{plain:?} unpadded");
        assert_eq!(dec(STANDARD, padded).unwrap(), plain.as_bytes(), "{padded:?}");
        assert_eq!(dec(STANDARD_NO_PAD, unpadded).unwrap(), plain.as_bytes(), "{unpadded:?}");
        assert_eq!(STANDARD.encoded_len(plain.len()), Some(padded.len()));
        assert_eq!(STANDARD_NO_PAD.encoded_len(plain.len()), Some(unpadded.len()));
    }
}

#[test]
#[should_panic(expected = "base64 symbols must be ASCII")]
fn alphabet_rejects_non_ascii_symbols() {
    let mut symbols = crate::STANDARD_ALPHABET.symbols;
    symbols[0] = 0xff;
    crate::Alphabet::new(&symbols);
}

#[test]
fn the_url_safe_alphabet_differs_only_in_its_last_two_symbols() {
    let bytes = [0xFB, 0xFF, 0xBF];
    assert_eq!(enc(STANDARD, &bytes), "+/+/");
    assert_eq!(enc(URL_SAFE, &bytes), "-_-_");
    assert_eq!(enc(URL_SAFE_NO_PAD, &[0xFB, 0xFF]), "-_8");
    assert_eq!(enc(URL_SAFE, &[0xFB, 0xFF]), "-_8=");
    assert_eq!(dec(URL_SAFE, "-_-_").unwrap(), bytes);
    assert_eq!(dec(STANDARD, "-_-_"), Err(DecodeError::NotASymbol { at: 0, byte: b'-' }));
    assert_eq!(dec(URL_SAFE, "+/+/"), Err(DecodeError::NotASymbol { at: 0, byte: b'+' }));
    assert_eq!(dec(STANDARD_NO_PAD, "+_8"), Err(DecodeError::NotASymbol { at: 1, byte: b'_' }));
    assert_eq!(dec(URL_SAFE_NO_PAD, "-/8"), Err(DecodeError::NotASymbol { at: 1, byte: b'/' }));
}

#[test]
fn every_nonzero_pad_bit_pattern_is_rejected() {
    for engine in ENGINES {
        for (at, mask) in [(1, 15u8), (2, 3u8)] {
            let mut text = *b"AA==";
            let len = if engine.padding() == Padding::Padded { 4 } else { at + 1 };
            for bits in 1..=mask {
                // Both alphabets encode sextets 0 through 15 as A through P.
                text[at] = b'A' + bits;
                assert_eq!(
                    engine.decode_into(&text[..len], &mut [0u8; 2]),
                    Err(DecodeError::TrailingBits { at })
                );
            }
        }
    }
}

#[test]
fn encoded_lengths_stop_at_the_last_representable_quantum() {
    let triples = usize::MAX / 4 * 3;
    for engine in ENGINES {
        assert_eq!(engine.encoded_len(triples), Some(usize::MAX - 3));
        match engine.padding() {
            Padding::Padded => assert_eq!(engine.encoded_len(triples + 1), None),
            Padding::Unpadded => {
                assert_eq!(engine.encoded_len(triples + 1), Some(usize::MAX - 1));
                assert_eq!(engine.encoded_len(triples + 2), Some(usize::MAX));
            }
        }
        assert_eq!(engine.encoded_len(triples + 3), None);
        assert_eq!(engine.encoded_len(usize::MAX), None);
        assert_eq!(engine.decoded_len_most(usize::MAX), triples + 2);
    }
}

#[test]
fn strict_engines_reject_malformed_tails_after_a_complete_quantum() {
    for engine in ENGINES {
        for text in ["Zm9vA", "Zm9vZg=", "Zm9vZg===", "Zm9vZ=g=", "Zm9vZm=8", "Zm9v===="] {
            assert!(dec(engine, text).is_err());
        }
        for byte in [b' ', b'\t', b'\n', b'\r', 0x0b, 0x0c, 0x80, 0xff] {
            let input = [b'Z', b'm', b'9', b'v', b'Z', byte, b'9', b'v'];
            assert_eq!(
                engine.decode_into(&input, &mut [0u8; 6]),
                Err(DecodeError::NotASymbol { at: 5, byte })
            );
        }
        let (one, two) = match engine.padding() {
            Padding::Padded => {
                assert!(dec(engine, "Zm9vZg").is_err());
                assert!(dec(engine, "Zm9vZm8").is_err());
                ("Zm9vZh==", "Zm9vZm9=")
            }
            Padding::Unpadded => {
                assert!(dec(engine, "Zm9vZg==").is_err());
                assert!(dec(engine, "Zm9vZm8=").is_err());
                ("Zm9vZh", "Zm9vZm9")
            }
        };
        assert_eq!(dec(engine, one), Err(DecodeError::TrailingBits { at: 5 }));
        assert_eq!(dec(engine, two), Err(DecodeError::TrailingBits { at: 6 }));
    }
}

#[test]
fn malformed_input_allocates_nothing() {
    let alloc = blaze_own::testing::Counting::new(heap());
    for text in [b"Zm9vZm!v", b"Zm9vZ=9v", b"Zm9vZh==", b"Zm9vZm9="] {
        assert!(STANDARD.decode_in(text, &alloc).is_err());
    }
    assert_eq!(alloc.allocations(), 0);
}

#[test]
fn every_refusal_names_its_offset() {
    // A padded engine needs a multiple of four; an unpadded one never one past a multiple.
    assert_eq!(dec(STANDARD, "Zg"), Err(DecodeError::Length { len: 2 }));
    assert_eq!(dec(STANDARD, "Zm9vY"), Err(DecodeError::Length { len: 5 }));
    assert_eq!(dec(STANDARD_NO_PAD, "Zm9vY"), Err(DecodeError::Length { len: 5 }));
    // Padding where it may not be.
    assert_eq!(dec(STANDARD, "Z==="), Err(DecodeError::Padding { at: 1 }));
    assert_eq!(dec(STANDARD, "Zg==Zg=="), Err(DecodeError::Padding { at: 2 }));
    assert_eq!(dec(STANDARD, "===="), Err(DecodeError::Padding { at: 0 }));
    assert_eq!(dec(STANDARD_NO_PAD, "Zg=="), Err(DecodeError::Padding { at: 2 }));
    // Bytes outside the alphabet, a line break among them.
    assert_eq!(dec(STANDARD, "Zm9v\nYmFy"), Err(DecodeError::Length { len: 9 }));
    assert_eq!(dec(STANDARD, "Zm\n9"), Err(DecodeError::NotASymbol { at: 2, byte: b'\n' }));
    assert_eq!(dec(STANDARD, "Zm9\u{e9}"), Err(DecodeError::Length { len: 5 }));
    assert_eq!(dec(STANDARD, "Zm\u{e9}"), Err(DecodeError::NotASymbol { at: 2, byte: 0xC3 }));
    assert_eq!(dec(STANDARD_NO_PAD, "Zm\u{e9}"), Err(DecodeError::NotASymbol { at: 2, byte: 0xC3 }));
    // Bits past the last byte: "Zh==" and "Zm9=" mean what "Zg==" and "Zm8=" mean.
    assert_eq!(dec(STANDARD, "Zh=="), Err(DecodeError::TrailingBits { at: 1 }));
    assert_eq!(dec(STANDARD, "Zm9="), Err(DecodeError::TrailingBits { at: 2 }));
    assert_eq!(dec(STANDARD_NO_PAD, "Zh"), Err(DecodeError::TrailingBits { at: 1 }));
    // The caller's buffer.
    let mut small = [0u8; 2];
    assert_eq!(
        STANDARD.decode_into(b"Zm9v", &mut small),
        Err(DecodeError::OutputTooSmall(OutputTooSmall { need: 3, have: 2 }))
    );
    assert_eq!(STANDARD.encode_into(b"foo", &mut small), Err(OutputTooSmall { need: 4, have: 2 }));
    // Every refusal's text names the offset.
    let mut text = String::new_in(heap());
    write!(text, "{}", DecodeError::NotASymbol { at: 7, byte: b'!' }).unwrap();
    assert!(text.as_str().contains("offset 7") && text.as_str().contains("0x21"), "{text}");
}

#[test]
fn encode_append_pads_only_the_last_piece() {
    // Exercise alphabet-specific symbols and a partial final quantum.
    let input = [0xfb; 101];
    let mut buf = [0u8; 200];
    let n = STANDARD.encode_into(&input, &mut buf).unwrap();
    assert_eq!(enc(STANDARD, &input).as_bytes(), &buf[..n]);
    assert_eq!(STANDARD.padding(), Padding::Padded);
    // The bytes form appends the same symbols after what the vector held.
    for engine in ENGINES {
        let mut bytes = blaze_own::Vec::new_in(heap());
        bytes.extend_from_slice(b"Basic ");
        engine.encode_append_bytes(&input, &mut bytes);
        assert_eq!(&bytes.as_slice()[..6], b"Basic ");
        assert_eq!(&bytes.as_slice()[6..], enc(engine, &input).as_bytes());
    }
}

const ENGINES: [Engine; 4] = [STANDARD, STANDARD_NO_PAD, URL_SAFE, URL_SAFE_NO_PAD];

/// The invariants of the round trip and of canonical decoding.
#[derive(Clone, PartialEq, Eq, Debug)]
enum TripBroken {
    /// `encoded_len` is not the length of the encoding.
    Length { text: Bytes, said: Option<usize> },
    /// The encoding decoded to other bytes.
    Differs { bytes: Bytes, text: Bytes, back: Bytes },
    /// The encoding was refused by the decoder of the same engine.
    Refused { bytes: Bytes, text: Bytes, error: DecodeError },
    /// A text that decoded encodes back as another text: two texts mean the same bytes.
    NotCanonical { text: Text, again: Text },
}

impl fmt::Display for TripBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TripBroken::Length { text, said } => {
                write!(f, "encoded_len says {said:?}, not the length of {text:?}")
            }
            TripBroken::Differs { bytes, text, back } => {
                write!(f, "the round trip of {bytes:?} through {text:?} gave {back:?}")
            }
            TripBroken::Refused { bytes, text, error } => {
                write!(f, "the round trip of {bytes:?} through {text:?} was refused: {error}")
            }
            TripBroken::NotCanonical { text, again } => {
                write!(f, "{text:?} decoded, but encodes back as {again:?}")
            }
        }
    }
}

impl Plant<TripBroken> for Base64Plant {
    const NONE: Self = Self::None;
    const ALL: &'static [Self] = &[Self::TailSetsBit];

    fn name(self) -> &'static str {
        match self {
            Self::None => "None",
            Self::TailSetsBit => "TailSetsBit",
        }
    }

    fn breaks(self) -> Expect<TripBroken> {
        match self {
            Self::None => Expect::new("no invariant", |_| false),
            Self::TailSetsBit => Expect::new("decoder rejects trailing bits", |failure| {
                matches!(failure, TripBroken::Refused { error: DecodeError::TrailingBits { .. }, .. })
            }),
        }
    }
}

/// The most bytes the round trip draws, and the room their encoding needs.
const MOST_BYTES: usize = 80;
const ENCODED_ROOM: usize = (MOST_BYTES + 2) / 3 * 4;

/// decode(encode(x)) == x, the length is `encoded_len`, and every symbol is the alphabet's.
fn round_trip(tape: &Tape, plant: impl Planted<Base64Plant>) -> Result<(), Broken<TripBroken>> {
    let bytes = tape.bytes(0..=MOST_BYTES, "bytes");
    let engine = *tape.one_of(&ENGINES, "engine");
    let mut room = [0u8; ENCODED_ROOM];
    let n = engine
        .encode_into_planted(&bytes, &mut room, plant)
        .map_err(|small| {
            let mut message = String::new_in(heap());
            write!(message, "the room for {} bytes is too small: {small}", bytes.len()).unwrap();
            Broken::Harness(message.as_str().into())
        })?;
    let text = &room[..n];
    if Some(n) != engine.encoded_len(bytes.len()) {
        let said = engine.encoded_len(bytes.len());
        return Err(Broken::Oracle(TripBroken::Length { text: Vec::from_slice_in(text, heap()), said }));
    }
    match engine.decode_in(text, heap()) {
        Ok(back) if back.as_slice() == bytes.as_slice() => Ok(()),
        Ok(back) => Err(Broken::Oracle(TripBroken::Differs {
            bytes: Vec::from_slice_in(bytes.as_slice(), heap()),
            text: Vec::from_slice_in(text, heap()),
            back,
        })),
        Err(error) => Err(Broken::Oracle(TripBroken::Refused {
            bytes: Vec::from_slice_in(bytes.as_slice(), heap()),
            text: Vec::from_slice_in(text, heap()),
            error,
        })),
    }
}

#[test]
fn decode_inverts_encode() {
    check(Config::cases(500), |tape| round_trip(tape, NoPlant));
}

#[test]
fn every_round_trip_plant_is_caught_by_its_invariant() {
    controls(Config::cases(500), |tape, plant: Base64Plant| round_trip(tape, plant));
}

/// Any text of the alphabet's bytes and `=` either decodes and encodes back to itself (one
/// text per meaning) or is refused.
#[test]
fn a_text_that_decodes_is_the_canonical_one() {
    check(Config::cases(500), |tape| -> Result<(), Broken<TripBroken>> {
        let engine = *tape.one_of(&ENGINES, "engine");
        let text = tape.text_from("AQgw+/-_=", 0..=12, "text");
        match engine.decode_in(text.as_bytes(), heap()) {
            Err(_) => Ok(()),
            Ok(bytes) => {
                let again = engine.encode_in(bytes.as_slice(), heap());
                match again.as_str() == text.as_str() {
                    true => Ok(()),
                    false => Err(Broken::Oracle(TripBroken::NotCanonical {
                        text: String::from_str_in(text.as_str(), heap()),
                        again,
                    })),
                }
            }
        }
    });
}

/// simdutf's loose `base64_to_binary` (the kitty graphics payload, ghostty's reading): moved
/// here with the decoder from blaze-vt's `kitty/command.rs`.
#[test]
fn the_forgiving_reading_skips_whitespace_and_takes_padding_or_none() {
    let loose = |s: &[u8]| -> Result<Bytes, DecodeError> {
        let mut v = Vec::from_slice_in(s, heap());
        let n = STANDARD_FORGIVING.decode_in_place(v.as_mut_slice())?;
        v.truncate(n);
        Ok(v)
    };
    assert_eq!(loose(b"QUFBQQ").unwrap(), *b"AAAA");
    assert_eq!(loose(b"QUFBQQ==").unwrap(), *b"AAAA");
    assert_eq!(loose(b"QUF BQQ\n=\n=").unwrap(), *b"AAAA");
    assert_eq!(loose(b"QUFBQUE").unwrap(), *b"AAAAA");
    assert_eq!(loose(b"QUFBQUE=").unwrap(), *b"AAAAA");
    assert!(loose(b"").unwrap().is_empty());
    assert_eq!(loose(b"QUFBQUE=="), Err(DecodeError::Padding { at: 7 }));
    assert_eq!(loose(b"QUFBQQ==="), Err(DecodeError::Padding { at: 6 }));
    assert_eq!(loose(b"QUFBQ"), Err(DecodeError::Length { len: 5 }));
    assert_eq!(loose(b"Q"), Err(DecodeError::Length { len: 1 }));
    assert_eq!(loose(b" Q = = "), Err(DecodeError::Length { len: 1 }));
    assert_eq!(loose(b"QU=FB"), Err(DecodeError::Padding { at: 2 }));
    assert_eq!(loose(b"QU-B"), Err(DecodeError::NotASymbol { at: 2, byte: b'-' }));
    // Loose: the bits after the last byte are not checked.
    assert_eq!(loose(b"QR").unwrap(), *b"A");
    // What a canonical engine reads, the forgiving one reads the same.
    for text in ["Zg==", "Zm8=", "Zm9v", "Zm9vYmFy"] {
        assert_eq!(loose(text.as_bytes()).unwrap(), dec(STANDARD, text).unwrap(), "{text:?}");
    }
}
