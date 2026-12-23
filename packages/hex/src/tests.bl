//! RFC 4648 section 10's base16 vectors, every refusal by its offset, the integer forms, the
//! vector path against the scalar one, and the round trip as a property.

use core::fmt::Write as _;

use blaze_own::Alloc;
use blaze_sim::{Config, check};

use crate::*;

/// The test's allocator (D102): the process heap's handle, never `Global`.
fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

/// What `{:02x}` writes of each byte: the reference the copies used.
fn reference(bytes: &[u8]) -> String<Alloc<'static>> {
    let mut text = String::new_in(heap());
    for byte in bytes {
        write!(text, "{byte:02x}").unwrap();
    }
    text
}

#[test]
fn word_decode_matches_scalar_at_every_byte_in_every_lane() {
    for lane in 0..8 {
        for byte in 0..=u8::MAX {
            let mut digits = *b"a09F5eB2";
            digits[lane] = byte;
            assert_eq!(decode_word(digits), decode_array::<4>(&digits).ok());
        }
    }
}

#[test]
fn rfc_4648_section_10_vectors() {
    let vectors: [(&str, &str); 7] = [
        ("", ""),
        ("f", "66"),
        ("fo", "666f"),
        ("foo", "666f6f"),
        ("foob", "666f6f62"),
        ("fooba", "666f6f6261"),
        ("foobar", "666f6f626172"),
    ];
    for (plain, lower) in vectors {
        let mut out = [0u8; 12];
        assert_eq!(encode_into(plain.as_bytes(), &mut out).unwrap(), lower, "{plain:?}");
        let mut upper = String::from_str_in(lower, heap());
        upper.as_mut_str().make_ascii_uppercase();
        assert_eq!(encode_upper_into(plain.as_bytes(), &mut out).unwrap(), upper.as_str());
        assert_eq!(decode_in(lower.as_bytes(), heap()).unwrap().as_slice(), plain.as_bytes());
        assert_eq!(decode_in(upper.as_bytes(), heap()).unwrap().as_slice(), plain.as_bytes());
        assert_eq!(encode_in(plain.as_bytes(), heap()).as_str(), lower);
        assert_eq!(encoded_len(plain.len()), Some(lower.len()));
    }
}

#[test]
fn digits_bytes_and_integers() {
    assert_eq!((digit(0), digit(9), digit(10), digit(15), digit(0x1f)), (b'0', b'9', b'a', b'f', b'f'));
    assert_eq!((digit_upper(10), digit_upper(15)), (b'A', b'F'));
    assert_eq!((byte(0x0f), byte(0xa5), byte_upper(0xa5)), (*b"0f", *b"a5", *b"A5"));
    assert_eq!((nibble(b'7'), nibble(b'c'), nibble(b'C'), nibble(b'g')), (Some(7), Some(12), Some(12), None));
    assert_eq!((nibble_lower(b'c'), nibble_lower(b'C')), (Some(12), None));
    assert_eq!(encode_u16(0x0a0b), *b"0a0b");
    assert_eq!(encode_u32(7), *b"00000007");
    assert_eq!(encode_u64(0x0123_4567_89ab_cdef), *b"0123456789abcdef");
    assert_eq!(encode_u128(1), *b"00000000000000000000000000000001");
    assert_eq!(decode_u64(b"0123456789ABCDEF"), Ok(0x0123_4567_89ab_cdef));
    assert_eq!(decode_u64(b"+123456789abcdef"), Err(DecodeError::NotADigit { at: 0, byte: b'+' }));
    let name: [u8; 8] = encode_array(&[0xde, 0xad, 0xbe, 0xef]);
    assert_eq!(name, *b"deadbeef");
    const KEY: Result<[u8; 2], DecodeError> = decode_lower_array(b"beef");
    assert_eq!(KEY, Ok([0xbe, 0xef]));
}

#[test]
fn an_array_encodes_to_its_str_on_the_stack() {
    let mut digest = [0u8; 20];
    for (at, byte) in digest.iter_mut().enumerate() {
        *byte = u8::try_from(at * 13).unwrap();
    }
    let mut place = [0u8; 40];
    let text = encode_array_str(&digest, &mut place);
    assert_eq!(text, reference(&digest));
    let mut place = [0u8; 8];
    assert_eq!(encode_array_str(&[0xde, 0xad, 0xbe, 0xef], &mut place), "deadbeef");
}

#[test]
fn malformed_input_allocates_nothing() {
    let alloc = blaze_own::testing::Counting::new(heap());
    for text in [b"012345x7", b"0123456x"] {
        assert!(decode_in(text, &alloc).is_err());
    }
    assert_eq!(decode_in(b"001", &alloc).map(|_| ()), Err(DecodeError::OddLength { len: 3 }));
    for byte in 0x80u8..=0xff {
        for (at, text) in [(0, [byte, b'0']), (1, [b'0', byte])] {
            let error = DecodeError::NotADigit { at, byte };
            assert_eq!(decode_in(&text, &alloc).map(|_| ()), Err(error));
            assert_eq!(decode_into(&text, &mut [0]), Err(error));
            assert_eq!(decode_array::<1>(&text), Err(error));
            assert_eq!(decode_lower_array::<1>(&text), Err(error));
        }
    }
    assert_eq!(alloc.allocations(), 0);
}

#[test]
fn fixed_decodes_require_exact_pairs_and_slice_decodes_preserve_the_tail() {
    assert_eq!(encoded_len(usize::MAX / 2), Some(usize::MAX - 1));
    assert_eq!(encoded_len(usize::MAX / 2 + 1), None);
    assert_eq!(decode_array::<0>(b""), Ok([]));
    assert_eq!(decode_array::<0>(b"00"), Err(DecodeError::Length { expected: 0, actual: 2 }));
    assert_eq!(decode_lower_array::<1>(b"abcd"), Err(DecodeError::Length { expected: 2, actual: 4 }));
    let mut out = [0x55; 2];
    assert_eq!(decode_into(b"abc", &mut out), Err(DecodeError::OddLength { len: 3 }));
    assert_eq!(
        decode_into(b"abcdef", &mut out),
        Err(DecodeError::OutputTooSmall(OutputTooSmall { need: 3, have: 2 }))
    );
    assert_eq!(out, [0x55; 2]);
    assert_eq!(decode_into(b"aB", &mut out), Ok(1));
    assert_eq!(out, [0xab, 0x55]);
    assert_eq!(decode_into(b"aBcD", &mut out), Ok(2));
    assert_eq!(out, [0xab, 0xcd]);
}

#[test]
fn decoded_storage_releases_bytes() {
    let alloc = blaze_own::testing::Counting::new(heap());
    {
        let bytes: Result<blaze_own::Vec<u8, _>, DecodeError> = decode_in(b"aB", &alloc);
        let bytes = bytes.unwrap();
        assert_eq!(bytes.as_slice(), &[0xab]);
        assert_eq!(alloc.live(), 1);
    }
    alloc.assert_empty();
}

#[test]
fn every_refusal_names_its_offset() {
    assert_eq!(decode_in(b"abc", heap()).map(|_| ()), Err(DecodeError::OddLength { len: 3 }));
    assert_eq!(
        decode_in(b"00zz", heap()).map(|_| ()),
        Err(DecodeError::NotADigit { at: 2, byte: b'z' })
    );
    assert_eq!(decode_array::<2>(b"0a0"), Err(DecodeError::Length { expected: 4, actual: 3 }));
    assert_eq!(decode_array::<2>(b"0a0 "), Err(DecodeError::NotADigit { at: 3, byte: b' ' }));
    assert_eq!(decode_into(b"0\xff", &mut [0]), Err(DecodeError::NotADigit { at: 1, byte: 0xff }));
    assert_eq!(decode_lower_array::<1>("é".as_bytes()), Err(DecodeError::NotADigit { at: 0, byte: 0xc3 }));
    assert_eq!(decode_lower_array::<2>(b"0a0B"), Err(DecodeError::NotADigit { at: 3, byte: b'B' }));
    assert_eq!(decode_array::<2>(b"0a0B"), Ok([0x0a, 0x0b]));
    let mut small = [0u8; 1];
    assert_eq!(
        decode_into(b"0a0b", &mut small),
        Err(DecodeError::OutputTooSmall(OutputTooSmall { need: 2, have: 1 }))
    );
    let mut small = [0u8; 3];
    assert_eq!(encode_into(&[1, 2], &mut small), Err(OutputTooSmall { need: 4, have: 3 }));
}

#[test]
fn display_and_comparison_write_nothing_extra() {
    let digest = [0xa5u8; 40];
    let mut text = String::new_in(heap());
    write!(text, "{}", Hex(&digest)).unwrap();
    assert_eq!(text, reference(&digest));
    text.clear();
    write!(text, "{:?}", Hex(&[0x00, 0xff])).unwrap();
    assert_eq!(text.as_str(), "00ff");
    assert!(is_encoding("000fa5ff", &[0x00, 0x0f, 0xa5, 0xff]));
    assert!(!is_encoding("000FA5FF", &[0x00, 0x0f, 0xa5, 0xff]));
    assert!(!is_encoding("0fa5ff", &[0x00, 0x0f, 0xa5, 0xff]));
}

/// Moved from blaze-format's `hex` tests when it was deleted: a sign or space where a digit
/// goes (`u8::from_str_radix`, which two old copies used, took `+5` for a byte), a mismatch in
/// the last digit, and an append after text already there.
#[test]
fn a_checksum_is_its_digits_and_nothing_else() {
    let mut checksum = [0u8; 64];
    for pair in checksum.chunks_exact_mut(2) {
        pair.copy_from_slice(b"75");
    }
    assert_eq!(decode_array::<32>(&checksum), Ok([0x75; 32]));
    for byte in [b'+', b' '] {
        checksum[0] = byte;
        assert_eq!(decode_array::<32>(&checksum), Err(DecodeError::NotADigit { at: 0, byte }));
    }
    assert_eq!(decode_array::<1>(b"g0"), Err(DecodeError::NotADigit { at: 0, byte: b'g' }));
    assert!(!is_encoding("000fa5fe", &[0x00, 0x0f, 0xa5, 0xff]));
    let mut appended = String::new_in(heap());
    appended.push_str("x");
    encode_append(&[0x00, 0x0f, 0xf0, 0x5a, 0xa5, 0xff], &mut appended);
    assert_eq!(appended.as_str(), "x000ff05aa5ff");
}

/// blaze-global's `bundle::unhex` as it was (`to_digit(16)`, either case): the reference for
/// [`decode_array`].
fn decode_reference<const N: usize>(text: &[u8]) -> Option<[u8; N]> {
    if text.len() != 2 * N {
        return None;
    }
    let digit = |it: u8| char::from(it).to_digit(16).map(|digit| u8::try_from(digit).unwrap());
    let mut out = [0; N];
    for (at, pair) in text.chunks_exact(2).enumerate() {
        out[at] = (digit(pair[0])? << 4) | digit(pair[1])?;
    }
    Some(out)
}

/// blaze-inproc's `handshake::unhex` as it was (lowercase only): the reference for
/// [`decode_lower_array`].
fn decode_lower_reference<const N: usize>(text: &[u8]) -> Option<[u8; N]> {
    if text.len() != 2 * N {
        return None;
    }
    let digit = |it: u8| match it {
        b'0'..=b'9' => Some(it - b'0'),
        b'a'..=b'f' => Some(it - b'a' + 10),
        _ => None,
    };
    let mut out = [0; N];
    for (at, pair) in text.chunks_exact(2).enumerate() {
        out[at] = (digit(pair[0])? << 4) | digit(pair[1])?;
    }
    Some(out)
}

/// The fixed decodes accept and refuse what the copies they replaced did, on texts of digits,
/// near-digits and any byte.
#[test]
fn decodes_as_the_copies_did() {
    check(Config::DEFAULT, |tape| {
        let text = tape.vec(0..=19, "text", |tape| match tape.below(2, "kind") {
            0 => *tape.one_of(b"09afAFg+", "digit or near one"),
            _ => tape.int::<u8>("any byte"),
        });
        assert_eq!(decode_array::<8>(&text).ok(), decode_reference::<8>(&text));
        assert_eq!(decode_lower_array::<8>(&text).ok(), decode_lower_reference::<8>(&text));
        assert_eq!(decode_array::<4>(&text).ok(), decode_reference::<4>(&text));
    });
}

/// The vector path is its scalar twin at every length and alignment around the 16-byte blocks.
#[test]
fn the_vector_path_is_the_scalar_one() {
    let mut bytes = [0u8; 512];
    for (at, byte) in bytes.iter_mut().enumerate() {
        *byte = u8::try_from(at % 256).unwrap();
    }
    for start in 0..17 {
        for len in [0, 1, 15, 16, 17, 31, 32, 33, 100, 255, 256, 257, 495] {
            let input = &bytes[start..start + len];
            let mut vector = [0u8; 2 * 495];
            let mut scalar = [0u8; 2 * 495];
            let encoded = encode_into(input, &mut vector[..2 * len]).unwrap();
            encode_scalar(input, &mut scalar[..2 * len]);
            assert_eq!(encoded.as_bytes(), &scalar[..2 * len], "start {start}, len {len}");
        }
    }
}

/// The invariant: encoding matches `{:02x}` and decoding reads it back, in either case.
#[test]
fn property_round_trip() {
    check(Config::DEFAULT, |tape| {
        let bytes = tape.bytes(0..=99, "bytes");
        let mut out = [0u8; 2 * 99];
        let lower = encode_into(&bytes, &mut out).unwrap();
        assert_eq!(lower, reference(&bytes));
        assert!(is_encoding(lower, &bytes));
        assert_eq!(decode_in(lower.as_bytes(), heap()).unwrap().as_slice(), bytes.as_slice());
        let upper = &mut out[..2 * bytes.len()];
        upper.make_ascii_uppercase();
        assert_eq!(decode_in(upper, heap()).unwrap().as_slice(), bytes.as_slice());
        if let Some(prefix) = bytes.get(..8) {
            let first: &[u8; 8] = prefix.try_into().unwrap();
            let text: [u8; 16] = encode_array(first);
            assert_eq!(decode_lower_array::<8>(&text), Ok(*first));
            assert_eq!(decode_u64(&text), Ok(u64::from_be_bytes(*first)));
            assert_eq!(text, encode_u64(u64::from_be_bytes(*first)));
        }
    });
}

/// CONTROL (rule 23), bstd's hex.rs control kept: a decoder that reads each pair low digit first
/// (`lo << 4 | hi`, planted by swapping the digits of every pair before `decode_into`) is caught
/// by the round-trip oracle, and the decoder as it is passes it.
#[test]
fn the_oracle_catches_swapped_nibbles() {
    blaze_sim::control(Config::cases(128), false, true, "round trip", |tape, plant| {
        let bytes = tape.bytes(1..=16, "bytes");
        let mut text = [0u8; 32];
        let text = &mut text[..2 * bytes.len()];
        assert_eq!(encode_into(&bytes, text).unwrap().len(), 2 * bytes.len());
        if plant {
            text.chunks_exact_mut(2).for_each(|pair| pair.swap(0, 1));
        }
        let mut got = [0u8; 16];
        let n = decode_into(text, &mut got).map_err(|error| {
            let mut message = String::new_in(heap());
            write!(message, "{error}").unwrap();
            blaze_sim::Broke::Harness(message.as_str().into())
        })?;
        if got[..n] != bytes[..] {
            let mut message = String::new_in(heap());
            write!(message, "round trip: {bytes:02x?} came back {:02x?}", &got[..n]).unwrap();
            return Err(blaze_sim::Broke::oracle(message.as_str()));
        }
        Ok(())
    });
}

#[test]
fn pair_validation_reports_the_first_invalid_byte_in_both_modes() {
    for a in 0u8..=255 {
        for b in 0u8..=255 {
            for lower in [false, true] {
                let digit = |x| match x {
                    b'0'..=b'9' => Some(x - b'0'),
                    b'a'..=b'f' => Some(x - b'a' + 10),
                    b'A'..=b'F' if !lower => Some(x - b'A' + 10),
                    _ => None,
                };
                let expected = match (digit(a), digit(b)) {
                    (None, _) => Err(DecodeError::NotADigit { at: 0, byte: a }),
                    (_, None) => Err(DecodeError::NotADigit { at: 1, byte: b }),
                    (Some(hi), Some(lo)) => Ok([(hi << 4) | lo]),
                };
                assert_eq!(decode_array_with::<1>(lower, &[a, b]), expected);
            }
        }
    }
}
