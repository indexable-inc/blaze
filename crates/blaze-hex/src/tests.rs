//! RFC 4648 section 10's base16 vectors, every refusal by its offset, the integer forms, the
//! vector path against the scalar one, and the round trip as a property.

use core::fmt::Write as _;
use std::{format, string::String as StdString, vec, vec::Vec as StdVec};

use blaze_own::Alloc;
use blaze_sim::{Config, check};

use crate::*;

/// The test's allocator (D102): the process heap's handle, never `Global`.
fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

/// What `{:02x}` writes of each byte: the reference the copies used.
fn reference(bytes: &[u8]) -> StdString {
    bytes.iter().map(|it| format!("{it:02x}")).collect()
}

fn enc(bytes: &[u8]) -> StdString {
    let mut out = vec![0u8; 2 * bytes.len()];
    StdString::from(encode_into(bytes, &mut out).unwrap())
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
        assert_eq!(enc(plain.as_bytes()), lower, "{plain:?}");
        let mut out = vec![0u8; 2 * plain.len()];
        assert_eq!(encode_upper_into(plain.as_bytes(), &mut out).unwrap(), lower.to_uppercase());
        assert_eq!(decode_in(lower.as_bytes(), heap()).unwrap().as_slice(), plain.as_bytes());
        assert_eq!(decode_in(lower.to_uppercase().as_bytes(), heap()).unwrap().as_slice(), plain.as_bytes());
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
fn every_refusal_names_its_offset() {
    assert_eq!(decode_in(b"abc", heap()).map(|_| ()), Err(DecodeError::OddLength { len: 3 }));
    assert_eq!(
        decode_in(b"00zz", heap()).map(|_| ()),
        Err(DecodeError::NotADigit { at: 2, byte: b'z' })
    );
    assert_eq!(decode_array::<2>(b"0a0"), Err(DecodeError::Length { expected: 4, actual: 3 }));
    assert_eq!(decode_array::<2>(b"0a0 "), Err(DecodeError::NotADigit { at: 3, byte: b' ' }));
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
    let mut text = StdString::new();
    write!(text, "{}", Hex(&digest)).unwrap();
    assert_eq!(text, reference(&digest));
    assert_eq!(format!("{:?}", Hex(&[0x00, 0xff])), "00ff");
    assert!(is_encoding("000fa5ff", &[0x00, 0x0f, 0xa5, 0xff]));
    assert!(!is_encoding("000FA5FF", &[0x00, 0x0f, 0xa5, 0xff]));
    assert!(!is_encoding("0fa5ff", &[0x00, 0x0f, 0xa5, 0xff]));
}

/// The vector path is its scalar twin at every length and alignment around the 16-byte blocks.
#[test]
fn the_vector_path_is_the_scalar_one() {
    let bytes: StdVec<u8> = (0..=255u8).chain(0..=255u8).collect();
    for start in 0..17 {
        for len in [0, 1, 15, 16, 17, 31, 32, 33, 100, 255, 256, 257, 495] {
            let input = &bytes[start..start + len];
            let mut vector = vec![0u8; 2 * len];
            let mut scalar = vec![0u8; 2 * len];
            encode_into(input, &mut vector).unwrap();
            encode_scalar(input, &mut scalar);
            assert_eq!(vector, scalar, "start {start}, len {len}");
        }
    }
}

/// The invariant: encoding matches `{:02x}` and decoding reads it back, in either case.
#[test]
fn property_round_trip() {
    check(Config::DEFAULT, |tape| {
        let bytes: StdVec<u8> = tape.bytes(0..=99, "bytes");
        let lower = enc(&bytes);
        assert_eq!(lower, reference(&bytes));
        assert!(is_encoding(&lower, &bytes));
        assert_eq!(decode_in(lower.as_bytes(), heap()).unwrap().as_slice(), bytes.as_slice());
        let upper = lower.to_uppercase();
        assert_eq!(decode_in(upper.as_bytes(), heap()).unwrap().as_slice(), bytes.as_slice());
        if let Some(first) = bytes.first_chunk::<8>() {
            let text: [u8; 16] = encode_array(first);
            assert_eq!(decode_lower_array::<8>(&text), Ok(*first));
            assert_eq!(decode_u64(&text), Ok(u64::from_be_bytes(*first)));
            assert_eq!(text, encode_u64(u64::from_be_bytes(*first)));
        }
    });
}
