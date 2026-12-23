//! RFC 8949's appendix A, each deterministic-encoding rule with a refused non-canonical input,
//! the bounds, the field reader, the event stream, and the round trip against `Value` with its
//! planted-bug control.

use core::fmt;

use blaze_mem::{Frame, Tag};

use blaze_data::{Int, Map, ToValue, Value};
use blaze_own::{Alloc, Box, Erased, String, Vec, cap};
use blaze_sim::{Broken, Config, Expect, NoPlant, Plant, Planted, Point, PointId, Tape, check, controls};

use crate::{
    CborPlant, Decoder, Encoder, Error, Event, Head, Limits, Reader, StreamError, StreamWhat, major,
    must_err, must_ok, read_in, to_vec_in, why, write_into_planted,
};

fn hex(text: &str) -> cap::Vec<u8> using alloc: Alloc<'_> {
    let mut digits = cap::Vec::with_capacity(text.len());
    digits.extend_from_iter(text.bytes().filter(|b| !b.is_ascii_whitespace()));
    let len = digits.len() / 2;
    let mut bytes = cap::Vec::from_elem(0, len);
    assert_eq!(blaze_hex::decode_into(&digits, &mut bytes), Ok(len));
    bytes
}

fn read<'a>(bytes: &[u8], alloc: Alloc<'a>) -> Value<Alloc<'a>> {
    match read_in(bytes, Limits::DEFAULT, alloc) {
        Ok(value) => value,
        Err(error) => panic!("{bytes:02x?}: {error}"),
    }
}

fn refused(text: &str, alloc: Alloc<'_>) -> Error {
    with alloc = alloc {
        let bytes = hex(text);
        match read_in(&bytes, Limits::DEFAULT, alloc) {
            Ok(value) => panic!("{text} read as {value:?}"),
            Err(error) => error,
        }
    }
}

fn map_value<'a, const N: usize>(alloc: Alloc<'a>, entries: [(&str, Value<Alloc<'a>>); N]) -> Value<Alloc<'a>> {
    let mut map = Map::new_in(alloc);
    for (key, value) in entries {
        map.insert(String::from_str_in(key, alloc), value);
    }
    Value::Map(map)
}

/// Appendix A's vectors that are deterministic: read as the value, and the value written back
/// as the same bytes.
#[test]
fn appendix_a_reads_and_writes_back() {
    let frame = must_ok(Frame::with_reserve(4usize << 30, Tag::Codegen), "reserve frame");
    let erased = Erased::new(&frame);
    let alloc = erased.handle();
    let ints: &[(&str, Value<Alloc<'_>>)] = &[
        ("00", 0.to_value(alloc)),
        ("01", 1.to_value(alloc)),
        ("0a", 10.to_value(alloc)),
        ("17", 23.to_value(alloc)),
        ("1818", 24.to_value(alloc)),
        ("1819", 25.to_value(alloc)),
        ("1864", 100.to_value(alloc)),
        ("1903e8", 1000.to_value(alloc)),
        ("1a000f4240", 1_000_000.to_value(alloc)),
        ("1b000000e8d4a51000", 1_000_000_000_000u64.to_value(alloc)),
        ("1bffffffffffffffff", u64::MAX.to_value(alloc)),
        ("20", (-1).to_value(alloc)),
        ("29", (-10).to_value(alloc)),
        ("3863", (-100).to_value(alloc)),
        ("3903e7", (-1000).to_value(alloc)),
        ("3b7fffffffffffffff", i64::MIN.to_value(alloc)),
        ("f90000", 0.0.to_value(alloc)),
        ("f98000", (-0.0).to_value(alloc)),
        ("f93c00", 1.0.to_value(alloc)),
        ("fb3ff199999999999a", 1.1.to_value(alloc)),
        ("f93e00", 1.5.to_value(alloc)),
        ("f97bff", 65504.0.to_value(alloc)),
        ("fa47c35000", 100_000.0.to_value(alloc)),
        ("fa7f7fffff", 3.4028234663852886e38.to_value(alloc)),
        ("fb7e37e43c8800759c", 1.0e300.to_value(alloc)),
        ("f90001", 5.960464477539063e-8.to_value(alloc)),
        ("fa00000001", f64::from(f32::from_bits(1)).to_value(alloc)),
        ("fb0000000000000001", f64::from_bits(1).to_value(alloc)),
        ("f90400", 0.00006103515625.to_value(alloc)),
        ("f9c400", (-4.0).to_value(alloc)),
        ("fbc010666666666666", (-4.1).to_value(alloc)),
        ("f97c00", f64::INFINITY.to_value(alloc)),
        ("f97e00", f64::NAN.to_value(alloc)),
        ("f9fc00", f64::NEG_INFINITY.to_value(alloc)),
        ("f4", false.to_value(alloc)),
        ("f5", true.to_value(alloc)),
        ("f6", Value::Null),
        ("60", "".to_value(alloc)),
        ("6161", "a".to_value(alloc)),
        ("6449455446", "IETF".to_value(alloc)),
        ("62225c", "\"\\".to_value(alloc)),
        ("62c3bc", "\u{fc}".to_value(alloc)),
        ("63e6b0b4", "\u{6c34}".to_value(alloc)),
        ("64f0908591", "\u{10151}".to_value(alloc)),
        ("80", Value::List(Vec::new_in(alloc))),
        ("83010203", [1, 2, 3].to_value(alloc)),
        ("8301820203820405", [1.to_value(alloc), [2, 3].to_value(alloc), [4, 5].to_value(alloc)].to_value(alloc)),
        (
            "98190102030405060708090a0b0c0d0e0f101112131415161718181819",
            [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25].to_value(alloc),
        ),
        ("a0", Value::Map(Map::new_in(alloc))),
        ("a26161016162820203", map_value(alloc, [("a", 1.to_value(alloc)), ("b", [2, 3].to_value(alloc))])),
        ("826161a161626163", ["a".to_value(alloc), map_value(alloc, [("b", "c".to_value(alloc))])].to_value(alloc)),
        ("a56161614161626142616361436164614461656145", map_value(alloc, [("a", "A"), ("b", "B"), ("c", "C"), ("d", "D"), ("e", "E")].map(|(k, v)| (k, v.to_value(alloc))))),
    ];
    with alloc = alloc {
        for (text, value) in ints {
            let bytes = hex(text);
            assert_eq!(read(&bytes, alloc), *value, "{text}");
            assert_eq!(to_vec_in(value, alloc).as_slice(), bytes.as_slice(), "{text}");
        }
    }
    let bytes = Value::Bytes(Vec::from_array_in([1u8, 2, 3, 4], alloc));
    assert_eq!(read(&[0x44, 0x01, 0x02, 0x03, 0x04], alloc), bytes);
    assert_eq!(to_vec_in(&bytes, alloc).as_slice(), [0x44, 0x01, 0x02, 0x03, 0x04].as_slice());
    assert_eq!(read(&[0x40], alloc), Value::Bytes(Vec::new_in(alloc)));
}

/// Appendix A's vectors that have no `Value` or break the deterministic rules: refused, by name.
#[test]
fn appendix_a_outside_the_rules_is_refused() {
    let frame = must_ok(Frame::with_reserve(4usize << 30, Tag::Codegen), "reserve frame");
    let erased = Erased::new(&frame);
    let alloc = erased.handle();
    let cases: &[(&str, usize, &str)] = &[
        ("3bffffffffffffffff", 0, why::NEGATIVE_PAST_I64),
        ("3b8000000000000000", 0, why::NEGATIVE_PAST_I64),
        ("62c080", 0, why::NOT_UTF8),
        ("63eda080", 0, why::NOT_UTF8),
        ("a163edb08000", 1, why::NOT_UTF8),
        ("c074323031332d30332d32315432303a30343a30305a", 0, why::TAG),
        ("c11a514b67b0", 0, why::TAG),
        ("f7", 0, why::SIMPLE),
        ("f0", 0, why::SIMPLE),
        ("f818", 0, why::SIMPLE),
        ("f8ff", 0, why::SIMPLE),
        ("a201020304", 1, why::KEY_NOT_TEXT),
        ("fa7f800000", 0, why::FLOAT_NOT_SHORTEST),
        ("fa7fc00000", 0, why::NAN_NOT_CANONICAL),
        ("fa ff800000", 0, why::FLOAT_NOT_SHORTEST),
        ("fb7ff0000000000000", 0, why::FLOAT_NOT_SHORTEST),
        ("fb7ff8000000000000", 0, why::NAN_NOT_CANONICAL),
        ("fbfff0000000000000", 0, why::FLOAT_NOT_SHORTEST),
        ("5f42010243030405ff", 0, why::INDEFINITE),
        ("7f657374726561646d696e67ff", 0, why::INDEFINITE),
        ("9fff", 0, why::INDEFINITE),
        ("9f018202039f0405ffff", 0, why::INDEFINITE),
        ("bf61610161629f0203ffff", 0, why::INDEFINITE),
        ("826161bf61626163ff", 3, why::INDEFINITE),
    ];
    for &(text, at, why) in cases {
        assert_eq!(refused(text, alloc), Error { at, why }, "{text}");
    }
}

/// Each rule of RFC 8949 4.2.1, a canonical input read and a non-canonical one refused.
#[test]
fn each_deterministic_rule_refuses_its_breach() {
    let frame = must_ok(Frame::with_reserve(4usize << 30, Tag::Codegen), "reserve frame");
    let erased = Erased::new(&frame);
    let alloc = erased.handle();
    // Shortest heads: numbers, and every length's head.
    assert_eq!(read(&[0x17], alloc), 23.to_value(alloc));
    assert_eq!(refused("1817", alloc), Error { at: 0, why: why::NOT_SHORTEST });
    assert_eq!(refused("190017", alloc), Error { at: 0, why: why::NOT_SHORTEST });
    assert_eq!(refused("1a0000ffff", alloc), Error { at: 0, why: why::NOT_SHORTEST });
    assert_eq!(refused("1b00000000ffffffff", alloc), Error { at: 0, why: why::NOT_SHORTEST });
    assert_eq!(refused("3817", alloc), Error { at: 0, why: why::NOT_SHORTEST });
    assert_eq!(refused("5800", alloc), Error { at: 0, why: why::NOT_SHORTEST });
    assert_eq!(refused("780161", alloc), Error { at: 0, why: why::NOT_SHORTEST });
    assert_eq!(refused("9800", alloc), Error { at: 0, why: why::NOT_SHORTEST });
    assert_eq!(refused("b800", alloc), Error { at: 0, why: why::NOT_SHORTEST });
    assert_eq!(refused("1c", alloc), Error { at: 0, why: why::INDEFINITE });
    // Definite lengths only.
    assert_eq!(refused("5fff", alloc), Error { at: 0, why: why::INDEFINITE });
    assert_eq!(refused("bfff", alloc), Error { at: 0, why: why::INDEFINITE });
    assert_eq!(refused("ff", alloc), Error { at: 0, why: why::INDEFINITE });
    // Keys in their encodings' bytewise order, the shorter first, none twice.
    let ordered = [0xa2, 0x61, b'b', 1, 0x62, b'a', b'a', 2];
    assert_eq!(read(&ordered, alloc), map_value(alloc, [("b", 1.to_value(alloc)), ("aa", 2.to_value(alloc))]));
    let reversed = map_value(alloc, [("aa", 2.to_value(alloc)), ("b", 1.to_value(alloc))]);
    assert_eq!(to_vec_in(&reversed, alloc).as_slice(), ordered.as_slice());
    assert_eq!(refused("a2 626161 02 6162 01", alloc), Error { at: 5, why: why::KEY_ORDER });
    assert_eq!(refused("a2 6162 01 6161 02", alloc), Error { at: 4, why: why::KEY_ORDER });
    assert_eq!(refused("a2 6161 01 6161 02", alloc), Error { at: 4, why: why::KEY_TWICE });
    // Shortest exact floats; one NaN.
    assert_eq!(refused("fa3f800000", alloc), Error { at: 0, why: why::FLOAT_NOT_SHORTEST });
    assert_eq!(refused("fb3ff0000000000000", alloc), Error { at: 0, why: why::FLOAT_NOT_SHORTEST });
    assert_eq!(refused("fb3ff8000000000000", alloc), Error { at: 0, why: why::FLOAT_NOT_SHORTEST });
    assert_eq!(refused("fb47efffffe0000000", alloc), Error { at: 0, why: why::FLOAT_NOT_SHORTEST });
    assert_eq!(refused("f97e01", alloc), Error { at: 0, why: why::NAN_NOT_CANONICAL });
    assert_eq!(refused("f9fe00", alloc), Error { at: 0, why: why::NAN_NOT_CANONICAL });
    assert_eq!(to_vec_in(&f64::from_bits(0x7ff8_0000_0000_0001).to_value(alloc), alloc).as_slice(), [0xf9, 0x7e, 0x00].as_slice(), "every NaN is one");
    assert_eq!(to_vec_in(&1.0e-7.to_value(alloc), alloc).as_slice(), [0xfb, 0x3e, 0x7a, 0xd7, 0xf2, 0x9a, 0xbc, 0xaf, 0x48].as_slice());
    assert_eq!(to_vec_in(&0.5f32.to_value(alloc), alloc).as_slice(), [0xf9, 0x38, 0x00].as_slice());
    assert_eq!(to_vec_in(&f64::from(f32::MIN_POSITIVE).to_value(alloc), alloc).as_slice(), [0xfa, 0x00, 0x80, 0x00, 0x00].as_slice());
    // One value, then the end.
    assert_eq!(refused("0000", alloc), Error { at: 1, why: why::BYTES_AFTER });
    assert_eq!(refused("", alloc), Error { at: 0, why: why::END_AT_VALUE });
}

#[test]
fn bounds_are_parameters_and_refused() {
    let frame = must_ok(Frame::with_reserve(4usize << 30, Tag::Codegen), "reserve frame");
    let erased = Erased::new(&frame);
    let alloc = erased.handle();
    let limits = Limits { most_depth: 2, ..Limits::DEFAULT };
    assert!(read_in(&[0x81, 0x81, 0x00], limits, alloc).is_ok());
    assert_eq!(
        must_err(read_in(&[0x81, 0x81, 0x81, 0x00], limits, alloc), "enforce read limit"),
        Error { at: 2, why: why::TOO_DEEP },
    );
    assert_eq!(
        must_err(read_in(&[0xa1, 0x61, 0x61, 0x81, 0xa0], limits, alloc), "enforce read limit"),
        Error { at: 4, why: why::TOO_DEEP },
    );
    let limits = Limits { most_bytes: 2, ..Limits::DEFAULT };
    assert_eq!(
        must_err(read_in(&[0x19, 0x03, 0xe8], limits, alloc), "enforce read limit"),
        Error { at: 0, why: why::TOO_LARGE },
    );
    // A length is checked against the input before anything is sized by it.
    assert_eq!(refused("9affffffff00", alloc), Error { at: 0, why: why::ARRAY_PAST_INPUT });
    assert_eq!(refused("baffffffff00", alloc), Error { at: 0, why: why::MAP_PAST_INPUT });
    assert_eq!(refused("a2616100", alloc), Error { at: 0, why: why::MAP_PAST_INPUT });
    assert_eq!(refused("5affffffff00", alloc), Error { at: 0, why: why::BYTES_PAST_INPUT });
    assert_eq!(refused("7b00000001000000000000", alloc), Error { at: 0, why: why::TEXT_PAST_INPUT });
    assert_eq!(refused("62c3", alloc), Error { at: 0, why: why::TEXT_PAST_INPUT });
    assert_eq!(refused("61ff", alloc), Error { at: 0, why: why::NOT_UTF8 });
    assert_eq!(refused("1903", alloc), Error { at: 1, why: why::END_IN_VALUE });
    assert_eq!(refused("8201", alloc), Error { at: 0, why: why::ARRAY_PAST_INPUT });
    assert_eq!(refused("a16161", alloc), Error { at: 1, why: why::TEXT_PAST_INPUT });
}

/// `check` says of bytes what `read_in` says, building nothing: each input below, canonical
/// or breaking one rule or one bound, is taken by both or refused by both with the same
/// offset and reason. The control: a key out of order, refused at its offset by name.
#[test]
fn check_agrees_with_the_reader() {
    let frame = must_ok(Frame::with_reserve(4usize << 30, Tag::Codegen), "reserve frame");
    let erased = Erased::new(&frame);
    let alloc = erased.handle();
    let inputs = [
        "00", "17", "1818", "3bfffffffffffffffe", "f4", "f5", "f6", "f97e00", "f93800", "fb3e7ad7f29abcaf48",
        "40", "4401020304", "60", "6449455446", "80", "83010203", "a0", "a2 6162 01 626161 02",
        "a1 6161 81 a1 6162 f6", "1817", "5800", "9800", "b800", "1c", "5fff", "bfff", "ff", "9fff",
        "a2 626161 02 6162 01", "a2 6161 01 6161 02", "a201020304", "fa3f800000", "f97e01", "c11a514b67b0",
        "f7", "3bffffffffffffffff", "0000", "", "9affffffff00", "a2616100", "62c3", "61ff", "1903",
        "a16161",
    ];
    with alloc = alloc {
        for limits in [Limits::DEFAULT, Limits { most_depth: 1, most_bytes: 4 }] {
            for text in inputs {
                let bytes = hex(text);
                let read = read_in(&bytes, limits, alloc).map(drop);
                assert_eq!(crate::check(&bytes, limits, alloc), read, "{text} within {limits:?}");
            }
        }
        let swapped = [0xa2, 0x61, 0x61, 0x01, 0x61, 0x62, 0x02];
        assert_eq!(crate::check(&swapped, Limits::DEFAULT, alloc), Ok(()));
        let swapped = [0xa2, 0x61, 0x62, 0x02, 0x61, 0x61, 0x01];
        assert_eq!(crate::check(&swapped, Limits::DEFAULT, alloc), Err(Error { at: 4, why: why::KEY_ORDER }));
    }
}

/// `n` levels, one-element arrays and one-entry maps (key `"k"`) by turns, around a `0`.
fn nested(n: usize) -> cap::Vec<u8> using alloc: Alloc<'_> {
    let mut bytes = cap::Vec::with_capacity(n + (n / 2) * 2 + 1);
    for i in 0..n {
        if i % 2 == 0 {
            bytes.push(0x81);
        } else {
            bytes.extend_from_slice(&[0xa1, 0x61, b'k']);
        }
    }
    bytes.push(0x00);
    bytes
}

#[test]
fn deep_nesting_reads_writes_copies_and_drops() {
    let frame = must_ok(Frame::with_reserve(4usize << 30, Tag::Codegen), "reserve frame");
    let erased = Erased::new(&frame);
    let alloc = erased.handle();
    with alloc = alloc {
        for (n, limits) in [(128, Limits::DEFAULT), (1_000_000, Limits { most_depth: 1_000_000, ..Limits::DEFAULT })] {
            let bytes = nested(n);
            let value = must_ok(read_in(&bytes, limits, alloc), "read nested value");
            assert_eq!(to_vec_in(&value, alloc).as_slice(), bytes.as_slice(), "write(read(bytes)) is the bytes");
            let copy = value.copy_in(alloc);
            assert_eq!(to_vec_in(&copy, alloc).as_slice(), bytes.as_slice(), "the copy writes the same");
            let too_deep = nested(n + 1);
            assert_eq!(must_err(read_in(&too_deep, limits, alloc), "enforce read limit").why, why::TOO_DEEP);
            drop(value);
            drop(copy);
        }
    }
}

/// The field reader blaze-watch's records are read with, as it was moved.
#[test]
fn the_field_reader_reads_records() {
    let frame = must_ok(Frame::with_reserve(4usize << 30, Tag::Codegen), "reserve frame");
    let erased = Erased::new(&frame);
    let alloc = erased.handle();
    let mut out = Vec::new_in(alloc);
    crate::array(&mut out, 4);
    crate::uint(&mut out, 500);
    crate::text(&mut out, "name");
    crate::bytes(&mut out, &[7; 32]);
    crate::boolean(&mut out, true);
    let mut r = Reader::new(out.as_slice());
    assert_eq!(r.array_of(4), Ok(()));
    assert_eq!(r.uint_most(1000, "too many"), Ok(500));
    assert_eq!(r.text(3, "a name past three bytes"), Err(Error { at: 4, why: "a name past three bytes" }));
    assert_eq!(r.text(64, "a name past 64 bytes"), Ok("name"));
    assert_eq!(r.fixed::<32>(), Ok([7; 32]));
    assert_eq!(r.boolean(), Ok(true));
    assert_eq!(r.end(), Ok(()));
    let mut r = Reader::new(out.as_slice());
    assert_eq!(r.array_of(3), Err(Error { at: 0, why: why::RECORD_LENGTH }));
    assert_eq!(Head::new(major::TEXT, 300).as_bytes(), [0x79, 0x01, 0x2c]);
    assert_eq!(crate::head_len(300), 3);
    let mut r = Reader::new(&[0x18, 0x17]);
    assert_eq!(r.uint(), Err(Error { at: 0, why: why::NOT_SHORTEST }));
    assert_eq!(r.at(), 0, "a refusal leaves the reader at the value");
}

#[test]
fn field_lengths_require_whole_pairs_and_checked_ranges() {
    let mut r = Reader::new(&[0xa2, 0, 1, 2]);
    assert_eq!(r.map(2, "cap"), Err(Error { at: 0, why: why::MAP_PAST_INPUT }));
    assert_eq!(r.at(), 0);
    let mut r = Reader::new(&[0xa1, 0, 1]);
    assert_eq!(r.map(1, "cap"), Ok(1));
    assert_eq!(r.take(usize::MAX), Err(Error { at: 1, why: why::END_IN_VALUE }));
    assert_eq!(r.at(), 1);
    assert_eq!(r.take(2), Ok([0, 1].as_slice()));
}

#[test]
fn dense_containers_share_one_value_budget() {
    let frame = must_ok(Frame::with_reserve(16usize << 20, Tag::Codegen), "reserve frame");
    let erased = Erased::new(&frame);
    let alloc = erased.handle();
    let most = Limits::MOST_VALUES;
    with alloc = alloc {
        let mut bytes = cap::Vec::with_capacity(most + 16);
        // The root itself takes one slot. Every remaining byte is a complete item.
        for item in [0x00, 0x80] {
            bytes.clear();
            bytes.extend_from_slice(Head::new(major::ARRAY, crate::wide(most)).as_bytes());
            let end = bytes.len() + most;
            bytes.resize(end, item);
            let error = Error { at: 0, why: why::TOO_MANY_VALUES };
            assert_eq!(crate::check(bytes.as_slice(), Limits::DEFAULT, alloc), Err(error));
            assert_eq!(must_err(read_in(bytes.as_slice(), Limits::DEFAULT, alloc), "enforce read limit"), error);
        }

        // [ {"": 0}, [0, ...] ] uses four slots before the inner list's children.
        // Closing the map must not refund its entry to the next sibling.
        for len in [most - 4, most - 3] {
            bytes.clear();
            bytes.extend_from_slice(&[0x82, 0xa1, 0x60, 0x00]);
            bytes.extend_from_slice(Head::new(major::ARRAY, crate::wide(len)).as_bytes());
            let end = bytes.len() + len;
            bytes.resize(end, 0);
            let mut decoder = must_ok(Decoder::new_in(bytes.as_slice(), Limits::DEFAULT, alloc), "create decoder");
            for _ in 0..5 {
                assert!(must_ok(decoder.next(), "decode event").is_some());
            }
            if len == most - 4 {
                let event = must_ok(decoder.next(), "decode inner list").map(|item| item.event);
                assert_eq!(event, Some(Event::StartList { len }));
            } else {
                let error = Error { at: 4, why: why::TOO_MANY_VALUES };
                for _ in 0..2 {
                    assert_eq!(decoder.next(), Err(error));
                    assert_eq!(decoder.at(), error.at);
                }
                assert_eq!(crate::check(bytes.as_slice(), Limits::DEFAULT, alloc), Err(error));
                assert_eq!(must_err(read_in(bytes.as_slice(), Limits::DEFAULT, alloc), "enforce read limit"), error);
            }
        }
    }
}

#[test]
fn allocation_refusal_preserves_the_item_offset() {
    let storage = blaze_own::Inline::<1>::new();
    let error = Error { at: 0, why: why::ALLOCATION };
    for bytes in [[0x42, 0, 1], [0x62, b'a', b'b']] {
        // The event borrows its payload. Only the owned copy needs space.
        assert_eq!(crate::check(&bytes, Limits::DEFAULT, &storage), Ok(()));
        assert_eq!(read_in(&bytes, Limits::DEFAULT, &storage).map(drop), Err(error));
    }
    let mut decoder = must_ok(Decoder::new_in(&[0x81, 0], Limits::DEFAULT, &storage), "create decoder");
    for _ in 0..2 {
        assert_eq!(decoder.next(), Err(error));
        assert_eq!(decoder.at(), 0);
    }
}

#[test]
fn maximal_lengths_fail_before_reservation() {
    let frame = must_ok(Frame::with_reserve(1usize << 20, Tag::Codegen), "reserve frame");
    let erased = Erased::new(&frame);
    let alloc = erased.handle();
    for (major, why) in [
        (major::ARRAY, why::ARRAY_PAST_INPUT),
        (major::MAP, why::MAP_PAST_INPUT),
        (major::BYTES, why::BYTES_PAST_INPUT),
        (major::TEXT, why::TEXT_PAST_INPUT),
    ] {
        let head = Head::new(major, u64::MAX);
        let error = Error { at: 0, why };
        assert_eq!(crate::check(head.as_bytes(), Limits::DEFAULT, alloc), Err(error));
        assert_eq!(must_err(read_in(head.as_bytes(), Limits::DEFAULT, alloc), "enforce read limit"), error);
    }
}

#[test]
fn rejected_values_do_not_advance_the_stream() {
    let frame = must_ok(Frame::with_reserve(1usize << 20, Tag::Codegen), "reserve frame");
    let erased = Erased::new(&frame);
    let alloc = erased.handle();
    for (text, events, at, why) in [
        ("", 0, 0, why::END_AT_VALUE),
        ("81 ff", 1, 1, why::INDEFINITE),
        ("81 c0 c1 c2 00", 1, 1, why::TAG),
        ("81 9f 9f 00 ff ff", 1, 1, why::INDEFINITE),
        ("bf 60 ff", 0, 0, why::INDEFINITE),
        ("7f 61 c3 61 bc ff", 0, 0, why::INDEFINITE),
        ("81 5c", 1, 1, why::INDEFINITE),
        ("81 7d", 1, 1, why::INDEFINITE),
        ("81 9e", 1, 1, why::INDEFINITE),
        ("81 b9 0001 60 00", 1, 1, why::NOT_SHORTEST),
        ("81 f9 7c01", 1, 1, why::NAN_NOT_CANONICAL),
        ("81 f9 ffff", 1, 1, why::NAN_NOT_CANONICAL),
        ("a1 60 ff", 2, 2, why::INDEFINITE),
        ("a1 60 80 ff", 5, 3, why::BYTES_AFTER),
        ("a1 78 00 00", 1, 1, why::NOT_SHORTEST),
        ("a1 64 f4908080 00", 1, 1, why::NOT_UTF8),
        ("a2 60 80 60 00", 4, 3, why::KEY_TWICE),
        ("a1 60 61 ff", 2, 2, why::NOT_UTF8),
        // The inner count fits only if it reuses the outer sibling's bytes.
        ("82 81 00", 1, 1, why::ARRAY_PAST_INPUT),
        ("a2 60 a1 60 00", 2, 2, why::MAP_PAST_INPUT),
        ("82 81 81 00", 2, 2, why::ARRAY_PAST_INPUT),
        // A payload cannot consume bytes owed to a map value or sibling.
        ("a1 61 61", 1, 1, why::TEXT_PAST_INPUT),
        ("82 41 00", 1, 1, why::BYTES_PAST_INPUT),
        ("82 81 61 ff", 2, 2, why::TEXT_PAST_INPUT),
        ("a2 60 41 00 60", 2, 2, why::BYTES_PAST_INPUT),
        ("82 58 18 0001020304050607 08090a0b0c0d0e0f 1011121314151617", 1, 1, why::BYTES_PAST_INPUT),
    ] {
        with alloc = alloc {
            let bytes = hex(text);
            let error = Error { at, why };
            assert_eq!(crate::check(&bytes, Limits::DEFAULT, alloc), Err(error));
            assert_eq!(read_in(&bytes, Limits::DEFAULT, alloc).map(drop), Err(error));
            let mut decoder = must_ok(Decoder::new_in(&bytes, Limits::DEFAULT, alloc), "create decoder");
            for _ in 0..events {
                assert!(must_ok(decoder.next(), "decode event").is_some());
            }
            for _ in 0..2 {
                assert_eq!(decoder.next(), Err(error));
                assert_eq!(decoder.at(), at);
            }
        }
    }
}

#[test]
fn writers_append_after_existing_bytes() {
    let storage = blaze_own::Inline::<64>::new();
    let stack = blaze_own::Inline::<1024>::new();
    {
        let mut out = Vec::new_in(&storage);
        crate::negative(&mut out, 24);
        crate::bytes_head(&mut out, 0);
        let mut encoder = Encoder::new_in(&mut out, &stack);
        must_ok(encoder.event(&Event::StartList { len: 1 }), "encode event");
        must_ok(encoder.event(&Event::Null), "encode event");
        must_ok(encoder.event(&Event::EndList), "encode event");
        must_ok(encoder.finish(), "finish stream");
        assert_eq!(out.as_slice(), &[0x38, 24, 0x40, 0x81, 0xf6]);
    }
    let mut prefix = Vec::new_in(&storage);
    crate::null(&mut prefix);
    let value = Value::Text(String::from_str_in("a", &stack));
    crate::write_into(&value, &mut prefix, &stack);
    assert_eq!(prefix.as_slice(), &[0xf6, 0x61, b'a']);
}

#[test]
fn empty_key_and_empty_container_each_consume_a_head() {
    let storage = blaze_own::Inline::<64>::new();
    let stack = blaze_own::Inline::<1024>::new();
    {
        let mut out = Vec::from_slice_in(&[0xf6], &storage);
        let mut encoder = Encoder::new_in(&mut out, &stack);
        must_ok(encoder.event(&Event::StartMap { len: 2 }), "start map");
        must_ok(encoder.event(&Event::Key("")), "empty key");
        assert_eq!(must_err(encoder.event(&Event::EndMap), "missing value").what, StreamWhat::TooFew);
        assert_eq!(must_err(encoder.event(&Event::Key("a")), "missing value").what, StreamWhat::KeyNotDue);
        must_ok(encoder.event(&Event::StartMap { len: 0 }), "empty map");
        must_ok(encoder.event(&Event::EndMap), "close empty map");
        must_ok(encoder.event(&Event::Key("a")), "next key");
        must_ok(encoder.event(&Event::Null), "next value");
        must_ok(encoder.event(&Event::EndMap), "close map");
        must_ok(encoder.finish(), "finish stream");
        assert_eq!(out.as_slice(), &[0xf6, 0xa2, 0x60, 0xa0, 0x61, b'a', 0xf6]);
        assert_eq!(crate::check(&[0xa2, 0x60, 0xa0, 0x61, b'a', 0xf6], Limits::DEFAULT, &stack), Ok(()));
    }
}

#[test]
fn events_stream_both_ways() {
    let frame = must_ok(Frame::with_reserve(4usize << 30, Tag::Codegen), "reserve frame");
    let erased = Erased::new(&frame);
    let alloc = erased.handle();
    with alloc = alloc {
        let bytes = [0xa2, 0x61, 0x61, 0x01, 0x61, 0x62, 0x82, 0xf6, 0x43, 0x01, 0x02, 0x03];
        let mut decoder = must_ok(Decoder::new_in(&bytes, Limits::DEFAULT, alloc), "create decoder");
        let mut events = cap::Vec::new();
        while let Some(item) = must_ok(decoder.next(), "decode event") {
            events.push((item.at, item.event));
        }
        assert_eq!(
            events.as_slice(),
            &[
                (0, Event::StartMap { len: 2 }),
                (1, Event::Key("a")),
                (3, Event::Int(Int::from_u64(1))),
                (4, Event::Key("b")),
                (6, Event::StartList { len: 2 }),
                (7, Event::Null),
                (8, Event::Bytes(&[1, 2, 3])),
                (12, Event::EndList),
                (12, Event::EndMap),
            ]
        );
        let mut out = Vec::new_in(alloc);
        let mut encoder = Encoder::new_in(&mut out, alloc);
        for (_, event) in events.as_slice() {
            must_ok(encoder.event(event), "encode event");
        }
        must_ok(encoder.finish(), "finish stream");
        assert_eq!(out.as_slice(), bytes.as_slice());

        out.clear();
        let mut e = Encoder::new_in(&mut out, alloc);
        assert_eq!(must_err(e.event(&Event::Key("a")), "reject invalid event").what, StreamWhat::KeyNotDue);
        must_ok(e.event(&Event::StartMap { len: 2 }), "encode event");
        assert_eq!(must_err(e.event(&Event::Null), "reject invalid event").what, StreamWhat::KeyDue);
        must_ok(e.event(&Event::Key("b")), "encode event");
        must_ok(e.event(&Event::Null), "encode event");
        assert_eq!(must_err(e.event(&Event::Key("a")), "reject invalid event").what, StreamWhat::KeyOrder, "refused, not moved");
        assert_eq!(must_err(e.event(&Event::Key("b")), "reject invalid event").what, StreamWhat::KeyTwice);
        assert_eq!(must_err(e.event(&Event::EndMap), "reject invalid event").what, StreamWhat::TooFew);
        assert_eq!(must_err(e.event(&Event::EndList), "reject invalid event").what, StreamWhat::Unbalanced);
        must_ok(e.event(&Event::Key("aa")), "encode event");
        must_ok(e.event(&Event::Bool(true)), "encode event");
        assert_eq!(must_err(e.event(&Event::Key("ab")), "reject invalid event").what, StreamWhat::TooMany);
        must_ok(e.event(&Event::EndMap), "encode event");
        assert_eq!(must_err(e.event(&Event::Null), "reject invalid event").what, StreamWhat::AfterEnd);
        must_ok(e.finish(), "finish stream");
        assert_eq!(out.as_slice(), [0xa2, 0x61, 0x62, 0xf6, 0x62, 0x61, 0x61, 0xf5].as_slice());
        out.clear();
        let mut e = Encoder::new_in(&mut out, alloc);
        must_ok(e.event(&Event::StartList { len: 0 }), "start empty list");
        let mut out2 = Vec::new_in(alloc);
        let mut e2 = Encoder::new_in(&mut out2, alloc);
        must_ok(e2.event(&Event::StartList { len: 1 }), "encode event");
        assert_eq!(must_err(e2.finish(), "reject incomplete stream").what, StreamWhat::Unfinished);
        must_ok(e.event(&Event::EndList), "encode event");
        must_ok(e.finish(), "finish stream");
    }
}

/// A value from the tape, `depth` levels at most; floats finite or the one NaN.
fn draw_value<'a>(tape: &Tape, depth: u32, alloc: Alloc<'a>) -> Value<Alloc<'a>> {
    let kinds: u8 = if depth == 0 { 5 } else { 7 };
    match tape.int_in(0u8..=kinds, "kind") {
        0 => Value::Null,
        1 => Value::Bool(tape.coin("bool")),
        2 => match tape.coin("signed") {
            true => Value::Int(Int::from_i64(tape.int_in(i64::MIN..=i64::MAX, "i64"))),
            false => Value::Int(Int::from_u64(tape.int_in(0..=u64::MAX, "u64"))),
        },
        3 => Value::Float(match tape.int_in(0u8..=3, "float kind") {
            0 => f64::NAN,
            1 => f64::from(f32::from_bits(tape.int_in(0..=u32::MAX, "f32 bits"))),
            _ => tape.f64_finite("float"),
        }),
        4 => Value::Text(String::from_str_in(&tape.text(0..=8, "text"), alloc)),
        5 => Value::Bytes(Vec::from_slice_in(&tape.bytes(0..=8, "bytes"), alloc)),
        6 => {
            let items = tape.vec(0..=4, "list", |t| draw_value(t, depth - 1, alloc));
            Value::List(Vec::from_iter_in(items, alloc))
        }
        _ => {
            let mut map = Map::new_in(alloc);
            for (key, value) in tape.vec(0..=4, "map", |t| (t.text_from("ab", 0..=3, "key"), draw_value(t, depth - 1, alloc))) {
                map.insert(String::from_str_in(&key, alloc), value);
            }
            Value::Map(map)
        }
    }
}

/// read(write(v)) == v (a NaN read back as the one NaN), the bytes written twice equal, and
/// the decoder's events through the encoder give the same bytes.
fn round_trip<'a>(tape: &Tape, alloc: Alloc<'a>, plant: impl Planted<CborPlant>) -> Result<(), Broken<TripBroken<'a>>> {
    let v = draw_value(tape, 3, alloc);
    with alloc = alloc {
        let mut bytes = cap::Vec::new();
        write_into_planted(&v, alloc, plant, |head, payload| {
            with alloc = alloc {
                bytes.reserve(head.as_bytes().len().saturating_add(payload.len()));
                bytes.extend_from_slice(head.as_bytes());
                bytes.extend_from_slice(payload);
            }
        });
        // `check` takes what was written, as the reader below must (and refuses a planted breach
        // with the reader's error).
        let back = match crate::check(bytes.as_slice(), Limits::SHIPPED, alloc)
            .and_then(|()| read_in(bytes.as_slice(), Limits::SHIPPED, alloc))
        {
            Ok(back) => back,
            Err(error) => return Err(Broken::Oracle(TripBroken::Unread {
                value: v, bytes: Box::from_slice_in(bytes.as_slice(), alloc), error,
            })),
        };
        let canonical = |x: &Value<Alloc<'_>>| to_vec_in(x, alloc);
        if canonical(&back) != bytes.as_slice() || (!has_nan(&v) && back != v) {
            return Err(Broken::Oracle(TripBroken::Differs { value: v, back }));
        }
        let mut out = Vec::new_in(alloc);
        let mut encoder = Encoder::new_in(&mut out, alloc);
        let mut decoder =
            Decoder::new_in(bytes.as_slice(), Limits::SHIPPED, alloc).map_err(|error| Broken::Oracle(TripBroken::Decoder { error }))?;
        while let Some(item) = decoder.next().map_err(|error| Broken::Oracle(TripBroken::Decoder { error }))? {
            encoder.event(&item.event).map_err(|error| Broken::Oracle(TripBroken::Encoder { error }))?;
        }
        encoder.finish().map_err(|error| Broken::Oracle(TripBroken::Encoder { error }))?;
        drop(decoder);
        if out.as_slice() != bytes.as_slice() {
            return Err(Broken::Oracle(TripBroken::Events {
                events: Box::from_slice_in(out.as_slice(), alloc),
                bytes: Box::from_slice_in(bytes.as_slice(), alloc),
            }));
        }
        Ok(())
    }
}

/// The round trip's invariants, each its own value (D165: a control names one by pattern).
#[derive(Clone, PartialEq, Debug)]
enum TripBroken<'a> {
    /// The bytes written for a value were refused by the reader.
    Unread { value: Value<Alloc<'a>>, bytes: Box<[u8], Alloc<'a>>, error: Error },
    /// The value read back is not the one written, or writes other bytes.
    Differs { value: Value<Alloc<'a>>, back: Value<Alloc<'a>> },
    /// The decoder refused bytes the reader took.
    Decoder { error: Error },
    /// The encoder refused the decoder's events.
    Encoder { error: StreamError },
    /// The decoder's events through the encoder gave other bytes.
    Events { events: Box<[u8], Alloc<'a>>, bytes: Box<[u8], Alloc<'a>> },
}

impl fmt::Display for TripBroken<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TripBroken::Unread { value, bytes, error } => {
                write!(f, "the round trip of {value:?} wrote {bytes:02x?}: {error}")
            }
            TripBroken::Differs { value, back } => write!(f, "the round trip of {value:?} gave {back:?}"),
            TripBroken::Decoder { error } => write!(f, "the decoder: {error}"),
            TripBroken::Encoder { error } => write!(f, "the encoder: {error}"),
            TripBroken::Events { events, bytes } => write!(f, "events gave {events:02x?}, not {bytes:02x?}"),
        }
    }
}

impl<'a> Plant<TripBroken<'a>> for CborPlant {
    const NONE: Self = Self::None;
    const ALL: &'static [Self] = &[Self::KeysBytewise];

    fn name(self) -> &'static str {
        match self {
            Self::None => "None",
            Self::KeysBytewise => "KeysBytewise",
        }
    }

    fn breaks(self) -> Expect<TripBroken<'a>> {
        match self {
            Self::None => Expect::new("no invariant", |_| false),
            Self::KeysBytewise => Expect::new("noncanonical key order", |failure| {
                matches!(failure, TripBroken::Unread { error: Error { why: why::KEY_ORDER, .. }, .. })
            }),
        }
    }
}

fn has_nan(v: &Value<Alloc<'_>>) -> bool {
    match v {
        Value::Float(x) => x.is_nan(),
        Value::List(list) => list.iter().any(has_nan),
        Value::Map(map) => map.iter().any(|(_, v)| has_nan(v)),
        Value::Null | Value::Bool(_) | Value::Int(_) | Value::Text(_) | Value::Bytes(_) => false,
    }
}

#[test]
fn the_round_trip_holds() {
    let frame = must_ok(Frame::with_reserve(4usize << 30, Tag::Codegen), "reserve frame");
    let erased = Erased::new(&frame);
    let alloc = erased.handle();
    check(Config::cases(400), |tape| round_trip(tape, alloc, NoPlant));
}

#[test]
fn every_writer_plant_is_caught_by_its_invariant() {
    let frame = must_ok(Frame::with_reserve(4usize << 30, Tag::Codegen), "reserve frame");
    let erased = Erased::new(&frame);
    let alloc = erased.handle();
    controls(Config::cases(400), |tape, plant: CborPlant| round_trip(tape, alloc, plant));
}

// The decoder's caps (D165): drawn down to their least legal values, each reached.

impl blaze_sim::Limits for Limits {
    const SHIPPED: Limits = Limits::SHIPPED;

    fn draw(tape: &Tape) -> Limits {
        Limits {
            most_bytes: tape.limit(Limits::SHIPPED.most_bytes, Limits::SMALLEST.most_bytes, "most bytes"),
            most_depth: tape.limit(Limits::SHIPPED.most_depth, Limits::SMALLEST.most_depth, "most depth"),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum CapPoint {
    TooLarge,
    TooDeep,
}

impl CapPoint {
    const fn point_id(self) -> PointId {
        match self {
            Self::TooLarge => PointId::from_points_macro(concat!(module_path!(), "::CapPoint::TooLarge")),
            Self::TooDeep => PointId::from_points_macro(concat!(module_path!(), "::CapPoint::TooDeep")),
        }
    }
}

impl Point for CapPoint {
    const ALL: &'static [Self] = &[Self::TooLarge, Self::TooDeep];
    const IDS: &'static [PointId] = &[Self::TooLarge.point_id(), Self::TooDeep.point_id()];

    fn id(self) -> PointId {
        self.point_id()
    }
}

/// A read held to its drawn limits: refused for a cap only past that cap, and otherwise read.
#[derive(Clone, PartialEq, Eq, Debug)]
enum CapBroken {
    /// Refused as too large at or under `most_bytes`.
    LargeUnder { len: usize, most: usize },
    /// Refused as too deep at or under `most_depth`.
    DeepUnder { depth: usize, most: usize },
    /// Read although past a cap, or refused for another reason within both.
    Wrong { len: usize, depth: usize, limits: Limits, got: Result<(), Error> },
}

impl fmt::Display for CapBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CapBroken::LargeUnder { len, most } => write!(f, "{len} bytes refused as past a cap of {most}"),
            CapBroken::DeepUnder { depth, most } => write!(f, "{depth} deep refused as past a cap of {most}"),
            CapBroken::Wrong { len, depth, limits, got } => {
                write!(f, "{len} bytes {depth} deep under {limits:?}: ")?;
                match got {
                    Ok(()) => f.write_str("read"),
                    Err(error) => write!(f, "{error}"),
                }
            }
        }
    }
}

/// How deeply `v`'s lists and maps nest: 0 for a scalar.
fn depth_of(v: &Value<Alloc<'_>>) -> usize {
    match v {
        Value::List(list) => 1 + list.iter().map(depth_of).max().unwrap_or(0),
        Value::Map(map) => 1 + map.iter().map(|(_, v)| depth_of(v)).max().unwrap_or(0),
        Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_) | Value::Text(_) | Value::Bytes(_) => 0,
    }
}

fn caps(tape: &Tape, alloc: Alloc<'_>) -> Result<(), Broken<CapBroken>> {
    let limits: Limits = tape.limits();
    let v = draw_value(tape, 3, alloc);
    let bytes = to_vec_in(&v, alloc);
    let (len, depth) = (bytes.len(), depth_of(&v));
    let wrong = |got: Result<(), Error>| Broken::Oracle(CapBroken::Wrong { len, depth, limits, got });
    match read_in(bytes.as_slice(), limits, alloc) {
        Err(Error { why: why::TOO_LARGE, .. }) => {
            tape.reach(CapPoint::TooLarge);
            match len > limits.most_bytes {
                true => Ok(()),
                false => Err(Broken::Oracle(CapBroken::LargeUnder { len, most: limits.most_bytes })),
            }
        }
        Err(Error { why: why::TOO_DEEP, .. }) => {
            tape.reach(CapPoint::TooDeep);
            match depth > limits.most_depth {
                true => Ok(()),
                false => Err(Broken::Oracle(CapBroken::DeepUnder { depth, most: limits.most_depth })),
            }
        }
        Err(error) => Err(wrong(Err(error))),
        Ok(_) if len > limits.most_bytes || depth > limits.most_depth => Err(wrong(Ok(()))),
        Ok(_) => Ok(()),
    }
}

#[test]
fn the_decoder_holds_each_drawn_cap_and_reaches_it() {
    let frame = must_ok(Frame::with_reserve(4usize << 30, Tag::Codegen), "reserve frame");
    let erased = Erased::new(&frame);
    let alloc = erased.handle();
    check(Config::cases(400).must_reach_points(<CapPoint as Point>::IDS), |tape| caps(tape, alloc));
}
