//! Known encodings (DWARF 5 section 7.6's table and wasm's), the word-at-a-time paths against
//! the byte-at-a-time copies they replaced, refusals, the shortest-form read, and allocation.
//! Moved with the code from blaze-format's `leb/tests.rs`.

use blaze_own::{Alloc, Vec};
use blaze_sim::{Config, Tape};

use super::*;

#[global_allocator]
static ALLOC: blaze_alloc_count::Counting = blaze_alloc_count::Counting;

/// The test's allocator (D102): the process heap's handle, never `Global`.
fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

/// The copies this crate replaced, kept as the spec: a byte at a time, as every linker,
/// DWARF writer and the cold columns wrote and read them.
mod reference {
    use blaze_own::{Alloc, Vec};

    pub fn uleb(out: &mut Vec<u8, Alloc<'_>>, mut value: u64) {
        loop {
            let byte = value.to_le_bytes()[0] & 0x7f;
            value >>= 7;
            if value == 0 {
                out.push(byte);
                return;
            }
            out.push(byte | 0x80);
        }
    }

    pub fn sleb(out: &mut Vec<u8, Alloc<'_>>, mut value: i64) {
        loop {
            let byte = value.to_le_bytes()[0] & 0x7f;
            value >>= 7;
            let done = (value == 0 && byte & 0x40 == 0) || (value == -1 && byte & 0x40 != 0);
            if done {
                out.push(byte);
                return;
            }
            out.push(byte | 0x80);
        }
    }

    /// `blaze-link`'s ELF reader: refuses a 10th byte past bit 63.
    pub fn read_uleb(bytes: &[u8], at: &mut usize) -> Option<u64> {
        let (mut value, mut shift, mut i) = (0u64, 0, *at);
        loop {
            let byte = *bytes.get(i)?;
            i += 1;
            if shift == 63 && byte > 1 {
                return None;
            }
            value |= u64::from(byte & 0x7f) << shift;
            if byte & 0x80 == 0 {
                *at = i;
                return Some(value);
            }
            shift += 7;
        }
    }

    pub fn read_sleb(bytes: &[u8], at: &mut usize) -> Option<i64> {
        let (mut value, mut shift, mut i) = (0i64, 0, *at);
        loop {
            let byte = *bytes.get(i)?;
            i += 1;
            if shift == 63 && byte != 0 && byte != 0x7f {
                return None;
            }
            value |= i64::from(byte & 0x7f) << shift;
            shift += 7;
            if byte & 0x80 == 0 {
                if shift < 64 && byte & 0x40 != 0 {
                    value |= !0 << shift;
                }
                *at = i;
                return Some(value);
            }
        }
    }

    /// The wasm linker's reader of a `bits`-bit unsigned value.
    pub fn read_unsigned(bytes: &[u8], at: &mut usize, bits: u32) -> Option<u64> {
        let (mut value, mut shift, mut i) = (0u64, 0, *at);
        loop {
            let byte = *bytes.get(i)?;
            i += 1;
            if shift >= bits {
                return None;
            }
            let low = u64::from(byte & 0x7f);
            if bits - shift < 7 && low >> (bits - shift) != 0 {
                return None;
            }
            value |= low << shift;
            shift += 7;
            if byte & 0x80 == 0 {
                *at = i;
                return Some(value);
            }
        }
    }

    pub fn read_signed(bytes: &[u8], at: &mut usize, bits: u32) -> Option<i64> {
        let (mut value, mut shift, mut i) = (0i64, 0, *at);
        loop {
            let byte = *bytes.get(i)?;
            i += 1;
            if shift >= bits {
                return None;
            }
            value |= i64::from(byte & 0x7f) << shift;
            shift += 7;
            if byte & 0x80 == 0 {
                if shift < 64 && byte & 0x40 != 0 {
                    value |= -1i64 << shift;
                }
                if bits < 64 {
                    let half = 1i64 << (bits - 1);
                    if value < -half || value >= half {
                        return None;
                    }
                }
                *at = i;
                return Some(value);
            }
        }
    }

    /// The wasm linker's 5-byte padded form.
    pub fn padded(mut value: i64, signed: bool) -> [u8; 5] {
        let mut bytes = [0x80; 5];
        for byte in &mut bytes {
            *byte |= value.to_le_bytes()[0] & 0x7f;
            value >>= 7;
        }
        bytes[4] &= if signed { 0x7f } else { 0x0f };
        bytes
    }

    pub fn put_padded(place: &mut [u8], value: i64) {
        let last = place.len() - 1;
        for (at, byte) in place.iter_mut().enumerate() {
            let bits = (value >> (7 * at).min(63)).to_le_bytes()[0] & 0x7f;
            *byte = if at == last { bits } else { bits | 0x80 };
        }
    }

    pub fn skip(bytes: &[u8], at: &mut usize) -> Option<()> {
        read_uleb(bytes, at).map(|_| ()).or_else(|| read_sleb(bytes, at).map(|_| ()))
    }
}

fn u(value: u64) -> Vec<u8, Alloc<'static>> {
    let mut out = Vec::new_in(heap());
    write_u64_in(&mut out, value);
    out
}

fn s(value: i64) -> Vec<u8, Alloc<'static>> {
    let mut out = Vec::new_in(heap());
    write_i64_in(&mut out, value);
    out
}

const UNSIGNED: [u64; 16] = [
    0,
    1,
    0x7f,
    0x80,
    300,
    0x3fff,
    0x4000,
    624_485,
    1 << 35,
    (1 << 56) - 1,
    1 << 56,
    (1 << 63) - 1,
    1 << 63,
    Cast::<u32, u64>::widen(u32::MAX),
    u64::MAX - 1,
    u64::MAX,
];

const SIGNED: [i64; 20] = [
    0,
    1,
    -1,
    63,
    64,
    -64,
    -65,
    -8,
    -123_456,
    1 << 40,
    -(1 << 40),
    (1 << 55) - 1,
    -(1 << 55),
    1 << 55,
    -(1 << 55) - 1,
    (1 << 62) - 1,
    -(1 << 62),
    Cast::<i32, i64>::widen(i32::MIN),
    i64::MIN,
    i64::MAX,
];

/// DWARF 5 section 7.6, figures 22 and 23.
#[test]
fn dwarf_tables() {
    for (value, bytes) in [(2u64, &[2u8][..]), (127, &[127]), (128, &[0x80, 1]), (129, &[0x81, 1]), (130, &[0x82, 1]), (12857, &[0xb9, 100])] {
        assert_eq!(u(value).as_slice(), bytes, "{value}");
    }
    for (value, bytes) in [(2i64, &[2u8][..]), (-2, &[0x7e]), (127, &[0xff, 0]), (-127, &[0x81, 0x7f]), (128, &[0x80, 1]), (-128, &[0x80, 0x7f]), (129, &[0x81, 1]), (-129, &[0xff, 0x7e])] {
        assert_eq!(s(value).as_slice(), bytes, "{value}");
    }
}

#[test]
fn unsigned() {
    assert_eq!(u(0).as_slice(), [0]);
    assert_eq!(u(127).as_slice(), [0x7f]);
    assert_eq!(u(128).as_slice(), [0x80, 0x01]);
    assert_eq!(u(300).as_slice(), [0xac, 0x02]);
    assert_eq!(u(624_485).as_slice(), [0xe5, 0x8e, 0x26]);
    assert_eq!(u(u32::MAX.into()).as_slice(), [0xff, 0xff, 0xff, 0xff, 0x0f]);
    assert_eq!(u(u64::MAX).as_slice(), [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01]);
}

#[test]
fn signed() {
    assert_eq!(s(0).as_slice(), [0]);
    assert_eq!(s(-1).as_slice(), [0x7f]);
    assert_eq!(s(63).as_slice(), [0x3f]);
    assert_eq!(s(64).as_slice(), [0xc0, 0x00]);
    assert_eq!(s(-64).as_slice(), [0x40]);
    assert_eq!(s(-65).as_slice(), [0xbf, 0x7f]);
    assert_eq!(s(-123_456).as_slice(), [0xc0, 0xbb, 0x78]);
    assert_eq!(s(i32::MIN.into()).as_slice(), [0x80, 0x80, 0x80, 0x80, 0x78]);
    assert_eq!(s(i64::MIN).as_slice(), [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x7f]);
    assert_eq!(s(i64::MAX).as_slice(), [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x00]);
}

#[test]
fn both_signs_in_one_buffer() {
    let mut out = Vec::new_in(heap());
    write_i64_in(&mut out, -8);
    write_i64_in(&mut out, 63);
    write_i64_in(&mut out, 64);
    write_u64_in(&mut out, 300);
    assert_eq!(out.as_slice(), [0x78, 0x3f, 0xc0, 0x00, 0xac, 0x02]);
}

#[test]
fn lengths_are_what_is_written() {
    const LENGTHS: [usize; 6] = [
        len_u64(0), len_u64(u64::MAX), len_i64(-1), len_i64(0), len_i64(i64::MIN), len_i64(i64::MAX),
    ];
    assert_eq!(LENGTHS, [1, 10, 1, 1, 10, 10]);
    for value in UNSIGNED {
        assert_eq!(len_u64(value), u(value).len(), "{value:#x}");
        let (bytes, len) = encode_u64(value);
        assert_eq!(&bytes[..len], u(value).as_slice());
        let mut place = [0xaa; 11];
        assert_eq!(put_u64(&mut place, value), Ok(u(value).len()));
        assert_eq!(&place[..u(value).len()], u(value).as_slice());
        assert!(place[u(value).len()..].iter().all(|&byte| byte == 0xaa), "{value:#x}");
    }
    for value in SIGNED {
        assert_eq!(len_i64(value), s(value).len(), "{value}");
        let (bytes, len) = encode_i64(value);
        assert_eq!(&bytes[..len], s(value).as_slice());
        let mut place = [0xaa; 11];
        assert_eq!(put_i64(&mut place, value), Ok(s(value).len()));
        assert_eq!(&place[..s(value).len()], s(value).as_slice(), "{value}");
    }
}

/// A buffer too short is an error that writes nothing, never a panic.
#[test]
fn a_short_place_is_refused_untouched() {
    let mut place = [0xaa; 2];
    assert_eq!(put_u64(&mut place, 624_485), Err(LebError::PlaceTooSmall { need: 3, have: 2 }));
    assert_eq!(put_i64(&mut place, -123_456), Err(LebError::PlaceTooSmall { need: 3, have: 2 }));
    assert_eq!(place, [0xaa; 2]);
    assert_eq!(put_u64(&mut [], 0), Err(LebError::PlaceTooSmall { need: 1, have: 0 }));
}

#[test]
fn round_trips() {
    for value in UNSIGNED {
        let mut at = 0;
        assert_eq!(read_u64(&u(value), &mut at), Ok(value));
        assert_eq!(at, u(value).len());
        assert_eq!(read_u64_shortest(&u(value), &mut 0), Ok(value));
        assert_eq!(decode_u64(&u(value)), Ok((value, u(value).len())));
    }
    for value in SIGNED {
        let mut at = 0;
        assert_eq!(read_i64(&s(value), &mut at), Ok(value), "{value}");
        assert_eq!(at, s(value).len());
        assert_eq!(read_i64_shortest(&s(value), &mut 0), Ok(value));
        assert_eq!(decode_i64(&s(value)), Ok((value, s(value).len())));
    }
    for value in [0, 1, 127, 128, 300, 65_535, 1 << 20, u32::MAX] {
        assert_eq!(read_u32(&u(value.into()), &mut 0), Ok(value));
        assert_eq!(read_u32(&padded_u32(value), &mut 0), Ok(value));
    }
    for value in [0, 1, -1, 63, 64, -64, -65, 1 << 20, i32::MIN, i32::MAX] {
        assert_eq!(read_i32(&s(value.into()), &mut 0), Ok(value));
        assert_eq!(read_i32(&padded_i32(value), &mut 0), Ok(value));
    }
}

/// A longer spelling reads as its value, except through the shortest-form readers.
#[test]
fn shortest_form_reads_refuse_padding() {
    let mut at = 0;
    assert_eq!(read_u64(&[0x80, 0x00], &mut at), Ok(0));
    assert_eq!(at, 2);
    let mut at = 0;
    assert_eq!(read_u64_shortest(&[0x80, 0x00], &mut at), Err(LebError::NotShortest { len: 2, shortest: 1 }));
    assert_eq!(at, 0, "an error leaves the position");
    assert_eq!(
        read_u64_shortest(&padded_u32(5), &mut 0),
        Err(LebError::NotShortest { len: 5, shortest: 1 })
    );
    assert_eq!(read_i64_shortest(&[0xff, 0x7f], &mut 0), Err(LebError::NotShortest { len: 2, shortest: 1 }));
    assert_eq!(read_i64_shortest(&[0x80, 0x00], &mut 0), Err(LebError::NotShortest { len: 2, shortest: 1 }));
    assert_eq!(read_i64_shortest(&[0xc0, 0x00], &mut 0), Ok(64), "64 needs the second byte for its sign");
    assert_eq!(read_i64_shortest(&padded_i32(-1), &mut 0), Err(LebError::NotShortest { len: 5, shortest: 1 }));
}

#[test]
fn padded() {
    assert_eq!(padded_u32(0), [0x80, 0x80, 0x80, 0x80, 0x00]);
    assert_eq!(padded_u32(5), [0x85, 0x80, 0x80, 0x80, 0x00]);
    assert_eq!(padded_u32(624_485), [0xe5, 0x8e, 0xa6, 0x80, 0x00]);
    assert_eq!(padded_u32(u32::MAX), [0xff, 0xff, 0xff, 0xff, 0x0f]);
    assert_eq!(padded_i32(0), [0x80, 0x80, 0x80, 0x80, 0x00]);
    assert_eq!(padded_i32(-1), [0xff, 0xff, 0xff, 0xff, 0x7f]);
    assert_eq!(padded_i32(i32::MIN), [0x80, 0x80, 0x80, 0x80, 0x78]);
    assert_eq!(padded_i32(i32::MAX), [0xff, 0xff, 0xff, 0xff, 0x07]);
    assert_eq!(padded_i32(0x10_0000), [0x80, 0x80, 0xc0, 0x80, 0x00]);
    let mut place = [0; 3];
    assert_eq!(put_padded_u64(&mut place, 5), Ok(()));
    assert_eq!(place, [0x85, 0x80, 0x00]);
    assert_eq!(put_padded_u64(&mut place, 1 << 21), Err(LebError::Overflow));
    assert_eq!(place, [0x85, 0x80, 0x00], "nothing is written for a value that doesn't fit");
    assert_eq!(put_padded_i64(&mut place, -1), Ok(()));
    assert_eq!(place, [0xff, 0xff, 0x7f]);
    assert_eq!(put_padded_i64(&mut place, 1 << 20), Err(LebError::Overflow));
    assert_eq!(put_padded_i64(&mut [], 0), Err(LebError::Overflow));
    assert_eq!(put_padded_u64(&mut [0; 11], 0), Err(LebError::Overflow));
    let mut ten = [0; 10];
    assert_eq!(put_padded_u64(&mut ten, u64::MAX), Ok(()));
    assert_eq!(ten, u(u64::MAX).as_slice());
    assert_eq!(put_padded_i64(&mut ten, i64::MIN), Ok(()));
    assert_eq!(ten, s(i64::MIN).as_slice());
}

#[test]
fn refuses_what_does_not_fit() {
    let over = [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x02];
    assert_eq!(read_u64(&over, &mut 0), Err(LebError::Overflow));
    let long = [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00];
    assert_eq!(read_u64(&long, &mut 0), Err(LebError::Overflow));
    assert_eq!(read_i64(&long, &mut 0), Err(LebError::Overflow));
    assert_eq!(skip(&long, &mut 0), Err(LebError::Overflow));
    let signed_over = [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01];
    assert_eq!(read_i64(&signed_over, &mut 0), Err(LebError::Overflow));
    assert_eq!(read_u32(&[0xff, 0xff, 0xff, 0xff, 0x1f], &mut 0), Err(LebError::Overflow));
    assert_eq!(read_u32(&[0x80, 0x80, 0x80, 0x80, 0x80, 0x00], &mut 0), Err(LebError::Overflow));
    assert_eq!(read_i32(&[0xff, 0xff, 0xff, 0xff, 0x0f], &mut 0), Err(LebError::Overflow));
    assert_eq!(read_i32(&[0x80, 0x80, 0x80, 0x80, 0x70], &mut 0), Err(LebError::Overflow));
    let cuts: [&[u8]; 5] = [&[], &[0x80], &[0xff; 7], &[0xff; 8], &[0xff; 9]];
    for cut in cuts {
        let mut at = 0;
        assert_eq!(read_u64(cut, &mut at), Err(LebError::Truncated), "{cut:?}");
        assert_eq!(read_i64(cut, &mut at), Err(LebError::Truncated), "{cut:?}");
        assert_eq!(read_u64_shortest(cut, &mut at), Err(LebError::Truncated), "{cut:?}");
        assert_eq!(skip(cut, &mut at), Err(LebError::Truncated), "{cut:?}");
        assert_eq!(at, 0, "an error leaves the position");
    }
    assert_eq!(read_u64(&[0], &mut 2), Err(LebError::Truncated));
}

#[test]
fn fifth_continuation_is_overflow_even_at_eof() {
    let bytes = [0, 0x80, 0x80, 0x80, 0x80, 0x80, 0, 0, 0];
    for end in 1..=bytes.len() {
        let mut at = 1;
        let error = if end <= PADDED { LebError::Truncated } else { LebError::Overflow };
        assert_eq!(read_u32(&bytes[..end], &mut at), Err(error));
        assert_eq!(at, 1);
        assert_eq!(read_i32(&bytes[..end], &mut at), Err(error));
        assert_eq!(at, 1);
    }
}

#[test]
fn shortest_32_checks_width_before_canonicality() {
    let mut at = 1;
    let redundant = LebError::NotShortest { len: 2, shortest: 1 };
    assert_eq!(read_u32_shortest(&[0, 0x80, 0], &mut at), Err(redundant));
    assert_eq!(read_i32_shortest(&[0, 0xff, 0x7f], &mut at), Err(redundant));
    assert_eq!(read_i32_shortest(&[0, 0x80], &mut at), Err(LebError::Truncated));
    assert_eq!(read_u32_shortest(&[0x80; 6], &mut at), Err(LebError::Overflow));
    assert_eq!(read_i32_shortest(&[0x80; 6], &mut at), Err(LebError::Overflow));
    assert_eq!(at, 1);
    assert_eq!(read_i32_shortest(&[0, 0xbf, 0x7f], &mut at), Ok(-65));
    assert_eq!(at, 3);
    assert_eq!(read_u32_shortest(&padded_u32(u32::MAX), &mut 0), Ok(u32::MAX));
    assert_eq!(read_i32_shortest(&padded_i32(i32::MIN), &mut 0), Ok(i32::MIN));
    assert_eq!(read_i32_shortest(&padded_i32(i32::MAX), &mut 0), Ok(i32::MAX));
}

#[test]
fn every_fifth_byte_on_short_and_word_paths() {
    for last in 0..=u8::MAX {
        let short = [0x80, 0x80, 0x80, 0x80, last];
        let word = [0x80, 0x80, 0x80, 0x80, last, 0, 0, 0];
        for bytes in [short.as_slice(), word.as_slice()] {
            let mut at = 0;
            let unsigned = read_u32(bytes, &mut at);
            if last <= 0x0f {
                assert_eq!(unsigned, Ok(u32::from(last) << 28));
                assert_eq!(at, PADDED);
            } else {
                assert_eq!(unsigned, Err(LebError::Overflow));
                assert_eq!(at, 0);
            }
            let mut at = 0;
            let signed = read_i32(bytes, &mut at);
            if matches!(last, 0..=7 | 0x78..=0x7f) {
                assert_eq!(signed, Ok(i32::from(last) << 28));
                assert_eq!(at, PADDED);
            } else {
                assert_eq!(signed, Err(LebError::Overflow));
                assert_eq!(at, 0);
            }
        }
    }
}

#[test]
fn padded_widths_and_extreme_cursors() {
    let mut at = usize::MAX;
    let mut bytes = [0x80; 4096];
    assert_eq!(read_i64_shortest(&bytes, &mut at), Err(LebError::Truncated));
    assert_eq!(read_u32_shortest(&bytes, &mut at), Err(LebError::Truncated));
    assert_eq!(at, usize::MAX);
    assert_eq!(read_i64(&bytes, &mut 0), Err(LebError::Overflow));
    assert_eq!(read_u64(&bytes, &mut 0), Err(LebError::Overflow));
    assert_eq!(put_padded_i64(&mut bytes, -1), Err(LebError::Overflow));
    assert_eq!(put_padded_u64(&mut bytes, 0), Err(LebError::Overflow));
    assert!(bytes.iter().all(|&b| b == 0x80));
    for len in 2..=MAX_LEN {
        let mut at = 0;
        let error = LebError::NotShortest { len, shortest: 1 };
        assert_eq!(put_padded_i64(&mut bytes[..len], -1), Ok(()));
        assert_eq!(decode_i64(&bytes), Ok((-1, len)));
        assert_eq!(read_i64_shortest(&bytes, &mut at), Err(error));
        assert_eq!(put_padded_u64(&mut bytes[..len], 0), Ok(()));
        assert_eq!(decode_u64(&bytes), Ok((0, len)));
        assert_eq!(read_u64_shortest(&bytes, &mut at), Err(error));
        assert_eq!(at, 0);
    }
}

#[test]
fn skip_accepts_exactly_the_signed_or_unsigned_tenth_bytes() {
    let mut bytes = [0x80; MAX_LEN + 1];
    for last in 0..=u8::MAX {
        bytes[MAX_LEN] = last;
        let mut unsigned_at = 1;
        let unsigned = read_u64(&bytes, &mut unsigned_at);
        if last <= 1 {
            assert_eq!(unsigned, Ok(u64::from(last) << 63));
            assert_eq!(unsigned_at, bytes.len());
        } else {
            assert_eq!(unsigned, Err(LebError::Overflow));
            assert_eq!(unsigned_at, 1);
        }
        let mut signed_at = 1;
        let signed = read_i64(&bytes, &mut signed_at);
        if last == 0 || last == 0x7f {
            assert_eq!(signed, Ok(if last == 0 { 0 } else { i64::MIN }));
            assert_eq!(signed_at, bytes.len());
        } else {
            assert_eq!(signed, Err(LebError::Overflow));
            assert_eq!(signed_at, 1);
        }
        let mut at = 1;
        if last == 0 || last == 1 || last == 0x7f {
            assert_eq!(skip(&bytes, &mut at), Ok(()));
            assert_eq!(at, bytes.len());
        } else {
            assert_eq!(skip(&bytes, &mut at), Err(LebError::Overflow));
            assert_eq!(at, 1);
        }
    }
}

#[test]
fn reads_from_a_position() {
    let mut bytes = Vec::new_in(heap());
    bytes.push(0xaa);
    write_u64_in(&mut bytes, 624_485);
    write_i64_in(&mut bytes, -123_456);
    write_u64_in(&mut bytes, u64::MAX);
    bytes.push(7);
    let bytes = bytes.as_slice();
    let mut at = 1;
    assert_eq!(read_u64(bytes, &mut at), Ok(624_485));
    assert_eq!(read_i64(bytes, &mut at), Ok(-123_456));
    let before = at;
    assert_eq!(skip(bytes, &mut at), Ok(()));
    assert_eq!(at - before, 10);
    assert_eq!(read_u64(bytes, &mut at), Ok(7));
    assert_eq!(at, bytes.len());
}

#[test]
fn reads_and_writes_into_room_allocate_nothing() {
    let mut out = Vec::with_capacity_in(64, heap());
    let mut place = [0; 10];
    let bytes = [0xe5, 0x8e, 0x26, 0xc0, 0xbb, 0x78, 0x80, 0x80, 0x80, 0x80, 0x00, 0, 0];
    let read = blaze_alloc_count::assert_at_most(0, "LEB128 reads and writes into room", || {
        write_u64_in(&mut out, 624_485);
        write_i64_in(&mut out, -123_456);
        write_u64_in(&mut out, u64::MAX);
        let mut at = 0;
        let read = (
            read_u64(&bytes, &mut at),
            read_i64(&bytes, &mut at),
            read_u32(&bytes, &mut at),
            skip(&bytes, &mut at),
        );
        (read, padded_u32(5), padded_i32(-1), put_u64(&mut place, u64::MAX))
    });
    assert_eq!(
        read,
        ((Ok(624_485), Ok(-123_456), Ok(0), Ok(())), padded_u32(5), padded_i32(-1), Ok(10))
    );
    assert_eq!(out.as_slice()[..6], [0xe5, 0x8e, 0x26, 0xc0, 0xbb, 0x78]);
}

#[test]
fn an_exactly_sized_vector_never_grows() {
    for value in UNSIGNED {
        let mut out = Vec::with_capacity_in(len_u64(value), heap());
        let capacity = out.capacity();
        write_u64_in(&mut out, value);
        assert_eq!((out.capacity(), out.len()), (capacity, len_u64(value)), "{value:#x}");
    }
    for value in SIGNED {
        let mut out = Vec::with_capacity_in(len_i64(value), heap());
        let capacity = out.capacity();
        write_i64_in(&mut out, value);
        assert_eq!((out.capacity(), out.len()), (capacity, len_i64(value)), "{value}");
    }
}

/// A value of every length: `bits` random bits, so short encodings are drawn as often as long.
fn sized(tape: &Tape) -> u64 {
    let bits: u32 = tape.int_in(0..=64, "bits");
    let value: u64 = tape.int("value");
    match bits {
        64 => value,
        bits => value & ((1 << bits) - 1),
    }
}

#[test]
fn writes_match_the_reference() {
    blaze_sim::check(Config::DEFAULT, |tape| {
        let value = sized(tape);
        let sign = tape.bool("sign");
        let lead: usize = tape.int_in(0..=11, "lead");
        let signed = i64::from_ne_bytes((if sign { !value } else { value }).to_ne_bytes());
        let mut ours = Vec::new_in(heap());
        ours.resize(lead, 0xaa);
        let mut theirs = Vec::from_elem_in(0xaa, lead, heap());
        write_u64_in(&mut ours, value);
        reference::uleb(&mut theirs, value);
        assert_eq!(ours.as_slice(), theirs.as_slice());
        assert_eq!(len_u64(value), ours.len() - lead);
        write_i64_in(&mut ours, signed);
        reference::sleb(&mut theirs, signed);
        assert_eq!(ours.as_slice(), theirs.as_slice());
        assert_eq!(len_i64(signed), ours.len() - lead - len_u64(value));
        let mut place = [0; MAX_LEN];
        let len = put_i64(&mut place, signed).unwrap();
        assert_eq!(&place[..len], &theirs[lead + len_u64(value)..]);
    });
}

#[test]
fn reads_match_the_reference() {
    blaze_sim::check(Config::DEFAULT, |tape| {
        let bytes = tape.bytes(0..=23, "bytes");
        let at: usize = tape.int_in(0..=3, "at");
        let reads = |read: &dyn Fn(&mut usize) -> Option<i128>| {
            let mut at = at;
            (read(&mut at), at)
        };
        let ours = reads(&|at| read_u64(&bytes, at).ok().map(i128::from));
        let theirs = reads(&|at| reference::read_uleb(&bytes, at).map(i128::from));
        assert_eq!(ours, theirs);
        let ours = reads(&|at| read_i64(&bytes, at).ok().map(i128::from));
        let theirs = reads(&|at| reference::read_sleb(&bytes, at).map(i128::from));
        assert_eq!(ours, theirs);
        let ours = reads(&|at| read_u32(&bytes, at).ok().map(i128::from));
        let theirs = reads(&|at| reference::read_unsigned(&bytes, at, 32).map(i128::from));
        assert_eq!(ours, theirs);
        let ours = reads(&|at| read_i32(&bytes, at).ok().map(i128::from));
        let theirs = reads(&|at| reference::read_signed(&bytes, at, 32).map(i128::from));
        assert_eq!(ours, theirs);
        let ours = reads(&|at| skip(&bytes, at).ok().map(|()| 0));
        let theirs = reads(&|at| reference::skip(&bytes, at).map(|()| 0));
        assert_eq!(ours, theirs);
        // The shortest-form read is the plain read on exactly the bytes the writer would write.
        let mut plain_at = at;
        if let Ok(value) = read_u64(&bytes, &mut plain_at) {
            let minimal = plain_at - at == len_u64(value);
            assert_eq!(read_u64_shortest(&bytes, &mut { at }).is_ok(), minimal);
        }
    });
}

#[test]
fn written_values_read_back() {
    blaze_sim::check(Config::DEFAULT, |tape| {
        let value = sized(tape);
        let sign = tape.bool("sign");
        let tail = tape.bytes(0..=9, "tail");
        let signed = i64::from_ne_bytes((if sign { !value } else { value }).to_ne_bytes());
        let mut bytes = Vec::new_in(heap());
        write_u64_in(&mut bytes, value);
        write_i64_in(&mut bytes, signed);
        bytes.extend_from_slice(&tail);
        let bytes = bytes.as_slice();
        let mut at = 0;
        assert_eq!(read_u64_shortest(bytes, &mut at), Ok(value));
        assert_eq!(read_i64_shortest(bytes, &mut at), Ok(signed));
        assert_eq!(at, bytes.len() - tail.len());
    });
}

#[test]
fn padded_matches_the_reference() {
    blaze_sim::check(Config::DEFAULT, |tape| {
        let value: i32 = tape.int("value");
        let len: usize = tape.int_in(1..=MAX_LEN, "len");
        let wide: i64 = tape.int("wide");
        let unsigned = u32::from_ne_bytes(value.to_ne_bytes());
        assert_eq!(padded_u32(unsigned), reference::padded(i64::from(unsigned), false));
        assert_eq!(padded_i32(value), reference::padded(value.into(), true));
        let (mut ours, mut theirs) = ([0; MAX_LEN], [0; MAX_LEN]);
        let fits = len_i64(wide) <= len;
        assert_eq!(put_padded_i64(&mut ours[..len], wide).is_ok(), fits);
        if fits {
            reference::put_padded(&mut theirs[..len], wide);
            assert_eq!(ours, theirs);
            assert_eq!(read_i64(&ours[..len], &mut 0), Ok(wide));
        }
        let wide = u64::from_ne_bytes(wide.to_ne_bytes());
        let fits = len_u64(wide) <= len;
        assert_eq!(put_padded_u64(&mut ours[..len], wide).is_ok(), fits);
        if fits {
            assert_eq!(read_u64(&ours[..len], &mut 0), Ok(wide));
        }
    });
}
