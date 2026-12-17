use blaze_sim::{Config, Tape};

use super::{Error, LebError, Put, Reader, Wanted};
use crate::{must_err, must_ok};

/// The copies this module replaced, kept as the spec: `blaze-history`'s `Bytes` (fixed-width
/// fields) and `blaze-usercode`'s test-wire `Cursor` (with `u32`-length-prefixed bytes and
/// text), as they were.
mod reference {
    use crate::must_ok;

    pub struct Bytes<'a> {
        pub bytes: &'a [u8],
        pub at: usize,
    }

    impl<'a> Bytes<'a> {
        pub fn take(&mut self, len: usize) -> Option<&'a [u8]> {
            let it = self.at.checked_add(len).and_then(|end| self.bytes.get(self.at..end))?;
            self.at += len;
            Some(it)
        }

        pub fn u64(&mut self) -> Option<u64> {
            Some(u64::from_le_bytes(must_ok(self.take(8)?.try_into(), "8 bytes")))
        }

        pub fn u32(&mut self) -> Option<u32> {
            Some(u32::from_le_bytes(must_ok(self.take(4)?.try_into(), "4 bytes")))
        }
    }

    pub struct Cursor<'a> {
        pub bytes: &'a [u8],
        pub at: usize,
    }

    impl<'a> Cursor<'a> {
        pub fn take(&mut self, len: usize) -> Option<&'a [u8]> {
            if self.bytes.len() - self.at < len {
                return None;
            }
            let taken = &self.bytes[self.at..self.at + len];
            self.at += len;
            Some(taken)
        }

        pub fn u8(&mut self) -> Option<u8> {
            Some(self.take(1)?[0])
        }

        pub fn u16(&mut self) -> Option<u16> {
            let b = self.take(2)?;
            Some(u16::from_le_bytes([b[0], b[1]]))
        }

        pub fn bytes(&mut self) -> Option<&'a [u8]> {
            let len = u32::from_le_bytes(must_ok(self.take(4)?.try_into(), "4 bytes"));
            let Ok(len) = usize::try_from(len) else { return None };
            self.take(len)
        }

        pub fn string(&mut self) -> Option<&'a str> {
            std::str::from_utf8(self.bytes()?).ok()
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum Op {
    Take(usize),
    U8,
    U16,
    U32,
    U64,
    Bytes,
    Str,
}

#[derive(PartialEq, Eq, Debug)]
enum Value<'a> {
    Slice(&'a [u8]),
    Int(u64),
    Text(&'a str),
}

fn op(tape: &Tape) -> Op {
    match tape.int_in(0..=6u8, "op") {
        0 => Op::Take(tape.int_in(0..=11, "len")),
        1 => Op::U8,
        2 => Op::U16,
        3 => Op::U32,
        4 => Op::U64,
        5 => Op::Bytes,
        _ => Op::Str,
    }
}

/// `op` by the copy that had it, from `*at`, moving `*at` as that copy did.
fn by_reference<'a>(bytes: &'a [u8], at: &mut usize, op: Op) -> Option<Value<'a>> {
    let mut history = reference::Bytes { bytes, at: *at };
    let mut wire = reference::Cursor { bytes, at: *at };
    let (value, moved) = match op {
        Op::Take(len) => (history.take(len).map(Value::Slice), history.at),
        Op::U32 => (history.u32().map(|it| Value::Int(it.into())), history.at),
        Op::U64 => (history.u64().map(Value::Int), history.at),
        Op::U8 => (wire.u8().map(|it| Value::Int(it.into())), wire.at),
        Op::U16 => (wire.u16().map(|it| Value::Int(it.into())), wire.at),
        Op::Bytes => (wire.bytes().map(Value::Slice), wire.at),
        Op::Str => (wire.string().map(Value::Text), wire.at),
    };
    *at = moved;
    value
}

type Leb<T> = fn(&[u8], &mut usize) -> Result<T, LebError>;

/// [`Reader`]'s LEB128 read against blaze-leb128's, from the start of `bytes`.
fn same_leb<T: PartialEq + std::fmt::Debug>(
    bytes: &[u8],
    theirs: Leb<T>,
    ours: impl Fn(&mut Reader<'_>) -> Result<T, Error>,
) {
    let mut at = 0;
    let mut reader = Reader::new(bytes);
    match (theirs(bytes, &mut at), ours(&mut reader)) {
        (Ok(theirs), Ok(ours)) => {
            assert_eq!(theirs, ours);
            assert_eq!(reader.at(), at);
        }
        (Err(theirs), Err(ours)) => {
            assert_eq!(ours, Error { at: 0, wanted: Wanted::Leb(theirs) });
            assert_eq!(reader.at(), 0);
        }
        (theirs, ours) => panic!("leb {:?}, reader {:?}", theirs, ours),
    }
}

fn by_reader<'a>(reader: &mut Reader<'a>, op: Op) -> Result<Value<'a>, Error> {
    Ok(match op {
        Op::Take(len) => Value::Slice(reader.take(len)?),
        Op::U8 => Value::Int(reader.u8()?.into()),
        Op::U16 => Value::Int(reader.u16()?.into()),
        Op::U32 => Value::Int(reader.u32()?.into()),
        Op::U64 => Value::Int(reader.u64()?),
        Op::Bytes => Value::Slice(reader.bytes_u32()?),
        Op::Str => Value::Text(reader.str_u32()?),
    })
}

#[test]
fn reads_what_the_copies_read() {
    blaze_sim::check(Config::DEFAULT, |tape| {
        let bytes: Vec<u8> = tape.bytes(0..=63, "bytes");
        let ops = tape.vec(0..=23, "ops", op);
        let mut at = 0;
        let mut reader = Reader::new(&bytes);
        for op in ops {
            let before = reader.at();
            let ours = by_reader(&mut reader, op);
            let theirs = by_reference(&bytes, &mut at, op);
            match (ours, theirs) {
                (Ok(ours), Some(theirs)) => {
                    assert_eq!(ours, theirs);
                    assert_eq!(reader.at(), at);
                }
                (Err(error), None) => {
                    assert_eq!(reader.at(), before, "a failed read moves nothing");
                    assert!(error.at >= before && error.at <= bytes.len());
                    break;
                }
                (ours, theirs) => panic!("{:?}: ours {:?}, theirs {:?}", op, ours, theirs),
            }
        }
    });
}

#[test]
fn reads_back_what_put_wrote() {
    blaze_sim::check(Config::DEFAULT, |tape| {
        let (a, b, c, d, e): (u8, u16, u32, u64, u128) =
            (tape.int("a"), tape.int("b"), tape.int("c"), tape.int("d"), tape.u128("e"));
        let (f, g, h, i): (i8, i16, i32, i64) =
            (tape.int("f"), tape.int("g"), tape.int("h"), tape.int("i"));
        let (uleb, sleb): (u64, i64) = (tape.int("uleb"), tape.int("sleb"));
        let raw: Vec<u8> = tape.bytes(0..=19, "raw");
        let text = tape.text_from("abcdefghijklmnopqrstuvwxyzé", 0..=12, "text");
        let cstr: Vec<u8> = tape.vec(0..=11, "cstr", |tape| tape.int_in(1..=u8::MAX, "byte"));
        let mut out = Vec::new();
        out.put_u8(a);
        out.put_u16(b);
        out.put_u32(c);
        out.put_u64(d);
        out.put_u128(e);
        out.put_i8(f);
        out.put_i16(g);
        out.put_i32(h);
        out.put_i64(i);
        out.put_uleb(uleb);
        out.put_sleb(sleb);
        out.put_bytes_u32(&raw);
        out.put_bytes_u64(&raw);
        out.put_bytes_uleb(&raw);
        out.put_bytes_u32(text.as_bytes());
        out.put_bytes_u64(text.as_bytes());
        out.put_bytes_uleb(text.as_bytes());
        out.put_cstr(&cstr);
        out.put_bytes(&raw);

        let mut read = Reader::new(&out);
        assert_eq!(must_ok(read.u8(), "read u8"), a);
        assert_eq!(must_ok(read.u16(), "read u16"), b);
        assert_eq!(must_ok(read.u32(), "read u32"), c);
        assert_eq!(must_ok(read.u64(), "read u64"), d);
        assert_eq!(must_ok(read.u128(), "read u128"), e);
        assert_eq!(must_ok(read.i8(), "read i8"), f);
        assert_eq!(must_ok(read.i16(), "read i16"), g);
        assert_eq!(must_ok(read.i32(), "read i32"), h);
        assert_eq!(must_ok(read.i64(), "read i64"), i);
        assert_eq!(must_ok(read.uleb(), "read uleb"), uleb);
        assert_eq!(must_ok(read.sleb(), "read sleb"), sleb);
        assert_eq!(must_ok(read.bytes_u32(), "read bytes_u32"), &raw[..]);
        assert_eq!(must_ok(read.bytes_u64(), "read bytes_u64"), &raw[..]);
        assert_eq!(must_ok(read.bytes_uleb(), "read bytes_uleb"), &raw[..]);
        assert_eq!(must_ok(read.str_u32(), "read str_u32"), &text[..]);
        assert_eq!(must_ok(read.str_u64(), "read str_u64"), &text[..]);
        assert_eq!(must_ok(read.str_uleb(), "read str_uleb"), &text[..]);
        assert_eq!(must_ok(read.cstr(), "read cstr"), &cstr[..]);
        assert_eq!(must_ok(read.take(raw.len()), "read take"), &raw[..]);
        assert!(read.is_done());
        assert_eq!(read.finish(), Ok(()));
    });
}

#[test]
fn lebs_read_as_leb_reads_them() {
    blaze_sim::check(Config::DEFAULT, |tape| {
        let bytes: Vec<u8> = tape.bytes(0..=15, "bytes");
        same_leb(&bytes, blaze_leb128::read_u64, |read: &mut Reader<'_>| read.uleb());
        same_leb(&bytes, blaze_leb128::read_i64, |read: &mut Reader<'_>| read.sleb());
        same_leb(&bytes, blaze_leb128::read_u32, |read: &mut Reader<'_>| read.uleb32());
        same_leb(&bytes, blaze_leb128::read_i32, |read: &mut Reader<'_>| read.sleb32());
        same_leb(&bytes, blaze_leb128::skip, |read: &mut Reader<'_>| read.skip_leb());
    });
}

#[test]
fn integers_are_little_endian() {
    let bytes: Vec<u8> = (1..=16).collect();
    let mut read = Reader::new(&bytes);
    assert_eq!(read.u8(), Ok(0x01));
    assert_eq!(read.u16(), Ok(0x0302));
    assert_eq!(read.u32(), Ok(0x0706_0504));
    assert_eq!(read.u64(), Ok(0x0f0e_0d0c_0b0a_0908));
    assert_eq!(read.at(), 15);
    assert_eq!(read.left(), 1);
    assert_eq!(read.remaining(), &[16]);
    let mut read = Reader::new(&bytes);
    assert_eq!(read.u128(), Ok(u128::from_le_bytes(must_ok(bytes[..].try_into(), "16 bytes"))));
    let mut read = Reader::new(&[0xff, 0xfe, 0xff, 0xfd, 0xff, 0xff, 0xff]);
    assert_eq!(read.i8(), Ok(-1));
    assert_eq!(read.i16(), Ok(-2));
    assert_eq!(read.i32(), Ok(-3));
}

#[test]
fn a_short_read_names_where_and_what_and_moves_nothing() {
    let mut read = Reader::new(&[1, 2, 3, 4, 5, 6]);
    must_ok(read.skip(3), "read skip");
    assert_eq!(read.u32(), Err(Error { at: 3, wanted: Wanted::Bytes { len: 4, left: 3 } }));
    assert_eq!(read.take(7), Err(Error { at: 3, wanted: Wanted::Bytes { len: 7, left: 3 } }));
    assert_eq!(
        read.take(usize::MAX),
        Err(Error { at: 3, wanted: Wanted::Bytes { len: usize::MAX, left: 3 } })
    );
    assert_eq!(read.at(), 3);
    assert_eq!(read.array::<3>(), Ok(&[4, 5, 6]));
    assert_eq!(read.u8(), Err(Error { at: 6, wanted: Wanted::Bytes { len: 1, left: 0 } }));
    assert_eq!(must_err(read.u64(), "reject u64").to_string(), "at byte 6: 8 bytes wanted, 0 left");
    assert_eq!(must_err(read.u16(), "reject u16").to_string(), "at byte 6: 2 bytes wanted, 0 left");
    assert_eq!(must_err(read.u16(), "reject u16").as_str(), "bytes that end early");
}

#[test]
fn a_prefix_past_the_end_is_refused_and_unread() {
    let mut read = Reader::new(&[7, 3, 1]);
    assert_eq!(read.uleb(), Ok(7));
    assert_eq!(read.bytes_uleb(), Err(Error { at: 2, wanted: Wanted::Bytes { len: 3, left: 1 } }));
    assert_eq!(read.at(), 1);
    assert_eq!(read.remaining(), &[3, 1]);
    let mut out = Vec::new();
    out.put_u32(10);
    out.put_bytes(b"abc");
    let mut read = Reader::new(&out);
    assert_eq!(read.bytes_u32(), Err(Error { at: 4, wanted: Wanted::Bytes { len: 10, left: 3 } }));
    assert_eq!(read.at(), 0, "back before the length");
    let mut out = Vec::new();
    out.put_u64(u64::MAX);
    let mut read = Reader::new(&out);
    assert!(matches!(
        read.bytes_u64(),
        Err(Error { at: 8, wanted: Wanted::Bytes { left: 0, .. } })
    ));
    assert_eq!(read.at(), 0);
    let mut out = Vec::new();
    out.put_bytes_u32(&[0xff, 0xfe]);
    let mut read = Reader::new(&out);
    assert_eq!(read.str_u32(), Err(Error { at: 6, wanted: Wanted::Utf8 { len: 2 } }));
    assert_eq!(read.at(), 0);
    assert_eq!(read.bytes_u32(), Ok(&[0xff, 0xfe][..]));
}

#[test]
fn a_count_is_checked_against_the_bytes_left() {
    let mut out = Vec::new();
    out.put_u32(3);
    out.put_bytes(&[0; 12]);
    assert_eq!(Reader::new(&out).count_u32(4), Ok(3));
    assert_eq!(Reader::new(&out).count_u32(0), Ok(3), "each is at least a byte");
    let mut read = Reader::new(&out);
    assert_eq!(
        read.count_u32(5),
        Err(Error { at: 4, wanted: Wanted::Count { count: 3, left: 12 } })
    );
    assert_eq!(read.at(), 0);
    let mut out = Vec::new();
    out.put_u64(u64::MAX / 2);
    out.put_bytes(&[0; 8]);
    assert!(matches!(
        Reader::new(&out).count_u64(4),
        Err(Error { wanted: Wanted::Count { .. }, .. })
    ));
    let mut out = Vec::new();
    out.put_uleb(2);
    out.put_bytes(&[7, 7]);
    let mut read = Reader::new(&out);
    assert_eq!(read.count_uleb(1), Ok(2));
    assert_eq!(read.take(2), Ok(&[7, 7][..]));
    assert_eq!(read.finish(), Ok(()));
}

#[test]
fn c_strings_end_at_their_nul() {
    let mut read = Reader::new(b"zR\0\0abc");
    assert_eq!(read.cstr(), Ok(&b"zR"[..]));
    assert_eq!(read.cstr(), Ok(&b""[..]));
    assert_eq!(read.at(), 4);
    assert_eq!(read.cstr(), Err(Error { at: 4, wanted: Wanted::Nul { left: 3 } }));
    assert_eq!(read.at(), 4);
}

#[test]
fn seeking_and_the_end() {
    let bytes = [1, 2, 3, 4];
    let mut read = must_ok(Reader::starting_at(&bytes, 2), "start at byte two");
    assert_eq!(read.u8(), Ok(3));
    assert_eq!(read.finish(), Err(Error { at: 3, wanted: Wanted::End { left: 1 } }));
    assert_eq!(must_err(read.finish(), "reject finish").to_string(), "at byte 3: 1 bytes past the end");
    must_ok(read.seek(0), "read seek");
    assert_eq!(read.u16(), Ok(0x0201));
    assert_eq!(read.bytes(), &bytes);
    assert_eq!(read.take_rest(), &[3, 4]);
    assert!(read.is_done());
    assert_eq!(read.at(), 4);
    must_ok(read.seek(4), "read seek");
    assert_eq!(read.seek(5), Err(Error { at: 4, wanted: Wanted::Bytes { len: 1, left: 0 } }));
    assert!(Reader::starting_at(&bytes, 9).is_err());
}

#[test]
fn a_bad_leb_names_its_byte() {
    let mut read = Reader::new(&[0, 0x80, 0x80]);
    must_ok(read.u8(), "read u8");
    assert_eq!(read.uleb(), Err(Error { at: 1, wanted: Wanted::Leb(LebError::Truncated) }));
    assert_eq!(read.at(), 1);
    let mut read = Reader::new(&[0xff; 11]);
    assert_eq!(read.uleb(), Err(Error { at: 0, wanted: Wanted::Leb(LebError::Overflow) }));
    assert_eq!(must_err(read.uleb(), "reject uleb").as_str(), "a LEB128 past the bits of its type");
}

/// `blaze-link`'s Mach-O dylib reader's `uleb_limits`: the largest value reads back, and a 10th
/// byte past bit 63 is refused.
#[test]
fn uleb_limits() {
    let mut max = Vec::new();
    max.put_uleb(u64::MAX);
    let mut read = Reader::new(&max);
    assert_eq!(read.uleb(), Ok(u64::MAX));
    assert!(read.is_done());
    let over = [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x02];
    assert_eq!(
        Reader::new(&over).uleb(),
        Err(Error { at: 0, wanted: Wanted::Leb(LebError::Overflow) })
    );
}

#[test]
fn patches_write_over_what_was_written() {
    let mut out = Vec::new();
    out.put_u32(0);
    out.put_u64(0);
    out.patch_u32(0, 0xdead_beef);
    out.patch_u64(4, 7);
    let mut read = Reader::new(&out);
    assert_eq!(read.u32(), Ok(0xdead_beef));
    assert_eq!(read.u64(), Ok(7));
}

/// `blaze-link`'s three `align`s (Mach-O, ELF, PE writers), which this replaced.
#[test]
fn padding_reaches_the_next_multiple() {
    let mut out = vec![1u8; 5];
    out.pad_to(8);
    assert_eq!(out, [1, 1, 1, 1, 1, 0, 0, 0]);
    out.pad_to(8);
    assert_eq!(out.len(), 8, "already a multiple: nothing added");
    out.pad_to(1);
    assert_eq!(out.len(), 8);
    let mut empty = Vec::<u8>::new();
    empty.pad_to(16);
    assert!(empty.is_empty());
}

#[test]
#[should_panic(expected = "a C string holding a NUL")]
fn a_c_string_with_a_nul_is_refused() {
    Vec::<u8>::new().put_cstr(b"a\0b");
}

#[test]
fn reads_and_writes_into_room_allocate_nothing() {
    let mut out = Vec::with_capacity(256);
    let bytes = blaze_alloc_count::assert_at_most(0, "cursor writes into room", || {
        out.put_u8(1);
        out.put_u16(2);
        out.put_u32(3);
        out.put_u64(4);
        out.put_uleb(300);
        out.put_sleb(-300);
        out.put_bytes_u32(b"name");
        out.put_cstr(b"zR");
        out.patch_u32(1, 9);
        out.len()
    });
    assert_eq!(bytes, out.len());
    blaze_alloc_count::assert_at_most(0, "cursor reads", || {
        let mut read = Reader::new(&out);
        assert_eq!(read.u8(), Ok(1));
        must_ok(read.u16(), "read u16");
        must_ok(read.u32(), "read u32");
        assert_eq!(read.u64(), Ok(4));
        assert_eq!(read.uleb(), Ok(300));
        assert_eq!(read.sleb(), Ok(-300));
        assert_eq!(read.str_u32(), Ok("name"));
        assert_eq!(read.cstr(), Ok(&b"zR"[..]));
        assert!(read.u64().is_err());
        assert!(read.finish().is_ok());
    });
}

/// One call of [`Put`], drawn from a tape: every method, the patches at an offset taken modulo
/// what is written when they run (skipped while fewer than their width is written).
#[derive(Clone, Debug)]
enum Write {
    U8(u8),
    U16(u16),
    U32(u32),
    U64(u64),
    U128(u128),
    I8(i8),
    I16(i16),
    I32(i32),
    I64(i64),
    Uleb(u64),
    Sleb(i64),
    Bytes(Vec<u8>),
    BytesU32(Vec<u8>),
    BytesU64(Vec<u8>),
    BytesUleb(Vec<u8>),
    Cstr(Vec<u8>),
    Pad(usize),
    PatchU32(usize, u32),
    PatchU64(usize, u64),
}

fn write(tape: &Tape) -> Write {
    match tape.int_in(0..=18u8, "write") {
        0 => Write::U8(tape.int("u8")),
        1 => Write::U16(tape.int("u16")),
        2 => Write::U32(tape.int("u32")),
        3 => Write::U64(tape.int("u64")),
        4 => Write::U128(tape.u128("u128")),
        5 => Write::I8(tape.int("i8")),
        6 => Write::I16(tape.int("i16")),
        7 => Write::I32(tape.int("i32")),
        8 => Write::I64(tape.int("i64")),
        9 => Write::Uleb(tape.int("uleb")),
        10 => Write::Sleb(tape.int("sleb")),
        11 => Write::Bytes(tape.bytes(0..=19, "bytes")),
        12 => Write::BytesU32(tape.bytes(0..=19, "bytes_u32")),
        13 => Write::BytesU64(tape.bytes(0..=19, "bytes_u64")),
        14 => Write::BytesUleb(tape.bytes(0..=19, "bytes_uleb")),
        15 => Write::Cstr(tape.vec(0..=11, "cstr", |tape| tape.int_in(1..=u8::MAX, "byte"))),
        16 => Write::Pad(tape.int_in(1..=16, "pad")),
        17 => Write::PatchU32(tape.int_in(0..=63, "at"), tape.int("u32")),
        _ => Write::PatchU64(tape.int_in(0..=63, "at"), tape.int("u64")),
    }
}

/// `write` into `out`, which holds `written` bytes (what the patches' offsets are taken modulo).
fn put_one(out: &mut impl Put, write: &Write, written: usize) {
    match write {
        Write::U8(value) => out.put_u8(*value),
        Write::U16(value) => out.put_u16(*value),
        Write::U32(value) => out.put_u32(*value),
        Write::U64(value) => out.put_u64(*value),
        Write::U128(value) => out.put_u128(*value),
        Write::I8(value) => out.put_i8(*value),
        Write::I16(value) => out.put_i16(*value),
        Write::I32(value) => out.put_i32(*value),
        Write::I64(value) => out.put_i64(*value),
        Write::Uleb(value) => out.put_uleb(*value),
        Write::Sleb(value) => out.put_sleb(*value),
        Write::Bytes(bytes) => out.put_bytes(bytes),
        Write::BytesU32(bytes) => out.put_bytes_u32(bytes),
        Write::BytesU64(bytes) => out.put_bytes_u64(bytes),
        Write::BytesUleb(bytes) => out.put_bytes_uleb(bytes),
        Write::Cstr(bytes) => out.put_cstr(bytes),
        Write::Pad(multiple) => out.pad_to(*multiple),
        Write::PatchU32(at, value) if written >= 4 => out.patch_u32(at % (written - 3), *value),
        Write::PatchU64(at, value) if written >= 8 => out.patch_u64(at % (written - 7), *value),
        Write::PatchU32(..) | Write::PatchU64(..) => {}
    }
}

/// The capability sink writes, for any mix of calls, exactly the bytes the
/// stored-allocator sinks write: `std`'s `Vec<u8>` (cursor.rs) and blaze-own's `Vec<u8, A>`
/// (own.rs, here over the same arena downgraded). A fresh sink per call, as callers make them.
#[test]
fn the_arena_sink_writes_what_the_vec_sinks_write() {
    blaze_sim::check(Config::DEFAULT, |tape| {
        let writes = tape.vec(0..=31, "writes", write);
        blaze_own::testing::with_arena(|arena| {
            let mut reference = Vec::new();
            let mut own = blaze_own::Vec::new_in(arena.alloc());
            let mut frame = blaze_own::cap::Vec::<u8>::new();
            for write in &writes {
                let written = reference.len();
                put_one(&mut reference, write, written);
                put_one(&mut own, write, written);
                put_one(&mut (&mut frame, arena.alloc()), write, written);
                assert_eq!(own.as_slice(), &reference[..], "{write:?}");
                assert_eq!(frame.as_slice(), &reference[..], "{write:?}");
            }
            frame.drop_in_bump();
        });
    });
}
