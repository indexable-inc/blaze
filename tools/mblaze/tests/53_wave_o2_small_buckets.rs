// Wave O-2 executed fixture: empty stdout, exit 0, no extern crate flags.
// Follow verify_stage0: --check, emit twice and compare, then compile with
// -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion
// -Wsign-conversion -fsanitize=address,undefined and execute.
use alloc::borrow::Cow;
use core::cell::{Ref, RefMut};
use core::iter::Extend;
use core::mem::{offset_of, ManuallyDrop};
use core::net::Ipv4Addr;
use core::ops::{Add, AddAssign, BitAnd, BitOr, BitOrAssign, BitXor, Deref, DerefMut, Div, Mul, Neg, Not, Rem, Shl, Shr, Sub};
use core::str::FromStr;
use core::marker::PhantomData;

fn arithmetic<T>(a: T, b: T) -> T
where
    T: Copy + Add<Output = T> + Sub<Output = T> + Mul<Output = T>
        + Div<Output = T> + Rem<Output = T> + Neg<Output = T> + AddAssign,
{
    let mut value = (a + b) * b - a / b + a % b;
    value += b;
    -value
}

fn bits<T>(a: T, b: T) -> T
where
    T: Copy + BitAnd<Output = T> + BitOr<Output = T> + BitXor<Output = T>
        + Not<Output = T> + Shl<u32, Output = T> + Shr<u32, Output = T>,
{
    (((a & b) | (a ^ b)) & !b) << 2u32 >> 1u32
}

fn bit_or_assign<T: BitOrAssign>(mut value: T, rhs: T) -> T {
    value |= rhs;
    value
}

fn iterator_sum<I: Iterator<Item = u32>>(values: I) -> u32 {
    let mut sum = 0;
    for value in values {
        sum += value;
    }
    sum
}

fn into_iterator_sum<I: IntoIterator<Item = u32>>(values: I) -> u32 {
    iterator_sum(values.into_iter())
}

struct Counter { next: u32, end: u32 }

impl Iterator for Counter {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        if self.next == self.end {
            None
        } else {
            let value = self.next;
            self.next += 1;
            Some(value)
        }
    }
}

struct Source { value: u32 }
struct Converted { value: u32 }

impl From<Source> for Converted {
    fn from(value: Source) -> Self { Self { value: value.value + 1 } }
}

struct TextLength { value: usize }

impl From<&str> for TextLength {
    fn from(value: &str) -> Self { Self { value: value.len() } }
}

fn convert<T, U: From<T>>(value: T) -> U { value.into() }
fn into_bound(value: impl Into<Converted>) -> Converted {
    let converted = value.into();
    converted
}

fn text_into_bound(value: impl Into<TextLength>) -> TextLength {
    let converted = value.into();
    converted
}

struct Total { sum: u32, count: usize }

struct Last<T> { value: T }

impl<T> Extend<T> for Last<T> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, values: I) {
        for value in values.into_iter() { self.value = value; }
    }
}

impl<'a, T: Copy + 'a> Extend<&'a T> for Last<T> {
    fn extend<I: IntoIterator<Item = &'a T>>(&mut self, values: I) {
        for value in values.into_iter() { self.value = *value; }
    }
}

impl Extend<u32> for Total {
    fn extend<I: IntoIterator<Item = u32>>(&mut self, values: I) {
        for value in values {
            self.sum += value;
            self.count += 1;
        }
    }
}

fn extend_local<E: Extend<u32>, I: IntoIterator<Item = u32>>(out: &mut E, values: I) {
    out.extend(values);
}

struct Parsed { value: u32 }

impl FromStr for Parsed {
    type Err = u8;
    fn from_str(text: &str) -> Result<Self, u8> {
        if text == "token" { Ok(Self { value: 73 }) } else { Err(9) }
    }
}

fn escaped_matches(text: &str, expected: &str) -> bool {
    let mut expected = expected.chars();
    for ch in text.escape_debug() {
        if expected.next() != Some(ch) { return false; }
    }
    expected.next().is_none()
}

struct Callback<F> { call: F }
struct State { count: u32 }

struct FnTuple(fn(u32) -> u32);

impl FnTuple {
    fn call(&self, value: u32) -> u32 { (self.0)(value) }
}

fn add_two(value: u32) -> u32 { value + 2 }

// Resolve and emit field projections on both prelude guard types.
fn read_guard(guard: Ref<'_, State>) -> u32 { guard.count }
fn write_guard(mut guard: RefMut<'_, State>) { guard.count += 2; }

#[repr(C)]
struct Inner { tag: u16, value: u32 }
#[repr(C)]
struct Outer { tag: u8, inner: Inner, tail: u64 }

trait Offset {}
impl Offset for i32 {}

#[repr(C)]
struct Rel<T, O: Offset = i32> { offset: O, marker: PhantomData<T> }

#[repr(C)]
struct Record { prefix: u8, rel: Rel<u64>, tail: u32 }

fn record_tail_offset<const N: usize>() -> usize { N }

fn nested_offset<T>(marker: T) -> usize {
    let _ = marker;
    // The enclosing function is generic; the queried nested layout is concrete.
    const { offset_of!(Outer, inner.value) }
}

enum Never {}

fn infallible(value: Result<u32, Never>) -> u32 {
    match value {
        Ok(value) => value,
        Err(never) => match never {},
    }
}

#[derive(Clone, Copy)]
struct CopyPair { words: [u16; 2], tag: u8 }

#[derive(Clone)]
struct OwnedPair { text: String, words: [u32; 2] }

struct Guard<T> { inner: T }

impl<T> Deref for Guard<T> {
    type Target = T;
    fn deref(&self) -> &T { &self.inner }
}

impl<T> DerefMut for Guard<T> {
    fn deref_mut(&mut self) -> &mut T { &mut self.inner }
}

fn parse_number(text: &str) -> Result<u16, ()> {
    let Ok(value) = text.parse() else { return Err(()) };
    Ok(value)
}

fn parse_id(text: &str) -> Result<u32, ()> {
    if let Ok(value) = text.parse() { return Ok(value); }
    Err(())
}

fn main() -> i32 {
    // 1. Primitive operator bounds and ArrayIntoIter's Iterator obligation.
    if arithmetic(12i32, 3i32) != -44 || bits(13u32, 6u32) != 18 {
        return 1;
    }
    if iterator_sum([2u32, 3, 5].into_iter()) != 10 {
        return 2;
    }
    // 2. Iterator's blanket IntoIterator impl, for builtin and local iterators.
    if into_iterator_sum([7u32, 11].into_iter()) != 18
        || into_iterator_sum(Counter { next: 2, end: 5 }) != 9 {
        return 3;
    }
    let converted: Converted = convert(Source { value: 40 });
    let bounded: Converted = into_bound(Source { value: 41 });
    if converted.value != 41 || bounded.value != 42 { return 4; }

    let mut total = Total { sum: 1, count: 0 };
    extend_local(&mut total, [3u32, 5, 7]);
    total.extend(Counter { next: 8, end: 10 });
    extend_local(&mut total, core::iter::empty::<u32>());
    if total.sum != 33 || total.count != 5 { return 5; }
    let mut last = Last { value: 0u32 };
    let values: &[u32] = &[35u32, 36];
    last.extend(values.first());
    assert!(last.value == 35);
    last.extend(Some(41u32));
    assert!(last.value == 41);

    // 3. str::parse must dispatch on the requested FromStr implementation.
    let signed: i32 = "-27".parse().unwrap();
    let unsigned = "42".parse::<u32>().unwrap();
    let truth: bool = "true".parse().unwrap();
    if signed != -27 || unsigned != 42 || !truth
        || "bad".parse::<u32>().is_ok() || "True".parse::<bool>().is_ok() {
        return 6;
    }
    let ip: Ipv4Addr = "127.0.0.1".parse().unwrap();
    if Ipv4Addr::from(0x7f000001u32).to_bits() != ip.to_bits() { return 21; }
    if let Err(error) = "-129".parse::<i8>() {
        if !matches!(error.kind(), core::num::IntErrorKind::NegOverflow) { return 22; }
    } else { return 23; }
    if ip.octets() != [127u8, 0, 0, 1] || ip.to_bits() != 0x7f000001u32
        || "256.0.0.1".parse::<Ipv4Addr>().is_ok() {
        return 7;
    }
    if "2001:db8::1".parse::<core::net::Ipv6Addr>().is_err()
        || "::ffff:192.0.2.1".parse::<core::net::Ipv6Addr>().is_err()
        || "1::2::3".parse::<core::net::Ipv6Addr>().is_ok()
        || "1:2:3:4:5:6:7:8::".parse::<core::net::Ipv6Addr>().is_ok()
        || "1:2:3:4:5:6:7:".parse::<core::net::Ipv6Addr>().is_ok() {
        return 19;
    }
    if parse_id("65536").unwrap_or_default() != 65536
        || parse_number("65536").unwrap_or_default() != 0
        || core::str::from_utf8(&[255u8]).unwrap_or_default() != "" {
        return 20;
    }
    let parsed: Parsed = "token".parse().unwrap();
    let rejected = match "other".parse::<Parsed>() {
        Err(code) => code == 9,
        Ok(_) => false,
    };
    if parsed.value != 73 || !rejected {
        return 8;
    }

    // 4. Escape characters are iterated as Unicode scalars, not UTF-8 bytes.
    if !escaped_matches("A\n\t\0\\é😀\u{7f}", "A\\n\\t\\0\\\\é😀\\u{7f}")
        || !escaped_matches("", "") {
        return 9;
    }
    let mut escaped = "\n".escape_debug();
    if escaped.next() != Some('\\') || escaped.next() != Some('n')
        || escaped.next().is_some() {
        return 9;
    }
    let owned: String = "café".into();
    let borrowed = owned.as_str();
    let owned_again: String = borrowed.into();
    let identity: &str = borrowed.into();
    let converted: TextLength = borrowed.into();
    let cow: Cow<'_, str> = borrowed.into();
    let borrowed_cow = match cow {
        Cow::Borrowed(value) => value == borrowed,
        Cow::Owned(_) => false,
    };
    if borrowed != "café" || owned_again.as_str() != borrowed || identity != borrowed
        || converted.value != 5 || !borrowed_cow {
        return 10;
    }

    // 5. Parentheses preserve the callable, including a mutating closure field.
    let add = |value: u32| value + 1;
    if (add)(4) != 5 || (|value: u32| value * 2)(3) != 6 { return 11; }
    let mut state = State { count: 10 };
    let mut callback = Callback { call: |amount: u32| {
        state.count += amount;
        state.count
    } };
    if (callback.call)(2) != 12 || (callback.call)(5) != 17 { return 12; }
    if state.count != 17 { return 12; }

    if nested_offset(0u8) != 8 || nested_offset(0u64) != 8 { return 13; }
    if record_tail_offset::<{ offset_of!(Record, tail) }>() != 8 { return 13; }
    // A valid program can execute only the Ok path; the Err arm must still lower.
    if infallible(Ok(29)) != 29 { return 14; }

    // 6. Vec cloning preserves composite fields and independent owned storage.
    let copy = vec![CopyPair { words: [2, 3], tag: 5 }, CopyPair { words: [7, 11], tag: 13 }];
    let mut copy_clone = copy.clone();
    copy_clone[0usize].words[1usize] = 17;
    if copy.len() != 2 || copy_clone.len() != 2 || copy[0usize].words[1usize] != 3
        || copy_clone[0usize].words[1usize] != 17 || copy_clone[1usize].tag != 13
        || copy_clone[1usize].words[0usize] != 7 {
        return 15;
    }
    let noncopy = vec![OwnedPair { text: String::from("left"), words: [19, 23] },
        OwnedPair { text: String::from("right"), words: [29, 31] }];
    let mut noncopy_clone = noncopy.clone();
    noncopy_clone[0usize].text.push('!');
    noncopy_clone[1usize].words[0usize] = 37;
    if noncopy_clone.len() != 2 || noncopy[0usize].text.as_str() != "left"
        || noncopy_clone[0usize].text.as_str() != "left!"
        || noncopy_clone[1usize].text.as_str() != "right"
        || noncopy[1usize].words[0usize] != 29 || noncopy_clone[1usize].words[0usize] != 37
        || noncopy_clone[1usize].words[1usize] != 31 {
        return 16;
    }
    let mut vec_copy: Vec<CopyPair> = Vec::new();
    vec_copy.extend_from_slice(&copy[..]);
    let mut vec_owned: Vec<OwnedPair> = Vec::new();
    vec_owned.extend_from_slice(&noncopy[..]);
    let mut vec_owned_clone = vec_owned.clone();
    vec_owned_clone[0usize].text.push('?');
    let opt_copy = copy.first().cloned();
    if vec_copy.len() != 2 || vec_owned.len() != 2 || vec_owned[0usize].text.as_str() != "left"
        || vec_owned_clone[0usize].text.as_str() != "left?"
        || opt_copy.is_none() {
        return 16;
    }

    // 7. Both Utf8Chunk fields, including a multibyte valid prefix and torn tail.
    let bytes = [b'a', 0xc3u8, 0xa9, 0xff, b'z', 0xe2, 0x82];
    let mut index = 0usize;
    for chunk in bytes[..].utf8_chunks() {
        if index == 0 {
            if chunk.valid() != "aé" || chunk.invalid() != &[0xffu8][..] { return 17; }
        } else if index == 1 {
            if chunk.valid() != "z" || chunk.invalid() != &[0xe2u8, 0x82][..] { return 17; }
        } else { return 17; }
        index += 1;
    }
    if index != 2 { return 17; }

    // 8. Field access follows builtin and local Deref/DerefMut chains.
    let mut manual = ManuallyDrop::new(State { count: 41 });
    manual.count += 2;
    let mut guard = Guard { inner: State { count: 47 } };
    guard.count += 3;
    let mut nested = ManuallyDrop::new(Guard { inner: State { count: 53 } });
    nested.count += 4;
    if manual.count != 43 || guard.count != 50 || nested.count != 57 { return 18; }
    let manual_value = ManuallyDrop::new(Guard { inner: State { count: 59 } });
    let value = &*manual_value;
    if value.inner.count != 59 { return 18; }
    0
}
