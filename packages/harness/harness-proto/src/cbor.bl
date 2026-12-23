//! Deterministic CBOR (RFC 8949 section 4.2.1, plus dCBOR's numeric reduction): the only encoding harness writes.
//!
//! [`encode`] writes a [`ToValue`] type's [`Value`] canonical:
//!
//! - every map's entries sorted by the bytes of their encoded keys (for text keys: shorter first, then bytewise);
//! - integers and lengths in their shortest form, definite lengths only (no indefinite arrays, maps or strings);
//! - a float in the shortest of half, single or double precision that holds it exactly, and a float with an integral
//!   value (in the range of a 64-bit integer) written as that integer, `-0.0` as `0`.
//!
//! The kernel's codec (`mcp/src/cbor.ts`) applies the same rules, so both sides write the same bytes for the same
//! value. [`decode`] reads one whole item into a [`FromValue`] type and refuses trailing bytes. It reads through
//! blaze-cbor, which refuses bytes that break the encoding's rules (a non-shortest head, keys out of order, an
//! indefinite length): everything harness and the kernel write keeps them, so only a writer's bug is refused, named.
//!
//! The heads come from blaze-cbor's writers; the walk here is blaze-cbor's [`blaze_cbor::write_into`] with one
//! change, the numeric reduction, which blaze-cbor does not offer (listed as its gap).
#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_cbor::{Head, Limits, major, write};
use blaze_data::{Cursor, FromValue, Int, Order, ShapeError, ToValue, Value, Visit, Walk};
use blaze_own::Int as _;
use blaze_text::{Put, PutDisplay, Show, Writes};

use crate::frame::Bytes;

/// Why bytes are not the value asked for: not one deterministic-CBOR item (where, and why), or an item that is not
/// the type (the path in it, and why).
pub enum Error<A: Allocator> {
    Cbor(blaze_cbor::Error),
    Shape(ShapeError<A>),
}

impl<A: Allocator> Show for Error<A> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::Cbor(e) => _ = out.str("CBOR at byte ").int(e.at).str(": ").str(e.why),
            Self::Shape(e) => _ = out.put_display(e),
        }
    }
}

/// The bridge `{}` and `core::error::Error` need; the text is [`Show`]'s.
impl<A: Allocator> core::fmt::Display for Error<A> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

/// For `unwrap` and `assert!` in tests: the same text.
impl<A: Allocator> core::fmt::Debug for Error<A> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

impl<A: Allocator> core::error::Error for Error<A> {}

/// `v` as deterministic CBOR in `alloc` (its value and the walk's stack in `alloc` too, freed before it returns).
#[must_use]
pub fn encode<T: ToValue<A> + ?Sized, A: Allocator + Clone>(v: &T, alloc: A) -> Bytes<A> {
    let value = v.to_value(alloc.clone());
    let mut out = Bytes::new_in(alloc.clone());
    write_value(&value, &mut out, alloc);
    out
}

/// `value` as deterministic CBOR appended to `out`, the walk's stack and each map's key order in `scratch`.
pub fn write_value<A: Allocator, B: Allocator, S: Allocator + Clone>(value: &Value<A>, out: &mut Bytes<B>, scratch: S) {
    let start = out.len();
    // Only blaze-cbor's shortest-float writer still requires its own Vec sink.
    // Reuse at most nine bytes for every non-integral float in this walk.
    let mut float = blaze_own::Vec::new_in(scratch.clone());
    for visit in Walk::new_in(value, Order::LengthFirst, scratch) {
        match visit {
            Visit::Leaf(Value::Null) => out.push(0xf6),
            Visit::Leaf(Value::Bool(b)) => out.push(if *b { 0xf5 } else { 0xf4 }),
            Visit::Leaf(Value::Int(n)) => integer(out, *n),
            Visit::Leaf(Value::Float(x)) => match reduce(*x) {
                Some(n) => integer(out, n),
                None => {
                    float.clear();
                    write::float(&mut float, *x);
                    out.extend_from_slice(&float);
                }
            },
            Visit::Leaf(Value::Text(text)) => string(out, major::TEXT, text.as_str().as_bytes()),
            Visit::Leaf(Value::Bytes(bytes)) => string(out, major::BYTES, bytes.as_slice()),
            // A container must have a start and children. Never leave a partial item if the walk violates this.
            Visit::Leaf(Value::List(_) | Value::Map(_)) => {
                out.truncate(start);
                return;
            }
            Visit::StartList(list) => out.extend_from_slice(Head::new(major::ARRAY, list.len().widen_to::<u64>()).as_bytes()),
            Visit::StartMap(map) => out.extend_from_slice(Head::new(major::MAP, map.len().widen_to::<u64>()).as_bytes()),
            Visit::Key(_, key) => string(out, major::TEXT, key.as_bytes()),
            Visit::Item(_) | Visit::EndList(_) | Visit::EndMap(_) => {}
        }
    }
}

fn integer<A: Allocator>(out: &mut Bytes<A>, n: Int) {
    // CBOR stores -1 - n for negatives. Int spans i64::MIN through u64::MAX.
    let v = n.as_i128();
    let (kind, magnitude) = if v < 0 { (major::NEGATIVE, !v) } else { (major::UINT, v) };
    out.extend_from_slice(Head::new(kind, magnitude.truncate_to::<u64>()).as_bytes());
}

fn string<A: Allocator>(out: &mut Bytes<A>, kind: u8, bytes: &[u8]) {
    out.extend_from_slice(Head::new(kind, bytes.len().widen_to::<u64>()).as_bytes());
    out.extend_from_slice(bytes);
}

/// One whole CBOR item as a `T` in `alloc`, with nothing after it.
///
/// # Errors
/// Bytes that are not one well-formed deterministic item, or an item that is not a `T` (its path named).
pub fn decode<T: FromValue<A>, A: Allocator + Copy>(bytes: &[u8], alloc: A) -> Result<T, Error<A>> {
    let value = read(bytes, alloc)?;
    Cursor::root(&value, alloc).get::<T>().map_err(Error::Shape)
}

/// Limits for decoding one harness CBOR item: bounded by [`crate::frame::MAX_FRAME`] bytes and
/// [`Limits::SHIPPED`]'s nesting and value caps.
pub const LIMITS: Limits = Limits { most_bytes: crate::frame::MAX_FRAME, ..Limits::SHIPPED };

/// One whole CBOR item as a [`Value`] in `alloc`: what [`decode`] reads before the type does.
///
/// # Errors
/// Bytes that are not one well-formed deterministic item.
pub fn read<A: Allocator + Copy>(bytes: &[u8], alloc: A) -> Result<Value<A>, Error<A>> {
    blaze_cbor::read_in(bytes, LIMITS, alloc).map_err(Error::Cbor)
}

/// dCBOR's numeric reduction: a float with an integral value a 64-bit integer holds is that integer (`-0.0` is `0`).
fn reduce(f: f64) -> Option<Int> {
    if f == 0.0 {
        return Some(Int::from_u64(0));
    }
    // Only normal binary64 values with exponents 0..=63 can be nonzero 64-bit integers.
    let bits = f.to_bits();
    let biased = (bits >> 52) & 0x7ff;
    if !(1023..=1086).contains(&biased) {
        return None;
    }
    let exp = biased - 1023;
    let significand = (1 << 52) | (bits & ((1 << 52) - 1));
    let magnitude = if exp < 52 {
        let shift = 52 - exp;
        if significand & ((1 << shift) - 1) != 0 {
            return None;
        }
        significand >> shift
    } else {
        significand << (exp - 52)
    };
    if f.is_sign_negative() {
        let Ok(n) = i64::try_from(-i128::from(magnitude)) else { return None };
        Some(Int::from_i64(n))
    } else {
        Some(Int::from_u64(magnitude))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_data::Map;
    use blaze_own::String;
    use blaze_own::testing::TestHeap;

    #[test]
    fn reduction_requires_exact_in_range_integers() {
        for (x, expected) in [
            (-0.0, Some(0)),
            (-1.0, Some(-1)),
            (-9_223_372_036_854_775_808.0, Some(i128::from(i64::MIN))),
            (-9_223_372_036_854_777_856.0, None),
            (18_446_744_073_709_549_568.0, Some(18_446_744_073_709_549_568)),
            (18_446_744_073_709_551_616.0, None),
            (1.5, None),
            (f64::from_bits(1), None),
            (f64::INFINITY, None),
            (f64::NAN, None),
        ] {
            assert_eq!(reduce(x).map(|n| n.as_i128()), expected);
        }
    }

    /// The canonical form, by example: keys shorter-first then bytewise (not the fields' order, not alphabetical),
    /// shortest ints, floats reduced to integers or the shortest exact width.
    #[test]
    fn canonical_bytes() {
        let a = TestHeap;
        let v = blaze_data::value!(in a; {"zz": 500u64, "a": 2.0, "bb": 0.5, "c": 0.1});
        let b = encode(&v, a);
        assert_eq!(
            b.as_slice(),
            [
                0xa4, // map(4)
                0x61, b'a', 0x02, // "a": 2 (an integral float is an integer)
                0x61, b'c', 0xfb, 0x3f, 0xb9, 0x99, 0x99, 0x99, 0x99, 0x99, 0x9a, // "c": 0.1 needs a double
                0x62, b'b', b'b', 0xf9, 0x38, 0x00, // "bb": 0.5 as a half
                0x62, b'z', b'z', 0x19, 0x01, 0xf4, // "zz": 500 in two bytes
            ]
        );
        let mut m = Map::new_in(a);
        m.insert(String::from_str_in("-0", a), Value::Float(-0.0));
        assert_eq!(encode(&Value::Map(m), a).as_slice(), [0xa1, 0x62, b'-', b'0', 0x00]);
        assert!(decode::<u64, _>(&[0x01, 0x02], a).is_err(), "trailing bytes are refused");
        assert!(decode::<u64, _>(&[0x18, 0x01], a).is_err(), "a head not in its shortest form is refused");
    }

    #[test]
    fn malformed_deep_and_corrupt_cbor_is_refused_without_over_allocating() {
        use blaze_own::testing::{Counting, FailAt};

        // Nesting past LIMITS.most_depth is refused without stack overflow.
        let mut deep = crate::OwnedVec::new_in(TestHeap);
        for _ in 0..=LIMITS.most_depth {
            deep.push(0x81); // array(1)
        }
        deep.push(0x00);
        assert!(matches!(read(deep.as_slice(), TestHeap), Err(Error::Cbor(e)) if e.why == blaze_cbor::why::TOO_DEEP));

        // Untrusted huge length prefixes are refused before allocating.
        let counting = Counting::new(TestHeap);
        let failing = FailAt::at(&counting, 0);
        assert!(matches!(
            read(&[0x9a, 0xff, 0xff, 0xff, 0xff], &failing),
            Err(Error::Cbor(e)) if e.why == blaze_cbor::why::ARRAY_PAST_INPUT
        ));
        assert!(matches!(
            read(&[0x5a, 0xff, 0xff, 0xff, 0xff], &failing),
            Err(Error::Cbor(e)) if e.why == blaze_cbor::why::BYTES_PAST_INPUT
        ));
        assert!(matches!(
            read(&[0x7a, 0xff, 0xff, 0xff, 0xff], &failing),
            Err(Error::Cbor(e)) if e.why == blaze_cbor::why::TEXT_PAST_INPUT
        ));
        assert_eq!(failing.seen(), 0);
        counting.assert_empty();

        // Invalid UTF-8 and indefinite lengths are refused.
        assert!(matches!(
            read(&[0x62, 0xff, 0xfe], TestHeap),
            Err(Error::Cbor(e)) if e.why == blaze_cbor::why::NOT_UTF8
        ));
        assert!(matches!(
            read(&[0x9f, 0xff], TestHeap),
            Err(Error::Cbor(e)) if e.why == blaze_cbor::why::INDEFINITE
        ));
    }
}
