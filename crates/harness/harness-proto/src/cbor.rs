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

use blaze_cbor::{Limits, write};
use blaze_data::{Cursor, FromValue, Int, Order, ShapeError, ToValue, Value, Visit, Walk};
use blaze_own::Vec;
use blaze_text::{Put, PutDisplay, Show, Writes};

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
pub fn encode<T: ToValue<A> + ?Sized, A: Allocator + Clone>(v: &T, alloc: A) -> Vec<u8, A> {
    let value = v.to_value(alloc.clone());
    let mut out = Vec::new_in(alloc.clone());
    write_value(&value, &mut out, alloc);
    out
}

/// `value` as deterministic CBOR appended to `out`, the walk's stack and each map's key order in `scratch`.
pub fn write_value<A: Allocator, B: Allocator, S: Allocator + Clone>(value: &Value<A>, out: &mut Vec<u8, B>, scratch: S) {
    let start = out.len();
    for visit in Walk::new_in(value, Order::LengthFirst, scratch) {
        match visit {
            Visit::Leaf(Value::Null) => write::null(out),
            Visit::Leaf(Value::Bool(b)) => write::boolean(out, *b),
            Visit::Leaf(Value::Int(n)) => write::int(out, *n),
            Visit::Leaf(Value::Float(x)) => match reduce(*x) {
                Some(n) => write::int(out, n),
                None => write::float(out, *x),
            },
            Visit::Leaf(Value::Text(text)) => write::text(out, text.as_str()),
            Visit::Leaf(Value::Bytes(bytes)) => write::bytes(out, bytes.as_slice()),
            // A container must have a start and children. Never leave a partial item if the walk violates this.
            Visit::Leaf(Value::List(_) | Value::Map(_)) => {
                out.truncate(start);
                return;
            }
            Visit::StartList(list) => write::array(out, list.len() as u64),
            Visit::StartMap(map) => write::map(out, map.len() as u64),
            Visit::Key(_, key) => write::text(out, key),
            Visit::Item(_) | Visit::EndList(_) | Visit::EndMap(_) => {}
        }
    }
}

/// One whole CBOR item as a `T` in `alloc`, with nothing after it.
///
/// # Errors
/// Bytes that are not one well-formed deterministic item, or an item that is not a `T` (its path named).
pub fn decode<T: FromValue<A>, A: Allocator + Copy>(bytes: &[u8], alloc: A) -> Result<T, Error<A>> {
    let value = read(bytes, alloc)?;
    Cursor::root(&value, alloc).get::<T>().map_err(Error::Shape)
}

/// One whole CBOR item as a [`Value`] in `alloc`: what [`decode`] reads before the type does.
///
/// # Errors
/// Bytes that are not one well-formed deterministic item.
pub fn read<A: Allocator + Copy>(bytes: &[u8], alloc: A) -> Result<Value<A>, Error<A>> {
    blaze_cbor::read_in(bytes, Limits::SHIPPED, alloc).map_err(Error::Cbor)
}

/// dCBOR's numeric reduction: a float with an integral value a 64-bit integer holds is that integer (`-0.0` is `0`).
fn reduce(f: f64) -> Option<Int> {
    const TWO_63: f64 = 9_223_372_036_854_775_808.0;
    const TWO_64: f64 = 18_446_744_073_709_551_616.0;
    if !f.is_finite() {
        return None;
    }
    if (0.0..TWO_64).contains(&f) {
        // In range, so the cast truncates toward zero exactly; integral when it comes back equal.
        let n = f as u64;
        return (n as f64 == f).then(|| Int::from_u64(n));
    }
    if (-TWO_63..0.0).contains(&f) {
        let n = f as i64;
        return (n as f64 == f).then(|| Int::from_i64(n));
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_data::Map;
    use blaze_own::String;
    use blaze_own::testing::TestHeap;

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
}
