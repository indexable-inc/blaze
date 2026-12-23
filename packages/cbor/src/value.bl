//! [`Value`] in and out, by the table in the crate's docs: written by a [`Walk`] and read into a
//! [`Build`], each with its open containers on a stack in an allocator, so no depth recurses.

use core::alloc::Allocator;

use blaze_data::{Build, Order, Value, Visit, Walk};
use blaze_own::{
    String, Vec,
    planted::{NoPlant, Planted},
};

use crate::{CborPlant, Decoder, Error, Event, Head, Limits, why};

/// Bound initial container reservations and the size of each byte-string append.
/// The decoder charges the full value count and payload length before either.
const MOST_RESERVED: usize = 4096;

/// `value`'s deterministic CBOR in `alloc`.
pub fn to_vec_in<A: Allocator, B: Allocator + Copy>(value: &Value<A>, alloc: B) -> Vec<u8, B> {
    let mut out = Vec::new_in(alloc);
    write_into(value, &mut out, alloc);
    out
}

/// `value`'s deterministic CBOR appended to `out`; the walk's stack and each map's key order
/// are kept in `scratch`. Every `Value` has a CBOR form, so this cannot fail.
pub fn write_into<A: Allocator, B: Allocator, S: Allocator + Clone>(value: &Value<A>, out: &mut Vec<u8, B>, scratch: S) {
    write_into_planted(value, scratch, NoPlant, |head, payload| {
        head.append(out, payload);
    });
}

/// Send each encoded head and payload to `append`. Pass [`NoPlant`] in production and a
/// [`CborPlant`] under the round trip's control (D165).
pub fn write_into_planted<A: Allocator, S: Allocator + Clone>(
    value: &Value<A>,
    scratch: S,
    plant: impl Planted<CborPlant>,
    mut append: impl FnMut(Head, &[u8]),
) {
    // A text key's encoding is its length's head then its bytes, and heads grow with the
    // length: the encodings' bytewise order is the shorter key first, then bytes.
    let order = match plant.has(CborPlant::KeysBytewise) {
        false => Order::LengthFirst,
        true => Order::Sorted,
    };
    for (head, payload) in chunks(value, order, scratch) {
        append(head, payload);
    }
}

fn chunks<'v, A: Allocator, S: Allocator + Clone>(
    value: &'v Value<A>,
    order: Order,
    scratch: S,
) -> impl Iterator<Item = (Head, &'v [u8])> {
    Walk::new_in(value, order, scratch).filter_map(|visit| {
        let event = match visit {
            Visit::Leaf(Value::Null) => Event::Null,
            Visit::Leaf(Value::Bool(b)) => Event::Bool(*b),
            Visit::Leaf(Value::Int(n)) => Event::Int(*n),
            Visit::Leaf(Value::Float(x)) => Event::Float(*x),
            Visit::Leaf(Value::Text(text)) => Event::Text(text.as_str()),
            Visit::Leaf(Value::Bytes(bytes)) => Event::Bytes(bytes.as_slice()),
            Visit::Leaf(Value::List(list)) => Event::StartList { len: list.len() },
            Visit::Leaf(Value::Map(map)) | Visit::StartMap(map) => Event::StartMap { len: map.len() },
            Visit::StartList(list) => Event::StartList { len: list.len() },
            Visit::Key(_, key) => Event::Key(key),
            Visit::Item(_) | Visit::EndList(_) | Visit::EndMap(_) => return None,
        };
        event.parts()
    })
}

/// One value read from `bytes` in `alloc`, within `limits`; every rule in the crate's docs
/// held (a key twice among them), and nothing after the value. The decoder's and the build's
/// stacks are in `alloc` too. Refused stack growth, container reservations and payload
/// copies report [`why::ALLOCATION`] at the current event.
pub fn read_in<A: Allocator + Copy>(bytes: &[u8], limits: Limits, alloc: A) -> Result<Value<A>, Error> {
    let mut decoder = Decoder::new_in(bytes, limits, alloc)?;
    let mut build = Build::new_in(alloc, alloc);
    while !build.is_whole() {
        let Some(item) = decoder.next()? else {
            return Err(Error { at: decoder.at(), why: why::END_IN_VALUE });
        };
        let allocation = |_| Error { at: item.at, why: why::ALLOCATION };
        match item.event {
            Event::Null => build.value(Value::Null),
            Event::Bool(b) => build.value(Value::Bool(b)),
            Event::Int(n) => build.value(Value::Int(n)),
            Event::Float(x) => build.value(Value::Float(x)),
            Event::Text(text) => build.value(Value::Text(String::try_from_str_in(text, alloc).map_err(allocation)?)),
            Event::Bytes(bytes) => {
                let mut out = Vec::new_in(alloc);
                for chunk in bytes.chunks(MOST_RESERVED) {
                    out.try_extend_from_slice(chunk).map_err(allocation)?;
                }
                build.value(Value::Bytes(out));
            }
            Event::StartList { len } => build.start_list(len.min(MOST_RESERVED)),
            Event::StartMap { len } => build.start_map(len.min(MOST_RESERVED)),
            Event::Key(key) => {
                let key = String::try_from_str_in(key, alloc).map_err(allocation)?;
                if build.key(key).is_err() {
                    let why = if build.alloc_failed() { why::ALLOCATION } else { why::KEY_TWICE };
                    return Err(Error { at: item.at, why });
                }
            }
            Event::EndList | Event::EndMap => build.end(),
        }
        if build.alloc_failed() {
            return Err(Error { at: item.at, why: why::ALLOCATION });
        }
    }
    if let Some(item) = decoder.next()? {
        return Err(Error { at: item.at, why: why::BYTES_AFTER });
    }
    let why = if build.alloc_failed() { why::ALLOCATION } else { why::END_IN_VALUE };
    build.finish().ok_or(Error { at: decoder.at(), why })
}
