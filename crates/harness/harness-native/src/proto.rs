//! The app's edge to harness-proto's allocator-generic types (W1's contract: every text in an allocator `A`, the open
//! records as blaze-data's `Map`/`Value`, `ToValue`/`FromValue` for the wire): the one allocator the app holds protocol
//! values in, the names every module uses for them, and the conversions at the edge with the code still on std (std's
//! `String`, serde_json).
//!
//! The allocator is the process heap's shared handle ([`H`], `Grants::shared`): `Send` and `Copy`, so a message may
//! cross the link's threads and be handed down by value. Nothing here names it; each caller passes the one it was
//! given.
//!
//! THE SERDE_JSON CONVERSIONS ([`from_json`], [`to_json`]) ARE A COPY OF crates/harness/harness/src/proto.rs's: both
//! go when the model's `Msg` and the chat's UI events hold blaze-data values (their one home would then be nowhere).

use core::alloc::Allocator;

use blaze_data::{FromValue, ToValue};
use blaze_own::SharedAlloc;

/// The allocator the app holds protocol values in.
pub type H = SharedAlloc<'static>;
/// Text in [`H`].
pub type Str = blaze_own::String<H>;
/// A list in [`H`].
pub type List<T> = blaze_own::Vec<T, H>;
/// Bytes in [`H`].
pub type Bytes = blaze_own::Vec<u8, H>;

pub type Up = harness_proto::msg::Up<H>;
pub type Down = harness_proto::msg::Down<H>;
pub type Request = harness_proto::msg::Request<H>;
pub type Reply = harness_proto::msg::Reply<H>;
pub type RunReq = harness_proto::msg::RunReq<H>;
pub type ModelChoice = harness_proto::event::ModelChoice<H>;
pub type GhRef = harness_proto::peek::GhRef<H>;
pub type GhItem = harness_proto::peek::GhItem<H>;
pub type GhChecks = harness_proto::peek::GhChecks<H>;
pub type PageMeta = harness_proto::peek::PageMeta<H>;
pub type AppDown = harness_proto::browser::AppDown<H>;
pub type AppUp = harness_proto::browser::AppUp<H>;
pub type Value = blaze_data::Value<H>;
pub type Map = blaze_data::Map<H>;

/// `s` in `a`.
#[must_use]
pub fn text(s: &str, a: H) -> Str {
    Str::from_str_in(s, a)
}

/// [`text`] of an optional one.
#[must_use]
pub fn opt_text(s: Option<&str>, a: H) -> Option<Str> {
    s.map(|s| text(s, a))
}

/// Each of `v` in `a`.
#[must_use]
pub fn texts<S: AsRef<str>>(v: &[S], a: H) -> List<Str> {
    let mut out = List::with_capacity_in(v.len(), a);
    for s in v {
        out.push(text(s.as_ref(), a));
    }
    out
}

/// `s` as a std `String`, for the code still on std.
#[must_use]
pub fn owned(s: &Str) -> String {
    s.as_str().to_owned()
}

/// A message's CBOR bytes in `a`.
#[must_use]
pub fn encode<T: ToValue<H> + ?Sized>(v: &T, a: H) -> Bytes {
    harness_proto::cbor::encode(v, a)
}

/// A message read from CBOR bytes, or why it is not one (naming the schema).
///
/// # Errors
/// Bytes that are not deterministic CBOR of `T`'s shape.
pub fn decode<T: FromValue<H>>(bytes: &[u8], a: H) -> Result<T, String> {
    harness_proto::cbor::decode(bytes, a).map_err(|e| {
        format!("a message that is not harness schema {}'s: {}", harness_proto::SCHEMA, blaze_text::Shown(&e))
    })
}

/// A value as compact JSON text: what an error that names a message shows (the protocol types have no `Debug`).
#[must_use]
pub fn describe<T: ToValue<H> + ?Sized>(v: &T, a: H) -> String {
    match blaze_json::to_string_of_in(v, blaze_json::WriteOptions::COMPACT, a) {
        Ok(s) => owned(&s),
        Err(e) => format!("(a message JSON cannot show: {})", blaze_text::Shown(&e)),
    }
}

/// A serde_json value as a blaze-data one in `a` (any allocator: [`H`] for the link's threads, the app's own for a shot
/// fixture). A number that is neither an integer nor finite cannot be in JSON, so every serde_json number is an `Int` or
/// a `Float`.
#[must_use]
pub fn from_json<A: Allocator + Copy>(v: &serde_json::Value, a: A) -> blaze_data::Value<A> {
    use blaze_data::Value as V;
    match v {
        serde_json::Value::Null => V::Null,
        serde_json::Value::Bool(b) => V::Bool(*b),
        serde_json::Value::Number(n) => {
            if let Some(u) = n.as_u64() {
                V::Int(blaze_data::Int::from_u64(u))
            } else if let Some(i) = n.as_i64() {
                V::Int(blaze_data::Int::from_i64(i))
            } else {
                // serde_json's number is u64, i64 or f64: past the two above it is an f64.
                V::Float(n.as_f64().unwrap_or(f64::NAN))
            }
        }
        serde_json::Value::String(s) => V::Text(blaze_own::String::from_str_in(s, a)),
        serde_json::Value::Array(items) => {
            let mut out = blaze_own::Vec::with_capacity_in(items.len(), a);
            for item in items {
                out.push(from_json(item, a));
            }
            V::List(out)
        }
        serde_json::Value::Object(m) => {
            let mut out = blaze_data::Map::new_in(a);
            for (k, v) in m {
                out.insert(blaze_own::String::from_str_in(k, a), from_json(v, a));
            }
            V::Map(out)
        }
    }
}

/// A blaze-data value as serde_json, for the code still on it. Bytes become an array of numbers (JSON has no bytes); an
/// integer past i64 and u64 cannot be in a harness message (the CBOR reader takes 64 bits).
#[must_use]
pub fn to_json<A: Allocator>(v: &blaze_data::Value<A>) -> serde_json::Value {
    use blaze_data::Value as V;
    match v {
        V::Null => serde_json::Value::Null,
        V::Bool(b) => serde_json::Value::Bool(*b),
        V::Int(i) => match (i.as_u64(), i.as_i64()) {
            (Some(u), _) => serde_json::Value::from(u),
            (None, Some(n)) => serde_json::Value::from(n),
            (None, None) => serde_json::Value::from(i.as_i128() as f64),
        },
        V::Float(f) => serde_json::Value::from(*f),
        V::Text(s) => serde_json::Value::String(s.as_str().to_owned()),
        V::Bytes(b) => serde_json::Value::from(b.as_slice().to_vec()),
        V::List(items) => serde_json::Value::Array(items.iter().map(to_json).collect()),
        V::Map(m) => map_to_json(m),
    }
}

/// A blaze-data map as a serde_json object.
#[must_use]
pub fn map_to_json<A: Allocator>(m: &blaze_data::Map<A>) -> serde_json::Value {
    serde_json::Value::Object(m.iter().map(|(k, v)| (k.to_owned(), to_json(v))).collect())
}

/// Any protocol value as serde_json (a session row for the model's `Msg::List`), through its blaze-data value in `a`.
#[must_use]
pub fn json_of<T: ToValue<H> + ?Sized>(v: &T, a: H) -> serde_json::Value {
    to_json(&v.to_value(a))
}
