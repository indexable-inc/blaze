//! The app's edge to harness-proto's allocator-generic types (W1's contract: every text in an allocator `A`, the open
//! records as blaze-data's `Map`/`Value`, `ToValue`/`FromValue` for the wire): the one allocator the app holds protocol
//! values in, the names every module uses for them, and JSON/CBOR encoding helpers.
//!
//! The allocator is the process heap's shared handle ([`H`], `Grants::shared`): `Send` and `Copy`, so a message may
//! cross the link's threads and be handed down by value. Nothing here names it; each caller passes the one it was
//! given.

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

/// Read JSON text `s` into `a` under blaze-json's shipped bounds.
///
/// # Errors
/// Text that is not valid RFC 8259 JSON or passes [`blaze_json::Limits::SHIPPED`].
pub fn parse_json(s: &str, a: H) -> Result<Value, blaze_json::Error> {
    blaze_json::read_in(s.as_bytes(), blaze_json::Limits::SHIPPED, a)
}

/// `v` as compact JSON text (keys sorted), for UI action payloads and specs.
#[must_use]
pub fn compact(v: &Value, a: H) -> String {
    match blaze_json::to_string_in(v, blaze_json::WriteOptions::COMPACT, a) {
        Ok(s) => owned(&s),
        Err(e) => {
            eprintln!("harness-native: value cannot be written as JSON: {}", blaze_text::Shown(&e));
            "null".to_owned()
        }
    }
}
