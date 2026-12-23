//! harness's edge to harness-proto's and harness-chat's allocator-generic types (W1's contract: every text in an
//! allocator `A`, the open records as blaze-data's `Map`/`Value`, `ToValue`/`FromValue` for the wire): the one
//! allocator the daemon and the client hold those values in, the names every module uses for them, and the conversions
//! at the edge with the modules still on std (`std::string::String`).
//!
//! The allocator is the process heap's shared handle ([`H`]): `Send` and `Copy`, so a message may cross the runtime's
//! threads and be handed down by value. `main` takes it once (`blaze_own::Heap::process().shared()`) and passes it
//! on; nothing here names it.

use crate::err::{Error, Result};
use blaze_data::{FromValue, ToValue};
use blaze_own::SharedAlloc;
pub use harness_proto::{cbor::encode, opt_text, text, texts};

/// The allocator harness holds protocol values in.
pub type H = SharedAlloc<'static>;
/// Text in [`H`].
pub type Str = blaze_own::String<H>;
/// A list in [`H`].
pub type List<T> = harness_proto::OwnedVec<T, H>;
/// Bytes in [`H`].
pub type Bytes = harness_proto::frame::Bytes<H>;

pub type Up = harness_proto::msg::Up<H>;
pub type Down = harness_proto::msg::Down<H>;
pub type Request = harness_proto::msg::Request<H>;
pub type Reply = harness_proto::msg::Reply<H>;
pub type RunReq = harness_proto::msg::RunReq<H>;
pub type SessionInfo = harness_proto::msg::SessionInfo<H>;
pub type Event = harness_proto::event::Event<H>;
pub type Body = harness_proto::event::Body<H>;
pub type ModelChoice = harness_proto::event::ModelChoice<H>;
pub type Value = blaze_data::Value<H>;
pub type Map = blaze_data::Map<H>;

/// `s` as a std `String`, for the modules still on std.
#[must_use]
pub fn owned(s: &Str) -> String {
    s.as_str().to_owned()
}

/// Each of `v` as a std `String`.
#[must_use]
pub fn owned_all(v: &[Str]) -> Vec<String> {
    v.iter().map(owned).collect()
}

/// A message read from CBOR bytes, or why it is not one (naming the schema).
///
/// # Errors
/// Bytes that are not deterministic CBOR of `T`'s shape.
pub fn decode<T: FromValue<H>>(bytes: &[u8], a: H) -> Result<T> {
    harness_proto::cbor::decode(bytes, a)
        .map_err(|e| Error::msg(format!("a message that is not harness schema {}'s: {e}", harness_proto::SCHEMA)))
}

/// A value as compact JSON text: what an error that names a message shows (the protocol types have no `Debug`).
#[must_use]
pub fn describe<T: ToValue<H> + ?Sized>(v: &T, a: H) -> String {
    match blaze_json::to_string_of_in(v, blaze_json::WriteOptions::COMPACT, a) {
        Ok(s) => owned(&s),
        Err(e) => format!("(a message JSON cannot show: {e})"),
    }
}

/// A JSON object as a [`Map`]: a run's or an object's record (`Reply::Record`, `Request::SpawnObject`'s options).
///
/// # Errors
/// `v` is not a map, naming what it is.
pub fn record(mut v: Value, a: H) -> Result<Map> {
    if let Value::Map(map) = &mut v {
        Ok(map.take())
    } else {
        Err(Error::msg(format!("a record must be a JSON object, not {}", crate::json::line(&v, a))))
    }
}
