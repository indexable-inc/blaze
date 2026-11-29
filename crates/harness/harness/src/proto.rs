//! harness's edge to harness-proto's and harness-chat's allocator-generic types (W1's contract: every text in an
//! allocator `A`, the open records as blaze-data's `Map`/`Value`, `ToValue`/`FromValue` for the wire): the one
//! allocator the daemon and the client hold those values in, the names every module uses for them, and the conversions
//! at the edge with the modules still on std (`std::string::String`, serde_json, anyhow).
//!
//! The allocator is the process heap's shared handle ([`H`]): `Send` and `Copy`, so a message may cross tokio's
//! threads and be handed down by value. `main` takes it once (`blaze_own::Heap::process().shared()`) and passes it
//! on; nothing here names it. The serde_json conversions ([`from_json`], [`to_json`], [`record`]) go when runs.rs,
//! object.rs and db.rs build blaze-data values themselves.

use blaze_data::{FromValue, ToValue};
use blaze_own::SharedAlloc;

/// The allocator harness holds protocol values in.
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
pub type SessionInfo = harness_proto::msg::SessionInfo<H>;
pub type Event = harness_proto::event::Event<H>;
pub type Body = harness_proto::event::Body<H>;
pub type ModelChoice = harness_proto::event::ModelChoice<H>;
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

/// A message's CBOR bytes in `a`.
#[must_use]
pub fn encode<T: ToValue<H> + ?Sized>(v: &T, a: H) -> Bytes {
    harness_proto::cbor::encode(v, a)
}

/// A message read from CBOR bytes, or why it is not one (naming the schema).
///
/// # Errors
/// Bytes that are not deterministic CBOR of `T`'s shape.
pub fn decode<T: FromValue<H>>(bytes: &[u8], a: H) -> anyhow::Result<T> {
    harness_proto::cbor::decode(bytes, a)
        .map_err(|e| anyhow::anyhow!("a message that is not harness schema {}'s: {e}", harness_proto::SCHEMA))
}

/// A value as compact JSON text: what an error that names a message shows (the protocol types have no `Debug`).
#[must_use]
pub fn describe<T: ToValue<H> + ?Sized>(v: &T, a: H) -> String {
    match blaze_json::to_string_of_in(v, blaze_json::WriteOptions::COMPACT, a) {
        Ok(s) => owned(&s),
        Err(e) => format!("(a message JSON cannot show: {e})"),
    }
}

/// A serde_json value as a blaze-data one in `a`. A number that is neither an integer nor finite cannot be in JSON, so
/// every serde_json number is an `Int` or a `Float`.
#[must_use]
pub fn from_json(v: &serde_json::Value, a: H) -> Value {
    match v {
        serde_json::Value::Null => Value::Null,
        serde_json::Value::Bool(b) => Value::Bool(*b),
        serde_json::Value::Number(n) => {
            if let Some(u) = n.as_u64() {
                Value::Int(blaze_data::Int::from_u64(u))
            } else if let Some(i) = n.as_i64() {
                Value::Int(blaze_data::Int::from_i64(i))
            } else {
                // serde_json's number is u64, i64 or f64: past the two above it is an f64.
                Value::Float(n.as_f64().unwrap_or(f64::NAN))
            }
        }
        serde_json::Value::String(s) => Value::Text(text(s, a)),
        serde_json::Value::Array(items) => {
            let mut out = List::with_capacity_in(items.len(), a);
            for item in items {
                out.push(from_json(item, a));
            }
            Value::List(out)
        }
        serde_json::Value::Object(m) => Value::Map(map_from_json(m, a)),
    }
}

fn map_from_json(m: &serde_json::Map<String, serde_json::Value>, a: H) -> Map {
    let mut out = Map::new_in(a);
    for (k, v) in m {
        out.insert(text(k, a), from_json(v, a));
    }
    out
}

/// A JSON object as a [`Map`]: a run's or an object's record (`Reply::Record`, `Request::SpawnObject`'s options).
///
/// # Errors
/// `v` is not an object, naming what it is.
pub fn record(v: &serde_json::Value, a: H) -> anyhow::Result<Map> {
    match v {
        serde_json::Value::Object(m) => Ok(map_from_json(m, a)),
        other => anyhow::bail!("a record must be a JSON object, not {other}"),
    }
}

/// A blaze-data value as serde_json, for the modules still on it. Bytes become an array of numbers (JSON has no
/// bytes); an integer past i64 and u64 cannot be in a harness message (the CBOR reader takes 64 bits).
#[must_use]
pub fn to_json(v: &Value) -> serde_json::Value {
    match v {
        Value::Null => serde_json::Value::Null,
        Value::Bool(b) => serde_json::Value::Bool(*b),
        Value::Int(i) => match (i.as_u64(), i.as_i64()) {
            (Some(u), _) => serde_json::Value::from(u),
            (None, Some(n)) => serde_json::Value::from(n),
            (None, None) => serde_json::Value::from(i.as_i128() as f64),
        },
        Value::Float(f) => serde_json::Value::from(*f),
        Value::Text(s) => serde_json::Value::String(owned(s)),
        Value::Bytes(b) => serde_json::Value::from(b.as_slice().to_vec()),
        Value::List(items) => serde_json::Value::Array(items.iter().map(to_json).collect()),
        Value::Map(m) => serde_json::Value::Object(map_to_json(m)),
    }
}

/// A [`Map`] as a serde_json object.
#[must_use]
pub fn map_to_json(m: &Map) -> serde_json::Map<String, serde_json::Value> {
    m.iter().map(|(k, v)| (k.to_owned(), to_json(v))).collect()
}
