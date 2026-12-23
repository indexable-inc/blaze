//! JSON for the scripts, the one home: blaze-json's strict reader and writer over blaze-data's
//! value, named here with the allocator, `Global`, as [`crate::toml`] names it, so a script
//! names none (D180: no third-party crate; this module is where `serde_json` was).
//!
//! - [`parse`] / [`parse_bytes`]: text to a [`Value`], strict as RFC 8259 is (blaze-json under
//!   [`Limits::SHIPPED`]): a duplicate key is refused (serde_json kept the last), an integer
//!   outside `i64` and `u64` is refused (serde_json rounded it to a float); a map keeps the
//!   text's key order. A refusal names its line and column ([`ParseError`]).
//! - [`to_string`] / [`to_string_pretty`]: serde_json's compact form and its two-space pretty
//!   form (`": "` after a key, `[]` and `{}` when empty), keys in insertion order, byte for
//!   byte, but for one float form: blaze-json writes a float as Rust's `{:?}`, which is
//!   serde_json's (ryu's) shortest digits laid out the same everywhere except
//!   `1e-5 <= |x| < 1e-4`, written `1e-5` where serde_json wrote `0.00001`. A value JSON
//!   cannot say (a NaN or infinite float, bytes) ends the script naming its path: serde_json
//!   made such a float `null` quietly.
//! - [`json!`](crate::json!): blaze-data's `value!` in `Global`, in place of `serde_json::json!`
//!   (it takes each value by reference through [`ToValue`]).
//! - [`text`], [`of`], [`list`], [`object`], [`Put::put`]: a value built from std's types.
//!
//! Python's `json.dumps` form is [`crate::pyjson`]'s, over the same [`Value`].

use std::alloc::Global;

pub use blaze_data::{Int, Kind, ToValue, value};
use blaze_json::{BytesAs, KeyOrder, Limits, Style, WriteOptions};

/// A JSON value: maps keep their keys' order.
pub type Value = blaze_data::Value<Global>;
/// A JSON object.
pub type Map = blaze_data::Map<Global>;
/// A JSON string as a [`Value`] holds it.
pub type Text = blaze_own::String<Global>;
/// A JSON array as a [`Value`] holds it.
pub type List = blaze_own::Vec<Value, Global>;

/// A [`Value`] from JSON-like syntax, blaze-data's `value!` in `Global`:
/// `json!({"a": [1, name.as_str(), null], (key): count})`. A value is taken by reference
/// through [`ToValue`], so it is not moved.
#[macro_export]
macro_rules! json {
    ($($tt:tt)+) => {
        $crate::json::value!(in $crate::json::alloc(); $($tt)+)
    };
}

/// The allocator every [`Value`] of the scripts is in, for [`json!`](crate::json!): a function,
/// so a script that expands the macro names no unstable item (`Global`, `allocator_api`).
#[doc(hidden)]
pub fn alloc() -> Global {
    Global
}

/// Why a text is no JSON: what, at its 1-based line and column (in characters).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ParseError {
    pub what: blaze_json::What,
    pub line: usize,
    pub column: usize,
}

impl std::fmt::Display for ParseError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} at line {} column {}", self.what, self.line, self.column)
    }
}

impl std::error::Error for ParseError {}

/// `text` as one JSON value (blaze-json, [`Limits::SHIPPED`]: duplicate keys refused, at most
/// 128 lists and maps open, 256 MiB).
pub fn parse(text: &str) -> Result<Value, ParseError> {
    parse_bytes(text.as_bytes())
}

/// `bytes` as one JSON value; bytes that are no UTF-8 are refused at the first bad one.
pub fn parse_bytes(bytes: &[u8]) -> Result<Value, ParseError> {
    blaze_json::read_in(bytes, Limits::SHIPPED, Global).map_err(|error| {
        let (line, column) = error.line_col(bytes);
        ParseError { what: error.what, line, column }
    })
}

const COMPACT: WriteOptions = WriteOptions { style: Style::Compact, keys: KeyOrder::Insertion, bytes: BytesAs::Refuse };
const PRETTY: WriteOptions =
    WriteOptions { style: Style::Pretty { indent: 2 }, keys: KeyOrder::Insertion, bytes: BytesAs::Refuse };

fn written(value: &Value, options: WriteOptions) -> String {
    match blaze_json::to_string_in(value, options, Global) {
        Ok(text) => text.as_str().to_owned(),
        Err(error) => crate::fail("json", &error.to_string()),
    }
}

/// `serde_json::to_string(value)`: no blanks, keys in insertion order. A NaN or infinite float
/// ends the script naming its path.
pub fn to_string(value: &Value) -> String {
    written(value, COMPACT)
}

/// `serde_json::to_string_pretty(value)`: two spaces a level, `": "` after a key, no trailing
/// newline. A NaN or infinite float ends the script naming its path.
pub fn to_string_pretty(value: &Value) -> String {
    written(value, PRETTY)
}

/// A string value.
pub fn text(s: &str) -> Value {
    Value::Text(key(s))
}

/// A map key, or a string as a value holds it.
pub fn key(s: &str) -> Text {
    Text::from_str_in(s, Global)
}

/// `x` as a value: a number, a `bool`, a `&str` or `String`, an `Option` (`None` is null), a
/// slice or `Vec` of those, a [`Value`] or [`Map`] (copied).
pub fn of<T: ToValue<Global> + ?Sized>(x: &T) -> Value {
    x.to_value(Global)
}

/// An empty object.
pub fn map() -> Map {
    Map::new_in(Global)
}

/// An array of `items`, in their order.
pub fn list<I: IntoIterator<Item = Value>>(items: I) -> Value {
    Value::List(List::from_iter_in(items, Global))
}

/// An object of `entries` in their order; a later key replaces an earlier one in its place.
pub fn object<K: AsRef<str>, I: IntoIterator<Item = (K, Value)>>(entries: I) -> Value {
    let mut out = map();
    for (k, v) in entries {
        out.put(k.as_ref(), v);
    }
    Value::Map(out)
}

/// A key set by `&str`.
pub trait Put {
    /// `key` set to `value`: a new key goes last, a present one keeps its place; the old value
    /// is handed back.
    fn put(&mut self, key: &str, value: Value) -> Option<Value>;
}

impl Put for Map {
    fn put(&mut self, k: &str, value: Value) -> Option<Value> {
        self.insert(key(k), value)
    }
}

/// An integer that fits `i64` or `u64` (serde_json's `is_i64() || is_u64()`); a float is none.
pub fn is_int(value: &Value) -> bool {
    matches!(value, Value::Int(_))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_writers_are_serde_jsons_bytes() {
        let value = crate::json!({"b": [1, 2.5, "x\ty\u{1}é", null, true], "a": {}, "c": [], "n": -3});
        // serde_json 1.0.154 (preserve_order) of the same value.
        assert_eq!(to_string(&value), "{\"b\":[1,2.5,\"x\\ty\\u0001é\",null,true],\"a\":{},\"c\":[],\"n\":-3}");
        assert_eq!(
            to_string_pretty(&value),
            "{\n  \"b\": [\n    1,\n    2.5,\n    \"x\\ty\\u0001é\",\n    null,\n    true\n  ],\n  \"a\": {},\n  \"c\": [],\n  \"n\": -3\n}"
        );
    }

    #[test]
    fn a_text_is_read_strictly() {
        let value = parse("{\"z\": 1, \"a\": [true, 1.5]}").unwrap();
        assert_eq!(to_string(&value), "{\"z\":1,\"a\":[true,1.5]}");
        let refused = parse("{\"a\": 1,\n \"a\": 2}").unwrap_err();
        assert_eq!((refused.what, refused.line), (blaze_json::What::DuplicateKey, 2));
        assert!(parse("[1,]").is_err());
        assert!(parse("18446744073709551616").is_err());
    }
}
