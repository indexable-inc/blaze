//! The JSON harness reads loosely and writes as lines: the agents' own protocols (claude's stream-json, codex
//! app-server's JSON-RPC), read and written with blaze-json over blaze-data values in [`H`], and [`J`], the
//! null-tolerant path the adapters read a line by.
//!
//! What serde_json gave these places before, kept: a later duplicate key replaces an earlier one ([`LIMITS`]); a line
//! written is compact with its keys sorted ([`line`], serde_json's `to_string` of its sorted map); `v["k"]` of a missing
//! key, of a value that is no map, or `v[i]` past a list reads as nothing ([`J`]), and a number reads as a float when the
//! float holds it exactly (`as_f64` of `42`).
#![blaze::sans_io]

use blaze_data::ToValue;

use crate::proto::{H, Map, Value};

/// The bounds a line is read under: blaze-json's shipped ones, a later duplicate key replacing an earlier one (what
/// serde_json did; an agent's line is not refused for it).
pub const LIMITS: blaze_json::Limits =
    blaze_json::Limits { duplicates: blaze_json::Duplicates::LastWins, ..blaze_json::Limits::SHIPPED };

/// `text` read as one JSON value in `a`, or where and why it is not JSON.
///
/// # Errors
/// The text is not one JSON value, or passes [`LIMITS`].
pub fn read(text: &str, a: H) -> Result<Value, blaze_json::Error> {
    blaze_json::read_in(text.as_bytes(), LIMITS, a)
}

/// [`read`] of bytes (a file's): refused when they are not UTF-8.
///
/// # Errors
/// The bytes are not UTF-8, not one JSON value, or pass [`LIMITS`].
pub fn read_bytes(bytes: &[u8], a: H) -> Result<Value, blaze_json::Error> {
    blaze_json::read_in(bytes, LIMITS, a)
}

/// `v` as indented JSON, two spaces a level, keys sorted (serde_json's `to_vec_pretty` of its sorted map): a config
/// file another tool reads. Non-JSON values are described as in [`line`].
#[must_use]
pub fn pretty(v: &Value, a: H) -> String {
    render(v, blaze_json::WriteOptions::PRETTY, a)
}

/// `s` as a JSON string, quoted and escaped (serde_json's `to_string` of a `&str`; also a TOML basic string).
#[must_use]
pub fn quoted(s: &str, a: H) -> String {
    line(&Value::Text(crate::proto::text(s, a)), a)
}

/// `v` as one line of compact JSON, keys sorted: returns an error rather than
/// synthesizing a diagnostic string when `v` contains non-JSON data (bytes or a
/// nonfinite float), so persistence paths never overwrite structured records
/// with error prose.
///
/// # Errors
/// `v` cannot be serialized as JSON.
pub fn try_line(v: &Value, a: H) -> Result<String, blaze_json::WriteError<H>> {
    blaze_json::to_string_in(v, blaze_json::WriteOptions::COMPACT, a)
        .map(|text| text.as_str().to_owned())
}

/// `v` as one line of compact JSON, keys sorted: a line to an agent, or a value shown in words.
///
/// If a wire value cannot be represented in JSON (bytes or a nonfinite float),
/// return a quoted diagnostic, or `null` if the diagnostic itself cannot be encoded.
#[must_use]
pub fn line(v: &Value, a: H) -> String {
    render(v, blaze_json::WriteOptions::COMPACT, a)
}

fn render(v: &Value, options: blaze_json::WriteOptions, a: H) -> String {
    match blaze_json::to_string_in(v, options, a) {
        Ok(text) => text.as_str().to_owned(),
        Err(e) => {
            let message = Value::Text(crate::proto::text(&format!("cannot render as JSON: {e}"), a));
            blaze_json::to_string_in(&message, blaze_json::WriteOptions::COMPACT, a)
                .map_or_else(|_| "null".to_owned(), |text| text.as_str().to_owned())
        }
    }
}

/// An empty map, in `a` (serde_json's `json!({})`).
#[must_use]
pub fn empty(a: H) -> Value {
    Value::Map(Map::new_in(a))
}

/// `m[key] = v`, `v` written in `a` (serde_json's `params["key"] = json!(v)`).
pub fn put<T: ToValue<H> + ?Sized>(m: &mut Map, key: &str, v: &T, a: H) {
    m.insert(crate::proto::text(key, a), v.to_value(a));
}

/// Set `key` on `v` when `v` is a map (serde_json's `v["key"] = json!(val)`).
pub fn set<T: ToValue<H> + ?Sized>(v: &mut Value, key: &str, val: &T, a: H) {
    if let Some(m) = v.as_map_mut() {
        put(m, key, val, a);
    }
}

/// A place in a JSON value read loosely, as serde_json's `v["k"]` read it: a missing key, a key of a value that is no
/// map, an index past a list are all nothing, and every read of nothing is `None` (or empty, or false).
#[derive(Clone, Copy)]
pub struct J<'v>(pub Option<&'v Value>);

impl<'v> J<'v> {
    /// The place at `v` itself.
    #[must_use]
    pub fn of(v: &'v Value) -> Self {
        Self(Some(v))
    }

    /// The value under `key` (`v["key"]`).
    #[must_use]
    pub fn k(self, key: &str) -> Self {
        Self(self.0.and_then(|v| v.get(key)))
    }

    /// The element at `index` (`v[index]`).
    #[must_use]
    pub fn i(self, index: usize) -> Self {
        Self(self.0.and_then(|v| v.at(index)))
    }

    /// The value here, if there is one (a JSON null is one).
    #[must_use]
    pub fn get(self) -> Option<&'v Value> {
        self.0
    }

    /// The value here copied into `a`, null when there is none (serde_json's `v["k"].clone()`).
    #[must_use]
    pub fn owned(self, a: H) -> Value {
        self.0.map_or(Value::Null, |v| v.copy_in(a))
    }

    #[must_use]
    pub fn str(self) -> Option<&'v str> {
        self.0.and_then(Value::as_str)
    }

    #[must_use]
    pub fn u64(self) -> Option<u64> {
        self.0.and_then(Value::as_u64)
    }

    #[must_use]
    pub fn i64(self) -> Option<i64> {
        self.0.and_then(Value::as_i64)
    }

    #[must_use]
    pub fn f64(self) -> Option<f64> {
        self.0.and_then(Value::as_f64)
    }

    #[must_use]
    pub fn bool(self) -> Option<bool> {
        self.0.and_then(Value::as_bool)
    }

    /// The list here, empty when this is no list (serde_json's `as_array().into_iter().flatten()`).
    #[must_use]
    pub fn list(self) -> &'v [Value] {
        self.0.and_then(Value::as_list).unwrap_or(&[])
    }

    /// Each element of the list here, none when this is no list.
    pub fn items(self) -> impl DoubleEndedIterator<Item = J<'v>> + ExactSizeIterator {
        self.list().iter().map(J::of)
    }

    /// Each entry of the map here in its order, none when this is no map (serde_json's `as_object().into_iter().flatten()`;
    /// its map was sorted, so a reader must not depend on the order).
    pub fn entries(self) -> impl Iterator<Item = (&'v str, J<'v>)> {
        self.map().into_iter().flat_map(|m| m.iter().map(|(k, v)| (k, J::of(v))))
    }

    /// The value here as one line of JSON ([`line`]), `null` when there is none (serde_json's `v["k"].to_string()`).
    #[must_use]
    pub fn text(self, a: H) -> String {
        match self.0 {
            Some(v) => line(v, a),
            None => "null".to_owned(),
        }
    }

    /// Whether this is a list.
    #[must_use]
    pub fn is_list(self) -> bool {
        self.0.is_some_and(|v| v.as_list().is_some())
    }

    /// The map here, if this is one.
    #[must_use]
    pub fn map(self) -> Option<&'v Map> {
        self.0.and_then(Value::as_map)
    }

    /// Whether this is a map (serde_json's `is_object`).
    #[must_use]
    pub fn is_map(self) -> bool {
        self.map().is_some()
    }

    /// Nothing, or a JSON null (serde_json's `v["k"].is_null()` of a missing key is true).
    #[must_use]
    pub fn is_null(self) -> bool {
        self.0.map_or(true, Value::is_null)
    }

    /// Whether this is the text `s` (serde_json's `v["k"] == "s"`).
    #[must_use]
    pub fn is(self, s: &str) -> bool {
        self.str() == Some(s)
    }

    /// Whether this is the boolean `b` (serde_json's `v["k"] == true`).
    #[must_use]
    pub fn is_bool(self, b: bool) -> bool {
        self.bool() == Some(b)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn h() -> H {
        blaze_own::testing::heap().shared()
    }

    /// Reading loosely is serde_json's indexing: nothing past a missing key or a list's end, a later duplicate wins, an
    /// integer reads as the float it is, and a line comes back compact with its keys sorted.
    #[test]
    fn reads_as_serde_json_indexed() -> Result<(), blaze_json::Error> {
        let v = read(r#"{"b":{"n":42,"l":[1,"x"]},"a":true,"b2":1,"b2":2}"#, h())?;
        let j = J::of(&v);
        assert_eq!(j.k("b").k("n").u64(), Some(42));
        assert_eq!(j.k("b").k("n").f64(), Some(42.0));
        assert_eq!(j.k("b").k("l").i(1).str(), Some("x"));
        assert!(j.k("b").k("l").i(9).is_null());
        assert!(j.k("nope").k("deeper").is_null());
        assert!(j.k("a").k("x").is_null());
        assert!(j.k("a").is_bool(true));
        assert_eq!(j.k("b2").u64(), Some(2));
        assert!(j.k("nope").list().is_empty());
        assert_eq!(line(&v, h()), r#"{"a":true,"b":{"l":[1,"x"],"n":42},"b2":2}"#);
        assert!(read("not json", h()).is_err());
        Ok(())
    }
}
