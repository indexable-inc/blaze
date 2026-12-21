//! Zero-dependency strict RFC 8259 JSON parser/serializer and strict typed CLI input decoder.
//! Duplicate object keys, trailing commas, and unknown input fields are refused loudly.

use std::fmt;

#[derive(Debug, Clone, PartialEq)]
pub(crate) enum Value {
    Null,
    Bool(bool),
    Int(i64),
    Uint(u64),
    Float(f64),
    Text(String),
    List(Vec<Value>),
    Map(Map),
}

#[derive(Debug, Clone, Default, PartialEq)]
pub(crate) struct Map {
    entries: Vec<(String, Value)>,
}

impl Map {
    pub(crate) fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    pub(crate) fn get(&self, key: &str) -> Option<&Value> {
        self.entries.iter().find(|(k, _)| k == key).map(|(_, v)| v)
    }

    pub(crate) fn put(&mut self, key: &str, value: Value) {
        if let Some((_, slot)) = self.entries.iter_mut().find(|(k, _)| k == key) {
            *slot = value;
        } else {
            self.entries.push((key.to_owned(), value));
        }
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = (&str, &Value)> {
        self.entries.iter().map(|(k, v)| (k.as_str(), v))
    }
}

impl Value {
    pub(crate) fn as_str(&self) -> Option<&str> {
        match self {
            Value::Text(s) => Some(s.as_str()),
            Value::Null
            | Value::Bool(_)
            | Value::Int(_)
            | Value::Uint(_)
            | Value::Float(_)
            | Value::List(_)
            | Value::Map(_) => None,
        }
    }

    pub(crate) fn as_i64(&self) -> Option<i64> {
        match self {
            Value::Int(n) => Some(*n),
            Value::Uint(u) => i64::try_from(*u).ok(),
            Value::Null
            | Value::Bool(_)
            | Value::Float(_)
            | Value::Text(_)
            | Value::List(_)
            | Value::Map(_) => None,
        }
    }

    pub(crate) fn as_f64(&self) -> Option<f64> {
        match self {
            Value::Float(f) => f.is_finite().then_some(*f),
            Value::Int(n) => {
                let magnitude = crate::targets::score_from_bytes(&n.unsigned_abs().to_be_bytes());
                Some(if *n < 0 { -magnitude } else { magnitude })
            }
            Value::Uint(u) => Some(crate::targets::score_from_bytes(&u.to_be_bytes())),
            Value::Null | Value::Bool(_) | Value::Text(_) | Value::List(_) | Value::Map(_) => None,
        }
    }

    pub(crate) fn as_list(&self) -> Option<&[Value]> {
        match self {
            Value::List(items) => Some(items.as_slice()),
            Value::Null
            | Value::Bool(_)
            | Value::Int(_)
            | Value::Uint(_)
            | Value::Float(_)
            | Value::Text(_)
            | Value::Map(_) => None,
        }
    }

    pub(crate) fn as_map(&self) -> Option<&Map> {
        match self {
            Value::Map(m) => Some(m),
            Value::Null
            | Value::Bool(_)
            | Value::Int(_)
            | Value::Uint(_)
            | Value::Float(_)
            | Value::Text(_)
            | Value::List(_) => None,
        }
    }

    pub(crate) fn get(&self, key: &str) -> Option<&Value> {
        self.as_map().and_then(|m| m.get(key))
    }
}

pub(crate) trait ToJson {
    fn to_json(&self) -> Value;
}

impl ToJson for bool {
    fn to_json(&self) -> Value {
        Value::Bool(*self)
    }
}

impl ToJson for u64 {
    fn to_json(&self) -> Value {
        // Match parse_number's signed representation whenever the value fits.
        match i64::try_from(*self) {
            Ok(n) => Value::Int(n),
            Err(_) => Value::Uint(*self),
        }
    }
}

impl ToJson for u32 {
    fn to_json(&self) -> Value {
        Value::Int(i64::from(*self))
    }
}

impl ToJson for usize {
    fn to_json(&self) -> Value {
        u64::try_from(*self).unwrap_or(u64::MAX).to_json()
    }
}

impl ToJson for f64 {
    fn to_json(&self) -> Value {
        if self.is_finite() {
            Value::Float(*self)
        } else {
            Value::Null
        }
    }
}

impl<T: ToJson> ToJson for Option<T> {
    fn to_json(&self) -> Value {
        match self {
            Some(v) => v.to_json(),
            None => Value::Null,
        }
    }
}

impl ToJson for f32 {
    fn to_json(&self) -> Value {
        f64::from(*self).to_json()
    }
}

impl ToJson for String {
    fn to_json(&self) -> Value {
        text(self)
    }
}

pub(crate) fn text(s: &str) -> Value {
    Value::Text(s.to_owned())
}

pub(crate) fn of<T: ToJson>(x: &T) -> Value {
    x.to_json()
}

pub(crate) fn list<I: IntoIterator<Item = Value>>(items: I) -> Value {
    Value::List(items.into_iter().collect())
}

pub(crate) fn object<K: AsRef<str>, I: IntoIterator<Item = (K, Value)>>(entries: I) -> Value {
    let mut out = Map::new();
    for (k, v) in entries {
        out.put(k.as_ref(), v);
    }
    Value::Map(out)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ParseError(pub(crate) String);

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
    depth: usize,
}

impl<'a> Parser<'a> {
    fn new(raw: &'a str) -> Self {
        Self {
            bytes: raw.as_bytes(),
            pos: 0,
            depth: 0,
        }
    }

    fn err(&self, msg: &str) -> ParseError {
        ParseError(format!("{msg} at byte {}", self.pos))
    }

    fn skip_ws(&mut self) {
        while let Some(&b) = self.bytes.get(self.pos) {
            if matches!(b, b' ' | b'\t' | b'\n' | b'\r') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn next(&mut self) -> Option<u8> {
        let b = self.peek()?;
        self.pos += 1;
        Some(b)
    }

    fn parse_value(&mut self) -> Result<Value, ParseError> {
        self.skip_ws();
        let Some(b) = self.peek() else {
            return Err(self.err("unexpected end of JSON"));
        };
        match b {
            b'n' => self.parse_lit(b"null", Value::Null),
            b't' => self.parse_lit(b"true", Value::Bool(true)),
            b'f' => self.parse_lit(b"false", Value::Bool(false)),
            b'"' => self.parse_string().map(Value::Text),
            b'[' => self.parse_list(),
            b'{' => self.parse_object(),
            b'-' | b'0'..=b'9' => self.parse_number(),
            byte => Err(self.err(&format!("unexpected byte 0x{byte:02x} in JSON"))),
        }
    }

    fn parse_lit(&mut self, lit: &[u8], val: Value) -> Result<Value, ParseError> {
        if self
            .bytes
            .get(self.pos..)
            .is_some_and(|tail| tail.starts_with(lit))
        {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err(self.err("invalid JSON literal"))
        }
    }

    fn parse_hex4(&mut self) -> Result<u16, ParseError> {
        let Some(slice) = self.bytes.get(self.pos..).and_then(|tail| tail.get(..4)) else {
            return Err(self.err("truncated unicode escape"));
        };
        let mut acc: u16 = 0;
        for &b in slice {
            let digit = match b {
                b'0'..=b'9' => u16::from(b - b'0'),
                b'a'..=b'f' => u16::from(b - b'a' + 10),
                b'A'..=b'F' => u16::from(b - b'A' + 10),
                byte => return Err(self.err(&format!("invalid hex digit 0x{byte:02x}"))),
            };
            acc = (acc << 4) | digit;
        }
        self.pos += 4;
        Ok(acc)
    }

    fn parse_string(&mut self) -> Result<String, ParseError> {
        if self.next() != Some(b'"') {
            return Err(self.err("expected '\"'"));
        }
        let mut out = String::new();
        while let Some(b) = self.peek() {
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b == b'\\' {
                self.pos += 1;
                let Some(esc) = self.next() else {
                    return Err(self.err("truncated escape"));
                };
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000C}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let first = self.parse_hex4()?;
                        if (0xD800..=0xDBFF).contains(&first) {
                            if !self
                                .bytes
                                .get(self.pos..)
                                .is_some_and(|tail| tail.starts_with(b"\\u"))
                            {
                                return Err(self.err("unpaired high surrogate"));
                            }
                            self.pos += 2;
                            let second = self.parse_hex4()?;
                            if !(0xDC00..=0xDFFF).contains(&second) {
                                return Err(self.err("invalid low surrogate"));
                            }
                            let cp = 0x10000
                                + ((u32::from(first - 0xD800) << 10) | u32::from(second - 0xDC00));
                            let ch = char::from_u32(cp)
                                .ok_or_else(|| self.err("invalid unicode scalar"))?;
                            out.push(ch);
                        } else if (0xDC00..=0xDFFF).contains(&first) {
                            return Err(self.err("unpaired low surrogate"));
                        } else {
                            let ch = char::from_u32(u32::from(first))
                                .ok_or_else(|| self.err("invalid unicode scalar"))?;
                            out.push(ch);
                        }
                    }
                    byte => return Err(self.err(&format!("invalid escape byte 0x{byte:02x}"))),
                }
            } else if b < 0x20 {
                return Err(self.err("unescaped control character in string"));
            } else {
                let start = self.pos;
                while let Some(&c) = self.bytes.get(self.pos) {
                    if c == b'"' || c == b'\\' || c < 0x20 {
                        break;
                    }
                    self.pos += 1;
                }
                out.push_str(self.span(start)?);
            }
        }
        Err(self.err("unterminated JSON string"))
    }

    fn span(&self, start: usize) -> Result<&'a str, ParseError> {
        let bytes = self
            .bytes
            .get(start..self.pos)
            .ok_or_else(|| self.err("invalid JSON span"))?;
        std::str::from_utf8(bytes).map_err(|_| self.err("invalid UTF-8 in JSON"))
    }

    fn parse_number(&mut self) -> Result<Value, ParseError> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        if self.peek() == Some(b'0') {
            self.pos += 1;
        } else if self.peek().is_some_and(|b| b.is_ascii_digit()) {
            while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                self.pos += 1;
            }
        } else {
            return Err(self.err("invalid number"));
        }
        let mut is_float = false;
        if self.peek() == Some(b'.') {
            is_float = true;
            self.pos += 1;
            if !self.peek().is_some_and(|b| b.is_ascii_digit()) {
                return Err(self.err("missing fractional digits"));
            }
            while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            is_float = true;
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !self.peek().is_some_and(|b| b.is_ascii_digit()) {
                return Err(self.err("missing exponent digits"));
            }
            while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                self.pos += 1;
            }
        }
        let raw = self.span(start)?;
        if is_float {
            let f = raw.parse::<f64>().map_err(|_| self.err("invalid float"))?;
            if !f.is_finite() {
                return Err(self.err("non-finite float"));
            }
            Ok(Value::Float(f))
        } else if raw.starts_with('-') {
            raw.parse::<i64>()
                .map(Value::Int)
                .map_err(|_| self.err("integer out of range"))
        } else if let Ok(n) = raw.parse::<i64>() {
            Ok(Value::Int(n))
        } else {
            raw.parse::<u64>()
                .map(Value::Uint)
                .map_err(|_| self.err("integer out of range"))
        }
    }

    fn parse_list(&mut self) -> Result<Value, ParseError> {
        if self.depth >= 128 {
            return Err(self.err("JSON nesting limit exceeded"));
        }
        self.depth += 1;
        self.pos += 1; // '['
        self.skip_ws();
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            self.depth -= 1;
            return Ok(Value::List(items));
        }
        loop {
            items.push(self.parse_value()?);
            self.skip_ws();
            let separator = self.next();
            if separator == Some(b']') {
                self.depth -= 1;
                return Ok(Value::List(items));
            }
            if separator != Some(b',') {
                return Err(self.err("expected ',' or ']'"));
            }
        }
    }

    fn parse_object(&mut self) -> Result<Value, ParseError> {
        if self.depth >= 128 {
            return Err(self.err("JSON nesting limit exceeded"));
        }
        self.depth += 1;
        self.pos += 1; // '{'
        self.skip_ws();
        let mut map = Map::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            self.depth -= 1;
            return Ok(Value::Map(map));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            if map.get(&key).is_some() {
                return Err(self.err("duplicate JSON object key"));
            }
            self.skip_ws();
            if self.next() != Some(b':') {
                return Err(self.err("expected ':' after object key"));
            }
            let val = self.parse_value()?;
            map.entries.push((key, val));
            self.skip_ws();
            let separator = self.next();
            if separator == Some(b'}') {
                self.depth -= 1;
                return Ok(Value::Map(map));
            }
            if separator != Some(b',') {
                return Err(self.err("expected ',' or '}'"));
            }
        }
    }
}

pub(crate) fn parse(raw: &str) -> Result<Value, ParseError> {
    let mut parser = Parser::new(raw);
    let value = parser.parse_value()?;
    parser.skip_ws();
    if parser.pos != parser.bytes.len() {
        return Err(parser.err("trailing characters after JSON value"));
    }
    Ok(value)
}

fn write_escaped(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{0008}' => out.push_str("\\b"),
            '\u{000C}' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if u32::from(c) < 0x20 => out.push_str(&format!("\\u{:04x}", u32::from(c))),
            c => out.push(c),
        }
    }
    out.push('"');
}

fn newline(out: &mut String, depth: usize, pretty: bool) {
    if pretty {
        out.push('\n');
        for _ in 0..depth {
            out.push_str("  ");
        }
    }
}

fn write_value(out: &mut String, value: &Value, depth: usize, pretty: bool) {
    match value {
        Value::Null => out.push_str("null"),
        Value::Bool(true) => out.push_str("true"),
        Value::Bool(false) => out.push_str("false"),
        Value::Int(n) => out.push_str(&n.to_string()),
        Value::Uint(u) => out.push_str(&u.to_string()),
        Value::Float(f) => {
            if f.is_finite() {
                out.push_str(&format!("{f:?}"));
            } else {
                out.push_str("null");
            }
        }
        Value::Text(s) => write_escaped(out, s),
        Value::List(items) => {
            out.push('[');
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                newline(out, depth + 1, pretty);
                write_value(out, item, depth + 1, pretty);
            }
            if !items.is_empty() {
                newline(out, depth, pretty);
            }
            out.push(']');
        }
        Value::Map(map) => {
            out.push('{');
            for (i, (k, v)) in map.entries.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                newline(out, depth + 1, pretty);
                write_escaped(out, k);
                out.push(':');
                if pretty {
                    out.push(' ');
                }
                write_value(out, v, depth + 1, pretty);
            }
            if !map.entries.is_empty() {
                newline(out, depth, pretty);
            }
            out.push('}');
        }
    }
}

pub(crate) fn to_string(value: &Value) -> String {
    let mut out = String::new();
    write_value(&mut out, value, 0, false);
    out
}

pub(crate) fn to_string_pretty(value: &Value) -> String {
    let mut out = String::new();
    write_value(&mut out, value, 0, true);
    out
}

#[test]
fn truncated_escapes_and_numeric_overflow_are_errors() {
    for input in [
        r#""\uD800"#,
        r#""\uD800\uDC"#,
        "18446744073709551616",
        "1e500",
    ] {
        assert!(parse(input).is_err(), "{input}");
    }
}

#[test]
fn generated_counts_round_trip() {
    let counts = list([
        of(&0usize),
        of(&u32::MAX),
        of(&((1_u64 << 63) - 1)),
        of(&(1_u64 << 63)),
        of(&u64::MAX),
    ]);
    assert_eq!(parse(&to_string(&counts)), Ok(counts));
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct InputError(pub(crate) String);

impl fmt::Display for InputError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl From<ParseError> for String {
    fn from(error: ParseError) -> Self {
        error.0
    }
}

impl From<InputError> for String {
    fn from(error: InputError) -> Self {
        error.0
    }
}

pub(crate) struct Fields<'a> {
    given: &'a Map,
}

impl<'a> Fields<'a> {
    pub(crate) fn new(value: &'a Value, allowed: &[&str]) -> Result<Self, InputError> {
        let given = value
            .as_map()
            .ok_or_else(|| InputError("expected a JSON object".into()))?;
        let mut unknown: Vec<&str> = given
            .iter()
            .map(|(key, _)| key)
            .filter(|key| !allowed.contains(key))
            .collect();
        if !unknown.is_empty() {
            unknown.sort_unstable();
            return Err(InputError(format!(
                "unknown field(s): {} (allowed: {})",
                unknown.join(", "),
                allowed.join(", ")
            )));
        }
        Ok(Self { given })
    }

    pub(crate) fn get(&self, name: &str) -> Option<&Value> {
        self.given.get(name)
    }

    pub(crate) fn str(&self, name: &str, default: Option<&str>) -> Result<String, InputError> {
        match self.get(name) {
            None => default
                .map(str::to_owned)
                .ok_or_else(|| InputError(format!("field {name} is required"))),
            Some(value) => value.as_str().map(str::to_owned).ok_or_else(|| {
                InputError(format!("{name} must be a string, not {}", to_string(value)))
            }),
        }
    }

    pub(crate) fn str_or_null(&self, name: &str) -> Result<Option<String>, InputError> {
        match self.get(name) {
            None | Some(Value::Null) => Ok(None),
            Some(Value::Text(s)) => Ok(Some(s.clone())),
            Some(
                Value::Bool(_)
                | Value::Int(_)
                | Value::Uint(_)
                | Value::Float(_)
                | Value::List(_)
                | Value::Map(_),
            ) => Err(InputError(format!("{name} must be a string or null"))),
        }
    }

    pub(crate) fn int(&self, name: &str, default: Option<i64>) -> Result<i64, InputError> {
        match self.get(name) {
            None => default.ok_or_else(|| InputError(format!("field {name} is required"))),
            Some(v) => v.as_i64().ok_or_else(|| {
                InputError(format!("{name} must be an integer, not {}", to_string(v)))
            }),
        }
    }

    pub(crate) fn float(&self, name: &str, default: Option<f64>) -> Result<f64, InputError> {
        match self.get(name) {
            None => default.ok_or_else(|| InputError(format!("field {name} is required"))),
            Some(v) => v.as_f64().ok_or_else(|| {
                InputError(format!("{name} must be a number, not {}", to_string(v)))
            }),
        }
    }

    pub(crate) fn bool(&self, name: &str, default: Option<bool>) -> Result<bool, InputError> {
        match self.get(name) {
            None => default.ok_or_else(|| InputError(format!("field {name} is required"))),
            Some(Value::Bool(b)) => Ok(*b),
            Some(
                Value::Null
                | Value::Text(_)
                | Value::Int(_)
                | Value::Uint(_)
                | Value::Float(_)
                | Value::List(_)
                | Value::Map(_),
            ) => Err(InputError(format!("{name} must be a bool"))),
        }
    }

    pub(crate) fn one_of(
        &self,
        name: &str,
        allowed: &[&str],
        default: Option<&str>,
    ) -> Result<String, InputError> {
        let value = self.str(name, default)?;
        if allowed.contains(&value.as_str()) {
            Ok(value)
        } else {
            Err(InputError(format!(
                "{name} must be one of [{}]",
                allowed.join(", ")
            )))
        }
    }

    pub(crate) fn strs(&self, name: &str) -> Result<Vec<String>, InputError> {
        let Some(value) = self.get(name) else {
            return Ok(Vec::new());
        };
        let Some(items) = value.as_list() else {
            return Err(InputError(format!(
                "{name} must be a list, not {}",
                to_string(value)
            )));
        };
        let mut out = Vec::with_capacity(items.len());
        for (i, item) in items.iter().enumerate() {
            let Some(s) = item.as_str() else {
                return Err(InputError(format!(
                    "{name}[{i}] must be a string, not {}",
                    to_string(item)
                )));
            };
            out.push(s.to_owned());
        }
        Ok(out)
    }
}
