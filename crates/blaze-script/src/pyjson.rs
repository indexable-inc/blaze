//! JSON written as Python's `json.dumps` writes it: `", "` between items, `": "` after a key,
//! non-ASCII as `\uXXXX` unless told otherwise, a float as `repr` gives it. A generated file or
//! an error that quotes a value is then the bytes the Python script wrote.

use crate::json::Value;

/// `json.dumps(value)`.
pub fn dumps(value: &Value) -> String {
    let mut out = String::new();
    write(&mut out, value, true, false);
    out
}

/// `json.dumps(value, sort_keys=True)`: every object's keys in code-point order.
pub fn dumps_sort_keys(value: &Value) -> String {
    let mut out = String::new();
    write(&mut out, value, true, true);
    out
}

/// `json.dumps(value, indent=indent)`: each item on its own line, `indent` spaces deeper than
/// its holder, `","` ending all but the last, `[]` and `{}` when empty.
pub fn dumps_indent(value: &Value, indent: usize) -> String {
    let mut out = String::new();
    write_indented(&mut out, value, indent, 0);
    out
}

fn write_indented(out: &mut String, value: &Value, indent: usize, depth: usize) {
    let items: Vec<(Option<&str>, &Value)> = match value {
        Value::List(items) if !items.is_empty() => items.iter().map(|it| (None, it)).collect(),
        Value::Map(fields) if !fields.is_empty() => fields.iter().map(|(k, v)| (Some(k), v)).collect(),
        other => return write(out, other, true, false),
    };
    let (open, close) = if matches!(value, Value::List(_)) { ('[', ']') } else { ('{', '}') };
    let inner = " ".repeat(indent * (depth + 1));
    out.push(open);
    for (i, (key, item)) in items.into_iter().enumerate() {
        out.push_str(if i > 0 { ",\n" } else { "\n" });
        out.push_str(&inner);
        if let Some(key) = key {
            string(out, key, true);
            out.push_str(": ");
        }
        write_indented(out, item, indent, depth + 1);
    }
    out.push('\n');
    out.push_str(&" ".repeat(indent * depth));
    out.push(close);
}

/// `json.dumps(value, ensure_ascii=False)`.
pub fn dumps_unicode(value: &Value) -> String {
    let mut out = String::new();
    write(&mut out, value, false, false);
    out
}

fn write(out: &mut String, value: &Value, ascii: bool, sort_keys: bool) {
    match value {
        Value::Null => out.push_str("null"),
        Value::Bool(true) => out.push_str("true"),
        Value::Bool(false) => out.push_str("false"),
        Value::Int(n) => out.push_str(&n.to_string()),
        Value::Float(f) => out.push_str(&float(*f)),
        Value::Text(s) => string(out, s, ascii),
        // `json.dumps` of `bytes` raises; no JSON read or built by a script holds them.
        Value::Bytes(b) => crate::fail("pyjson", &format!("bytes have no JSON form: {}", crate::pyfmt::repr_bytes(b))),
        Value::List(items) => {
            out.push('[');
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                write(out, item, ascii, sort_keys);
            }
            out.push(']');
        }
        Value::Map(fields) => {
            let entries: Vec<(&str, &Value)> = if sort_keys { fields.sorted().collect() } else { fields.iter().collect() };
            out.push('{');
            for (i, (key, item)) in entries.into_iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                string(out, key, ascii);
                out.push_str(": ");
                write(out, item, ascii, sort_keys);
            }
            out.push('}');
        }
    }
}

/// A string as `json.dumps` quotes it.
pub fn string(out: &mut String, s: &str, ascii: bool) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c if ascii && !c.is_ascii() => {
                let mut units = [0u16; 2];
                for unit in c.encode_utf16(&mut units) {
                    out.push_str(&format!("\\u{unit:04x}"));
                }
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

/// A float as Python's `repr`: the shortest digits that read back, `1.0` for a whole number, and
/// an exponent with a sign and at least two digits (`1e-05`, `1e+16`).
pub fn float(f: f64) -> String {
    if f.is_nan() {
        return "NaN".to_owned();
    }
    if f.is_infinite() {
        return if f > 0.0 { "Infinity".to_owned() } else { "-Infinity".to_owned() };
    }
    let shown = format!("{f:?}");
    match shown.split_once('e') {
        None => shown,
        Some((mantissa, exponent)) => {
            let (sign, digits) = match exponent.strip_prefix('-') {
                Some(digits) => ('-', digits),
                None => ('+', exponent),
            };
            // Python writes `1e-05` where Rust writes `1.0e-5` or `1e-5`.
            let mantissa = mantissa.strip_suffix(".0").unwrap_or(mantissa);
            format!("{mantissa}e{sign}{digits:0>2}")
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::json;

    #[test]
    fn a_value_is_written_as_python_writes_it() {
        let value = json!({"a": [1, 2.5, "x\ty", null, true], "é": {"b": 1.0}});
        assert_eq!(dumps(&value), r#"{"a": [1, 2.5, "x\ty", null, true], "\u00e9": {"b": 1.0}}"#);
        assert_eq!(dumps_unicode(&value), "{\"a\": [1, 2.5, \"x\\ty\", null, true], \"é\": {\"b\": 1.0}}");
        assert_eq!(dumps(&json!("\u{1F600}\u{1}")), r#""\ud83d\ude00\u0001""#);
    }

    #[test]
    fn an_indented_value_is_written_as_python_writes_it() {
        let value = json!({"changed": ["a", "é"], "dependents": [], "all": false, "elsewhere": 1,
            "n": {"x": {}, "y": [[1, 2.5]]}});
        // json.dumps(value, indent=1) in Python 3.13.
        let said = "{\n \"changed\": [\n  \"a\",\n  \"\\u00e9\"\n ],\n \"dependents\": [],\n \"all\": false,\n \
            \"elsewhere\": 1,\n \"n\": {\n  \"x\": {},\n  \"y\": [\n   [\n    1,\n    2.5\n   ]\n  ]\n }\n}";
        assert_eq!(dumps_indent(&value, 1), said);
        assert_eq!(dumps_indent(&json!([]), 1), "[]");
        assert_eq!(dumps_sort_keys(&json!({"b": 1, "a": {"d": 2, "c": [1]}})), r#"{"a": {"c": [1], "d": 2}, "b": 1}"#);
    }

    #[test]
    fn a_float_is_pythons_repr() {
        assert_eq!(float(1.0), "1.0");
        assert_eq!(float(0.1), "0.1");
        assert_eq!(float(1e-5), "1e-05");
        assert_eq!(float(1.5e-7), "1.5e-07");
        assert_eq!(float(1e16), "1e+16");
        assert_eq!(float(1e15), "1000000000000000.0");
        assert_eq!(float(0.0001), "0.0001");
    }
}
