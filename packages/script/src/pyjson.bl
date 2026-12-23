//! JSON written as Python's `json.dumps` writes it: `", "` between items, `": "` after a key,
//! non-ASCII as `\uXXXX` unless told otherwise, a float as `repr` gives it. A generated file or
//! an error that quotes a value is then the bytes the Python script wrote.

use crate::json::Value;

/// `json.dumps(value)`.
pub fn dumps(value: &Value) -> String {
    render(value, Style::Ascii)
}

/// `json.dumps(value, sort_keys=True)`: every object's keys in code-point order.
pub fn dumps_sort_keys(value: &Value) -> String {
    render(value, Style::Sorted)
}

/// `json.dumps(value, indent=indent)`: each item on its own line, `indent` spaces deeper than
/// its holder, `","` ending all but the last, `[]` and `{}` when empty.
pub fn dumps_indent(value: &Value, indent: usize) -> String {
    render(value, Style::Indented(indent))
}

/// `json.dumps(value, ensure_ascii=False)`.
pub fn dumps_unicode(value: &Value) -> String {
    render(value, Style::Unicode)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Style {
    Ascii,
    Sorted,
    Indented(usize),
    Unicode,
    Repr,
}

impl Style {
    fn quote(self, out: &mut String, text: &str) {
        match self {
            Self::Repr => out.push_str(&crate::pyfmt::repr_str(text)),
            Self::Unicode => string(out, text, false),
            Self::Ascii | Self::Sorted | Self::Indented(_) => string(out, text, true),
        }
    }

    fn separate(self, out: &mut String, depth: usize, comma: bool) {
        if comma {
            out.push(',');
        }
        if let Self::Indented(width) = self {
            let spaces = width.checked_mul(depth).unwrap_or_else(|| crate::fail("pyjson", "indentation overflow"));
            out.push('\n');
            out.try_reserve(spaces).unwrap_or_else(|e| crate::fail("pyjson", &format!("cannot indent: {e}")));
            out.extend(std::iter::repeat_n(' ', spaces));
        } else if comma {
            out.push(' ');
        }
    }
}

/// Keep only one cursor per open container. Values constructed directly need not obey the
/// reader's depth limit. Writing into one buffer also avoids copying each subtree per ancestor.
pub(crate) fn render(value: &Value, style: Style) -> String {
    enum Cursor<'a> {
        List(&'a crate::json::List, usize),
        Map(&'a crate::json::Map, usize),
    }
    let repr = style == Style::Repr;
    let mut out = String::new();
    let mut stack = Vec::new();
    let mut next = value;
    loop {
        match next {
            Value::Null => out.push_str(if repr { "None" } else { "null" }),
            Value::Bool(true) => out.push_str(if repr { "True" } else { "true" }),
            Value::Bool(false) => out.push_str(if repr { "False" } else { "false" }),
            Value::Int(n) => out.push_str(&n.to_string()),
            Value::Float(f) if repr => out.push_str(&crate::pyfmt::float_repr(*f)),
            Value::Float(f) => out.push_str(&float(*f)),
            Value::Text(s) => style.quote(&mut out, s),
            Value::Bytes(b) if repr => out.push_str(&crate::pyfmt::repr_bytes(b)),
            Value::Bytes(_) => crate::fail("pyjson", "bytes have no JSON form"),
            Value::List(items) => {
                out.push('[');
                stack.push(Cursor::List(items, 0));
            }
            Value::Map(fields) => {
                out.push('{');
                stack.push(Cursor::Map(fields, 0));
            }
        }
        loop {
            let Some(cursor) = stack.pop() else { return out };
            let (close, count) = match cursor {
                Cursor::List(items, i) => {
                    if let Some(item) = items.get(i) {
                        stack.push(Cursor::List(items, i + 1));
                        style.separate(&mut out, stack.len(), i != 0);
                        next = item;
                        break;
                    }
                    (']', i)
                }
                Cursor::Map(fields, i) => {
                    let entry = if style == Style::Sorted { fields.sorted_at(i) } else { fields.entry_at(i) };
                    if let Some((key, item)) = entry {
                        stack.push(Cursor::Map(fields, i + 1));
                        style.separate(&mut out, stack.len(), i != 0);
                        style.quote(&mut out, key);
                        out.push_str(": ");
                        next = item;
                        break;
                    }
                    ('}', i)
                }
            };
            if count > 0 {
                style.separate(&mut out, stack.len(), false);
            }
            out.push(close);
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
            c if ascii && (!c.is_ascii() || c == '\u{7f}') => {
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
    fn deep_values_share_a_stack_safe_writer() {
        let mut value = Value::Null;
        for _ in 0..10_000 {
            value = json::list([value]);
        }
        let left = "[".repeat(10_000);
        let right = "]".repeat(10_000);
        assert_eq!(dumps(&value), format!("{left}null{right}"));
        assert_eq!(crate::pyfmt::repr(&value), format!("{left}None{right}"));
    }

    #[test]
    fn a_value_is_written_as_python_writes_it() {
        let value = json!({"a": [1, 2.5, "x\ty", null, true], "é": {"b": 1.0}});
        assert_eq!(dumps(&value), r#"{"a": [1, 2.5, "x\ty", null, true], "\u00e9": {"b": 1.0}}"#);
        assert_eq!(dumps_unicode(&value), "{\"a\": [1, 2.5, \"x\\ty\", null, true], \"é\": {\"b\": 1.0}}");
        assert_eq!(dumps(&json!("\u{1F600}\u{1}")), r#""\ud83d\ude00\u0001""#);
        assert_eq!(dumps(&json!("\u{7f}")), r#""\u007f""#);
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
