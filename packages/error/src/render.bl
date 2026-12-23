//! Stream the same metadata and reachable trail into either boundary format.

use core::fmt::{self, Write};

use super::{ErrorMeta, ErrorTrail, FieldValue, FieldVisitor, Retry, TrailField, TrailId};

fn decimal_digit(rem: u64) -> char {
    match rem {
        0 => '0',
        1 => '1',
        2 => '2',
        3 => '3',
        4 => '4',
        5 => '5',
        6 => '6',
        7 => '7',
        8 => '8',
        9.. => '9',
    }
}

fn write_u64<W: Write + ?Sized>(out: &mut W, mut value: u64) -> fmt::Result {
    // Fill backwards, including one digit for zero. A u64 needs at most 20 digits.
    let mut digits = ['0'; 20];
    let mut pos = digits.len();
    loop {
        pos = pos.checked_sub(1).ok_or(fmt::Error)?;
        *digits.get_mut(pos).ok_or(fmt::Error)? = decimal_digit(value % 10);
        value /= 10;
        if value == 0 {
            break;
        }
    }
    for &ch in &digits[pos..] {
        out.write_char(ch)?;
    }
    Ok(())
}

fn write_i64<W: Write + ?Sized>(out: &mut W, value: i64) -> fmt::Result {
    if value < 0 {
        out.write_char('-')?;
    }
    write_u64(out, value.unsigned_abs())
}

fn quoted<W: Write + ?Sized>(out: &mut W, text: &str) -> fmt::Result {
    out.write_char('"')?;
    for ch in text.chars() {
        // String debug escaping leaves apostrophes literal inside double quotes.
        if ch == '\'' {
            out.write_char(ch)?;
        } else {
            ch.escape_debug().try_for_each(|c| out.write_char(c))?;
        }
    }
    out.write_char('"')
}

fn escaped<W: Write + ?Sized>(out: &mut W, text: &str) -> fmt::Result {
    text.escape_debug().try_for_each(|c| out.write_char(c))
}

struct Agent<'a, W: ?Sized>(&'a mut W);

impl<W: Write + ?Sized> FieldVisitor for Agent<'_, W> {
    fn field(&mut self, field: TrailField) -> fmt::Result {
        let out = &mut *self.0;
        out.write_str(" {key: ")?;
        quoted(out, field.key)?;
        out.write_str(" type: ")?;
        match field.value {
            FieldValue::Text(value) => {
                out.write_str("text value: ")?;
                quoted(out, value)
            }
            FieldValue::U64(value) => {
                out.write_str("u64 value: ")?;
                write_u64(out, value)
            }
            FieldValue::I64(value) => {
                out.write_str("i64 value: ")?;
                write_i64(out, value)
            }
            FieldValue::Bool(value) => {
                out.write_str("bool value: ")?;
                out.write_str(if value { "true" } else { "false" })
            }
            FieldValue::Redacted => out.write_str("redacted value: \"[REDACTED]\""),
        }?;
        out.write_char('}')
    }
}

/// Write one Blaze Tab map. Field lists preserve duplicate keys and their types.
/// Frame IDs refer to rows in the flat trail, with zero denoting no parent.
/// A rewound root leaves the trail empty and names the missing ID in `trail_stale`.
pub fn render_agent<E: ErrorMeta + ?Sized, W: Write + ?Sized, const N: usize>(
    err: &E,
    trail_id: TrailId,
    trail: &ErrorTrail<N>,
    out: &mut W,
) -> fmt::Result {
    let fault = err.fault();
    out.write_str("{error: ")?;
    quoted(out, err.error_name())?;
    out.write_str(" summary: ")?;
    quoted(out, err.summary())?;
    out.write_str(" fault: ")?;
    out.write_str(fault.as_str())?;
    out.write_str(" http_status: ")?;
    write_u64(out, u64::from(fault.http_status()))?;
    out.write_str(" exit_code: ")?;
    write_u64(out, u64::from(fault.exit_code()))?;
    out.write_str(" retry: ")?;
    match err.retry() {
        Retry::No => out.write_str("no"),
        Retry::Immediate => out.write_str("immediate"),
        Retry::AfterMs(ms) => {
            out.write_str("after_ms retry_ms: ")?;
            write_u64(out, ms)
        }
    }?;
    out.write_str(" fields: [")?;
    err.visit_fields(&mut Agent(&mut *out))?;
    out.write_char(']')?;
    if let Some(fix) = err.fix() {
        out.write_str(" fix: {summary: ")?;
        quoted(out, fix.summary)?;
        for (key, value) in [
            ("replacement", fix.replacement),
            ("expected", fix.expected),
            ("found", fix.found),
        ] {
            if let Some(text) = value {
                out.write_char(' ')?;
                out.write_str(key)?;
                out.write_str(": ")?;
                quoted(out, text)?;
            }
        }
        out.write_char('}')?;
    }
    out.write_str(" trail_id: ")?;
    write_u64(out, u64::from(trail_id.0))?;
    out.write_str(" trail: [")?;
    let walk = trail.walk(trail_id, |id, frame| {
        out.write_str(" {id: ")?;
        write_u64(out, u64::from(id.0))?;
        out.write_str(" parent: ")?;
        write_u64(out, u64::from(frame.parent.0))?;
        out.write_str(" children: [")?;
        for (index, child) in frame.children.iter().enumerate() {
            if index != 0 {
                out.write_char(' ')?;
            }
            write_u64(out, u64::from(child.0))?;
        }
        out.write_str("] operation: ")?;
        quoted(out, frame.operation)?;
        out.write_str(" file: ")?;
        quoted(out, frame.location.file())?;
        out.write_str(" line: ")?;
        write_u64(out, u64::from(frame.location.line()))?;
        out.write_str(" column: ")?;
        write_u64(out, u64::from(frame.location.column()))?;
        out.write_str(" fields: [")?;
        for field in frame.fields {
            Agent(&mut *out).field(*field)?;
        }
        out.write_str("]}")
    });
    match walk {
        Some(result) => {
            result?;
            out.write_str("]}\n")
        }
        None => {
            out.write_str("] trail_stale: ")?;
            write_u64(out, u64::from(trail_id.0))?;
            out.write_str("}\n")
        }
    }
}

struct Human<'a, W: ?Sized>(&'a mut W);

impl<W: Write + ?Sized> FieldVisitor for Human<'_, W> {
    fn field(&mut self, field: TrailField) -> fmt::Result {
        let out = &mut *self.0;
        out.write_str("  ")?;
        let mut padding = 14_usize;
        for ch in field.key.escape_debug() {
            out.write_char(ch)?;
            padding = padding.saturating_sub(1);
        }
        for _ in 0..padding {
            out.write_char(' ')?;
        }
        out.write_char(' ')?;
        match field.value {
            FieldValue::Text(value) => escaped(out, value),
            FieldValue::U64(value) => write_u64(out, value),
            FieldValue::I64(value) => write_i64(out, value),
            FieldValue::Bool(value) => out.write_str(if value { "true" } else { "false" }),
            FieldValue::Redacted => out.write_str("[REDACTED]"),
        }?;
        out.write_char('\n')
    }
}

/// Write a compact diagnostic card. Shared causes appear once and are referenced
/// by their frame number from every operation that depends on them.
pub fn render_human<E: ErrorMeta + ?Sized, W: Write + ?Sized, const N: usize>(
    err: &E,
    trail_id: TrailId,
    trail: &ErrorTrail<N>,
    out: &mut W,
) -> fmt::Result {
    let fault = err.fault();
    let name = err.error_name();
    let summary = err.summary();
    escaped(out, name)?;
    out.write_str(" [")?;
    out.write_str(fault.as_str())?;
    out.write_str("]\n")?;
    if summary != name {
        out.write_str("  ")?;
        escaped(out, summary)?;
        out.write_char('\n')?;
    }
    out.write_str("  HTTP           ")?;
    write_u64(out, u64::from(fault.http_status()))?;
    out.write_str("    Exit ")?;
    write_u64(out, u64::from(fault.exit_code()))?;
    out.write_str("\n  Retry          ")?;
    match err.retry() {
        Retry::No => out.write_str("no\n"),
        Retry::Immediate => out.write_str("immediately\n"),
        Retry::AfterMs(ms) => {
            out.write_str("after ")?;
            write_u64(out, ms)?;
            out.write_str(" ms\n")
        }
    }?;
    err.visit_fields(&mut Human(&mut *out))?;
    if let Some(fix) = err.fix() {
        for (key, value) in [
            ("Fix", Some(fix.summary)),
            ("Replacement", fix.replacement),
            ("Expected", fix.expected),
            ("Found", fix.found),
        ] {
            if let Some(text) = value {
                Human(&mut *out).field(TrailField::new(key, FieldValue::Text(text)))?;
            }
        }
    }
    let walk = trail.walk(trail_id, |id, frame| -> fmt::Result {
        if id == trail_id {
            out.write_str("Trail #")?;
            write_u64(out, u64::from(id.0))?;
            out.write_char('\n')?;
        }
        out.write_str("  #")?;
        write_u64(out, u64::from(id.0))?;
        out.write_char(' ')?;
        escaped(out, frame.operation)?;
        out.write_str(" at ")?;
        escaped(out, frame.location.file())?;
        out.write_char(':')?;
        write_u64(out, u64::from(frame.location.line()))?;
        out.write_char(':')?;
        write_u64(out, u64::from(frame.location.column()))?;
        out.write_char('\n')?;
        if frame.parent != TrailId::NONE {
            out.write_str("  Parent         #")?;
            write_u64(out, u64::from(frame.parent.0))?;
            out.write_char('\n')?;
        }
        if !frame.children.is_empty() {
            out.write_str("  Children      ")?;
            for child in frame.children {
                out.write_str(" #")?;
                write_u64(out, u64::from(child.0))?;
            }
            out.write_char('\n')?;
        }
        for field in frame.fields {
            Human(&mut *out).field(*field)?;
        }
        Ok(())
    });
    match walk {
        Some(result) => result,
        None => {
            out.write_str("  trail unavailable (#")?;
            write_u64(out, u64::from(trail_id.0))?;
            out.write_str(")\n")
        }
    }
}
