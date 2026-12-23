//! Layout knows the sample. Only the caller knows what padding costs.
type Sample = blaze_session::Sample;

pub fn render(value: &Sample, path: &str, rows: usize, aligned: bool) -> String {
    display_sample(value, path, rows, aligned, 0)
}

fn display_sample(value: Sample, path: &str, rows: usize, aligned: bool, depth: usize) -> String {
    if depth == 64 {
        return format!("1 value {path}.describe()");
    }
    match value {
        Sample::InvalidStep => "invalid sample path".to_string(),
        Sample::Unit => "()".to_string(),
        Sample::Bool(flag) => flag.to_string(),
        Sample::Number(number) => crate::escape(number.as_bytes()),
        Sample::Opaque { ty } => format!("opaque {ty}"),
        Sample::Deeper { ty } => format!("{ty} 1 value {path}.describe()"),
        Sample::Text { start, len } => fragment(start.as_bytes(), len, path, depth),
        Sample::Bytes { start, len } => fragment(start.as_slice(), len, path, depth),
        Sample::Record { name, variant, fields, private } => {
            let mut out = name.clone();
            if let Some(tag) = variant {
                out.push_str("::");
                out.push_str(tag);
            }
            if !fields.is_empty() {
                out.push_str(" {");
                for (i, field) in fields.iter().enumerate() {
                    if i > 0 { out.push_str(", "); }
                    out.push_str(&field.name);
                    out.push_str(": ");
                    let key = &field.name;
                    out.push_str(&display_sample(field.value, &format!("{path}.{key}"), usize::MAX, aligned, depth.saturating_add(1)));
                }
                out.push('}');
            }
            if private != 0 { out.push_str(&format!(" {private} private")); }
            out
        }
        Sample::List { items, len } => {
            let count = rows.min(items.len());
            let mut out = String::new();
            if count != 0 {
                let shown = &items[..count];
                if let Some(table) = table_text(shown, path, aligned, depth) {
                    out = table;
                } else {
                    out.push('[');
                    for (i, item) in shown.iter().enumerate() {
                        if i > 0 { out.push_str(", "); }
                        out.push_str(&display_sample(item, &format!("{path}[{i}]"), usize::MAX, aligned, depth.saturating_add(1)));
                    }
                    out.push(']');
                }
            }
            match len {
                Some(total) if total > count as u64 => {
                    if !out.is_empty() { out.push('\n'); }
                    let rest = total.saturating_sub(count as u64);
                    out.push_str(&format!("{rest} more {path}.skip({count})"));
                }
                Some(_) => if count == 0 { out.push_str("[]"); },
                None => {
                    if !out.is_empty() { out.push('\n'); }
                    let omitted = items.len().saturating_sub(count);
                    if omitted > 0 { out.push_str(&format!("{omitted}+ more ")); }
                    out.push_str(&format!("length unknown {path}.skip({count})"));
                }
            }
            out
        }
    }
}

fn fragment(bytes: &[u8], len: u64, path: &str, depth: usize) -> String {
    let mut text = crate::escape(bytes);
    if depth > 0 && (text.is_empty() || text.contains(char::is_whitespace) || text.contains('"')) {
        text = format!("\"{}\"", text.replace('"', "\\\"").replace('\n', "\\n"));
    }
    let count = bytes.len() as u64;
    if count < len {
        if !text.is_empty() { text.push(' '); }
        let rest = len.saturating_sub(count);
        text.push_str(&format!("{rest} bytes {path}.skip({count})"));
    }
    text
}

// Match the visible schema too. Two variants can have different columns.
fn table_text(items: &[Sample], path: &str, aligned: bool, depth: usize) -> Option<String> {
    let Sample::Record { name, variant, fields, private } = items.first()? else { return None };
    if fields.is_empty() { return None; }
    let mut widths = vec![0usize; fields.len()];
    for item in items.iter() {
        let Sample::Record { name: other, variant: tag, fields: row, private: hidden } = &item else { return None };
        if name != other || variant != tag || private != hidden || fields.len() != row.len() { return None; }
        for (i, field) in row.iter().enumerate() {
            if fields[i].name != field.name { return None; }
            if aligned {
                if let Sample::Number(n) = field.value {
                    widths[i] = widths[i].max(n.len());
                }
            }
        }
    }
    let mut out = String::new();
    if let Some(tag) = variant { out.push_str(&format!("{name}::{tag}\n")); }
    for (i, field) in fields.iter().enumerate() {
        if i > 0 { out.push(' '); }
        out.push_str(&field.name);
    }
    if *private > 0 { out.push_str(&format!(" {private} private per row")); }
    for (index, item) in items.iter().enumerate() {
        let Sample::Record { fields: row, .. } = &item else { return None };
        out.push('\n');
        for (i, field) in row.iter().enumerate() {
            if i > 0 { out.push(' '); }
            if let Sample::Number(n) = field.value {
                for _ in n.len()..widths[i] { out.push(' '); }
            }
            let key = &field.name;
            let cell = display_sample(field.value, &format!("{path}[{index}].{key}"), usize::MAX, aligned, depth.saturating_add(1));
            out.push_str(&cell.replace('\n', "\\n"));
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    fn row(n: &str) -> blaze_session::Sample {
        blaze_session::Sample::Record {
            name: "Row".to_string(), variant: None, private: 0,
            fields: vec![blaze_session::Field {
                name: "n".to_string(), value: blaze_session::Sample::Number(n.to_string()),
            }],
        }
    }

    #[test]
    fn invalid_path_is_distinct_from_a_user_record() {
        let record = blaze_session::Sample::Record {
            name: "PathError".to_string(), variant: Some("InvalidStep".to_string()), fields: vec![], private: 0,
        };
        assert_eq!(super::render(&record, "r7", 1, false), "PathError::InvalidStep");
        assert_eq!(super::render(&blaze_session::Sample::InvalidStep, "r7", 1, false), "invalid sample path");
    }

    #[test]
    fn columns_once() {
        let rows = blaze_session::Sample::List { items: vec![row("1"), row("32")], len: Some(5) };
        assert_eq!(super::render(&rows, "r7", 2, false), "n\n1\n32\n3 more r7.skip(2)");
        assert_eq!(super::render(&rows, "r7", 2, true), "n\n 1\n32\n3 more r7.skip(2)");
        assert_eq!(super::render(&rows, "r7", 0, false), "5 more r7.skip(0)");
    }

    #[test]
    fn nested_cuts_use_the_field_and_byte_offset() {
        let record = blaze_session::Sample::Record {
            name: "Item".to_string(), variant: None, private: 0,
            fields: vec![blaze_session::Field {
                name: "word".to_string(),
                value: blaze_session::Sample::Text { start: "é".to_string(), len: 4 },
            }],
        };
        assert!(super::render(&record, "r1", 2, false).contains("2 bytes r1.word.skip(2)"));
    }
}
