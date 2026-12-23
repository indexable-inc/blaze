//! One View per reader. Feed one complete cell at a time, in session order.
mod layout;
mod problems;
pub mod reader;

pub struct View {
    pub budget: usize,
    pub count: fn(&str) -> usize,
    told: Vec<problems::Key>,
}

#[derive(Debug, PartialEq)]
pub struct Reply {
    pub text: String,
    /// A transport must surface this separately if even the cut notice did
    /// not fit alongside the effects and ending.
    pub overflow: Option<String>,
}

fn line(text: &str) -> String {
    escape(text.as_bytes()).replace('\n', "\\n")
}

fn place(at: &blaze_session::Place) -> String {
    let name = match &at.source {
        blaze_session::Source::Cell(n) => format!("cell {}", n),
        blaze_session::Source::File(path) => line(path),
    };
    format!("{}:{}", name, at.line)
}

fn touch(t: &blaze_session::Touch) -> String {
    format!("{:?} {}", t.act, line(&t.target))
}

fn ending(how: &blaze_session::Ending) -> String {
    match how {
        blaze_session::Ending::Done => "done".into(),
        blaze_session::Ending::Refused => "refused".into(),
        blaze_session::Ending::Failed { ty, message } => format!("failed {} {}", line(ty), line(message)),
        blaze_session::Ending::Panicked { message, at } => {
            let mut result = format!("panic {}", line(message));
            if let Some(p) = at {
                result.push_str(&format!(" at {}", place(p)));
            }
            result
        }
        blaze_session::Ending::Stopped { limit } => format!("stopped {:?}", limit),
        blaze_session::Ending::Crashed { signal: Some(n) } => format!("crashed signal {}", n),
        blaze_session::Ending::Crashed { signal: None } => "crashed".into(),
    }
}

// Preserve each malformed byte. U+FFFD could itself be program output.
fn escape(input: &[u8]) -> String {
    let mut bytes = input;
    let mut out = String::new();
    while !bytes.is_empty() {
        let (valid, bad) = match core::str::from_utf8(bytes) {
            Ok(s) => (s, 0),
            Err(e) => {
                let n = e.valid_up_to();
                (core::str::from_utf8(&bytes[..n]).unwrap_or_default(), e.error_len().unwrap_or(bytes.len().saturating_sub(n)))
            }
        };
        for ch in valid.chars() {
            if ch == '\\' {
                out.push_str("\\\\");
            } else if ch != '\n' && (ch.is_control() || matches!(ch, '\u{2028}'..='\u{202e}' | '\u{2066}'..='\u{2069}')) {
                out.extend(ch.escape_default());
            } else {
                out.push(ch);
            }
        }
        bytes = &bytes[valid.len()..];
        for b in &bytes[..bad] {
            out.push_str(&format!("\\x{:02x}", b));
        }
        bytes = &bytes[bad..];
    }
    out
}

fn bordered(label: &str, data: &str) -> String {
    let mut width = 3;
    let mut run = 0usize;
    for b in data.bytes() {
        if b == b'`' {
            run = run.saturating_add(1);
            width = width.max(run.saturating_add(1));
        } else {
            run = 0;
        }
    }
    let fence = "`".repeat(width);
    format!("{}\n{}\n{}\n{}", label, fence, data, fence)
}

fn fixes(options: &[blaze_session::Fix]) -> String {
    let mut lines = Vec::new();
    for (i, fix) in options.iter().enumerate() {
        lines.push(format!("accept({}) {} ({} left, {} new)", i.saturating_add(1), line(&fix.says), fix.leaves, fix.adds));
        for edit in &fix.edits {
            lines.push(bordered(&place(&edit.at), &escape(edit.new.as_bytes())));
        }
    }
    lines.join("\n")
}
