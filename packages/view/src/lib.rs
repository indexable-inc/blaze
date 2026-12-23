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
    let mut out = String::new();
    for chunk in input.utf8_chunks() {
        for ch in chunk.valid().chars() {
            if ch == '\\' {
                out.push_str("\\\\");
            } else if ch != '\n' && (ch.is_control() || matches!(ch, '\u{2028}'..='\u{202e}' | '\u{2066}'..='\u{2069}')) {
                out.extend(ch.escape_default());
            } else {
                out.push(ch);
            }
        }
        for b in chunk.invalid() {
            out.push_str(&format!("\\x{:02x}", b));
        }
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

struct Parts {
    cell: u32,
    required: Vec<String>,
    actions: Vec<String>,
    output: Vec<String>,
    values: Vec<(String, blaze_session::Sample)>,
}

impl Parts {
    fn collect(events: &[blaze_session::Event], budget: usize,
        sample: &dyn Fn(&str, &blaze_session::Ask) -> blaze_session::Sample) -> Self {
        let mut parts = Self {
            cell: events.first().map_or(0, |e| e.cell),
            required: Vec::new(), actions: Vec::new(), output: Vec::new(), values: Vec::new(),
        };
        let mut events = events.iter().peekable();
        while let Some(event) = events.next() {
            match &event.what {
                blaze_session::What::Started { .. } | blaze_session::What::Problem(_) => {}
                blaze_session::What::Edited { behavior, edit } => {
                    let label = format!("did: {} {}", line(behavior), place(&edit.at));
                    parts.actions.push(bordered(&label, &escape(edit.new.as_bytes())));
                }
                blaze_session::What::Choice { behavior, options } => {
                    parts.actions.push(format!("{}\n{}", line(behavior), fixes(options)));
                }
                blaze_session::What::Refused { touch: request, grant } => {
                    parts.actions.push(format!("--grant {} for {}", line(grant), touch(request)));
                }
                blaze_session::What::Touched(t) => parts.required.push(touch(t)),
                blaze_session::What::Ended { how, .. } => parts.required.push(ending(how)),
                blaze_session::What::Output { stream, at, bytes } => {
                    let label = format!("{:?} {}", stream, at);
                    // A session can split a character or a fence across events.
                    let mut data = bytes.clone();
                    while let Some(next) = events.peek() {
                        let blaze_session::What::Output { stream: s, at: offset, bytes: more } = &next.what
                            else { break };
                        if s != stream || at.checked_add(data.len() as u64) != Some(*offset) {
                            break;
                        }
                        data.extend_from_slice(more);
                        events.next();
                    }
                    parts.output.push(bordered(&label, &escape(&data)));
                }
                blaze_session::What::Value { name, sample: start, .. } => {
                    let ask = blaze_session::Ask {
                        path: Vec::new(), skip: 0, items: budget.min(u32::MAX as usize) as u32,
                        text: budget.saturating_mul(4).min(u32::MAX as usize) as u32, depth: 8,
                    };
                    let expand = match start {
                        blaze_session::Sample::Deeper { .. } => true,
                        blaze_session::Sample::List { items, len: Some(len) } =>
                            items.len() < budget && (items.len() as u64) < len,
                        blaze_session::Sample::Text { start, len } =>
                            start.len() < ask.text as usize && (start.len() as u64) < len,
                        blaze_session::Sample::Bytes { start, len } =>
                            start.len() < ask.text as usize && (start.len() as u64) < len,
                        blaze_session::Sample::InvalidStep |
                        blaze_session::Sample::Unit | blaze_session::Sample::Bool(_) |
                        blaze_session::Sample::Number(_) | blaze_session::Sample::Opaque { .. } |
                        blaze_session::Sample::Record { .. } | blaze_session::Sample::List { len: None, .. } => false,
                    };
                    let value = if expand { sample(name, &ask) } else { start.clone() };
                    parts.values.push((line(name), value));
                }
            }
        }
        parts
    }

    fn notice(self, omitted: usize, shown: usize) -> String {
        format!("{} more cell({}).parts().skip({})", omitted, self.cell, shown)
    }

    fn compose(self, shown: usize, rows: usize, aligned: bool) -> String {
        let mut lines = Vec::new();
        lines.extend(self.actions.iter().take(shown).cloned());
        let n = shown.saturating_sub(self.actions.len());
        for (name, value) in self.values.iter().take(n) {
            lines.push(bordered(name, &layout::render(value, name, rows, aligned)));
        }
        lines.extend(self.output.iter().take(n.saturating_sub(self.values.len())).cloned());
        let omitted = self.len().saturating_sub(shown);
        if omitted != 0 {
            lines.push(self.notice(omitted, shown));
        }
        lines.extend(self.required.iter().cloned());
        lines.join("\n")
    }

    fn len(self) -> usize {
        self.actions.len().saturating_add(self.values.len()).saturating_add(self.output.len())
    }
}

impl View {
    pub fn new(budget: usize, count: fn(&str) -> usize) -> Self {
        Self { budget, count, told: Vec::new() }
    }

    /// A complete cell reports a fresh set of diagnostics, possibly empty.
    /// A stopped or crashed cell can't establish that a problem is gone.
    pub fn show(mut self, events: &[blaze_session::Event],
        sample: &dyn Fn(&str, &blaze_session::Ask) -> blaze_session::Sample,
        files: &dyn Fn(&str) -> Option<String>) -> Reply {
        let mut parts = Parts::collect(events, self.budget, sample);
        let complete = events.iter().any(|e| matches!(&e.what,
            blaze_session::What::Ended { how: blaze_session::Ending::Done |
                blaze_session::Ending::Refused | blaze_session::Ending::Panicked { .. } |
                blaze_session::Ending::Failed { .. }, .. }));
        let previous = if complete { self.told.as_slice() } else { &[] };
        let report = problems::compare(events, previous, files);
        let first = parts.actions.len();
        parts.actions.extend(move report.lines);
        let (reply, shown) = self.fit(&parts);
        if complete && shown > first {
            let summary = usize::from(!self.told.is_empty());
            let visible = shown.saturating_sub(first).saturating_sub(summary);
            self.told = report.retained;
            self.told.extend(report.added.into_iter().take(visible));
        }
        reply
    }

    fn fit(self, parts: &Parts) -> (Reply, usize) {
        let total = parts.len();
        let full = parts.compose(total, usize::MAX, false);
        let mut shown = total;
        let mut rows = usize::MAX;
        let mut text = full;
        if (self.count)(&text) > self.budget {
            let minimum = parts.compose(0, 0, false);
            if (self.count)(&minimum) > self.budget {
                let overflow = if total == 0 { None } else { Some(parts.notice(total, 0)) };
                return (Reply { text: parts.required.join("\n"), overflow }, 0);
            }
            // Test complete strings. Token counts need not add across joins.
            shown = largest(total, &|k| (self.count)(&parts.compose(k, 0, false)) <= self.budget);
            let mut longest = 0usize;
            for (_, value) in parts.values.iter().take(shown.saturating_sub(parts.actions.len())) {
                if let blaze_session::Sample::List { items, .. } = value {
                    longest = longest.max(items.len());
                }
            }
            rows = largest(longest, &|k| (self.count)(&parts.compose(shown, k, false)) <= self.budget);
            text = parts.compose(shown, rows, false);
        }
        if shown > parts.actions.len() {
            let aligned = parts.compose(shown, rows, true);
            if (self.count)(&aligned) <= (self.count)(&text) {
                text = aligned;
            }
        }
        (Reply { text, overflow: None }, shown)
    }
}

// Zero already fits. A nonmonotone tokenizer can leave slack but cannot
// invalidate a prefix that was actually measured.
fn largest(limit: usize, fits: &dyn Fn(usize) -> bool) -> usize {
    let mut lo = 0usize;
    let mut hi = limit;
    while lo < hi {
        let mid = lo.saturating_add(hi.saturating_sub(lo).div_ceil(2));
        if fits(mid) { lo = mid; } else { hi = mid.saturating_sub(1); }
    }
    lo
}

#[cfg(test)]
mod recordings;
