#[derive(Clone, PartialEq)]
pub struct Key {
    code: Option<String>,
    message: String,
    context: String,
    file: Option<String>,
}

pub struct Report {
    pub retained: Vec<Key>,
    pub added: Vec<Key>,
    pub lines: Vec<String>,
}

fn context(text: &str, at: &blaze_session::Place) -> String {
    let Some(before) = text.get(..at.start as usize) else { return String::new() };
    let Some(after) = text.get(at.end as usize..) else { return String::new() };
    let left = before.rfind('\n').map_or(0, |i| i.saturating_add(1));
    let right = after.find('\n').map_or(text.len(), |i| (at.end as usize).saturating_add(i));
    text.get(left..right).unwrap_or_default().trim().to_owned()
}

fn diagnostic(p: &blaze_session::Problem, children: usize) -> String {
    let mut lines = Vec::new();
    if !p.fixes.is_empty() {
        lines.push(crate::fixes(&p.fixes));
    }
    let mut title = format!("{:?}", p.level);
    if let Some(code) = &p.code {
        title.push_str(&format!(" {}", crate::line(code)));
    }
    lines.push(format!("{} {} {}", title, crate::place(&p.at), crate::line(&p.message)));
    if children > 0 {
        lines.push(format!("{} caused by this", children));
    }
    for note in &p.also {
        lines.push(format!("{} {}", crate::place(&note.at), crate::line(&note.text)));
    }
    lines.join("\n")
}

pub fn compare(
    events: &[blaze_session::Event],
    old: &[Key],
    files: &dyn Fn(&str) -> Option<String>,
) -> Report {
    let mut roots: Vec<&blaze_session::Problem> = Vec::new();
    let mut counts: Vec<usize> = Vec::new();
    let mut owners: Vec<(u64, usize)> = Vec::new();
    for event in events {
        if let blaze_session::What::Problem(p) = &event.what {
            // Every descendant inherits its parent's root.
            let parent = p.because.and_then(|seq| owners.binary_search_by_key(&seq, |pair| pair.0).ok());
            let root = if let Some(index) = parent {
                let index = owners[index].1;
                counts[index] = counts[index].saturating_add(1);
                index
            } else {
                let index = roots.len();
                roots.push(p);
                counts.push(0usize);
                index
            };
            owners.push((event.seq, root));
        }
    }

    let mut remaining = old.to_vec();
    let mut retained = Vec::new();
    let mut added = Vec::new();
    let mut lines = Vec::new();
    let mut stay = 0usize;
    for (p, children) in roots.into_iter().zip(move counts) {
        let (file, text) = match &p.at.source {
            blaze_session::Source::Cell(n) => {
                let source = events.iter().find_map(|e| {
                    if let blaze_session::What::Started { source, .. } = &e.what {
                        if e.cell == *n {
                            return Some(context(source, &p.at));
                        }
                    }
                    None
                });
                (None, source.unwrap_or_default())
            }
            blaze_session::Source::File(path) => {
                (Some(path.clone()), files(path).map(|s| context(&s, &p.at)).unwrap_or_default())
            }
        };
        let key = Key { code: p.code.clone(), message: p.message.clone(), context: text, file };
        if let Some(index) = remaining.iter().position(|k| k == &key) {
            remaining.swap_remove(index);
            stay = stay.saturating_add(1);
            retained.push(move key);
        } else {
            lines.push(diagnostic(p, children));
            added.push(move key);
        }
    }
    if !old.is_empty() {
        lines.insert(0, format!("{} new, {} gone, {} stay", lines.len(), remaining.len(), stay));
    }
    Report { retained, added, lines }
}
