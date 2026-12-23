//! Lex each changed line once. Cache relative UTF-16 offsets independently
//! of the theme so recolouring and moving a suffix need no source conversion.
use std::collections::HashMap;
use std::rc::Rc;

fn language(file: &str) -> Option<blaze_highlight::Language> {
    let name = file.rsplit('/').next().unwrap_or(file);
    let ext = name.rsplit_once('.').map_or(name, |(_, e)| e);
    match ext {
        "sh" | "bash" | "zsh" | "shell" => Some(blaze_highlight::BASH),
        "rs" | "rust" => Some(blaze_highlight::RUST),
        "bl" | "blaze" => Some(blaze_highlight::BLAZE),
        "ts" | "typescript" | "mts" | "cts" | "tsx" => Some(blaze_highlight::TYPESCRIPT),
        "js" | "javascript" | "mjs" | "cjs" | "jsx" => Some(blaze_highlight::JAVASCRIPT),
        "py" | "python" => Some(blaze_highlight::PYTHON),
        "json" | "jsonc" => Some(blaze_highlight::JSON),
        _ => None,
    }
}

#[must_use]
pub fn knows(file: &str) -> bool {
    language(file).is_some()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    pub start: usize,
    pub end: usize,
    pub name: usize,
}

struct Line {
    source: String,
    after: blaze_highlight::State,
    units: usize,
    tokens: Vec<(usize, usize, &'static str)>,
}

#[derive(Default)]
struct Document {
    lines: Vec<Line>,
    rendered: Option<(Vec<String>, Rc<[Span]>)>,
}

#[derive(Default)]
pub struct Highlighter {
    documents: HashMap<String, Document>,
}

impl Highlighter {
    pub fn spans(
        &mut self,
        file: &str,
        text: &str,
        names: &[String],
    ) -> Result<Rc<[Span]>, String> {
        let Some(language) = language(file) else {
            return Err(format!(
                "Highlight {file:?}: unknown language (shell, rust, blaze, typescript, javascript, python, json)"
            ));
        };
        if self.documents.len() >= 1024 && !self.documents.contains_key(file) {
            self.documents.clear();
        }
        let doc = self.documents.entry(file.to_owned()).or_default();
        let mut changed = Vec::new();
        let range = blaze_highlight::update(
            &doc.lines,
            text,
            &|line: &Line| (line.source.as_str(), line.after),
            |source, incoming| {
                let mut tokens = Vec::new();
                let (mut byte, mut units) = (0, 0);
                let after = language.line(source, incoming, |a, b, kind| {
                    units += source[byte..a].encode_utf16().count();
                    let start = units;
                    units += source[a..b].encode_utf16().count();
                    byte = b;
                    tokens.push((start, units, kind));
                });
                units += source[byte..].encode_utf16().count();
                changed.push(Line { source: source.to_owned(), after, units, tokens });
                after
            },
        );
        if range.is_empty() && changed.is_empty() {
            if let Some((previous, spans)) = &doc.rendered {
                if previous == names {
                    return Ok(spans.clone());
                }
            }
        } else {
            doc.lines.splice(range, changed);
        }
        let mut out = Vec::new();
        let mut base = 0;
        for line in &doc.lines {
            for &(a, b, kind) in &line.tokens {
                let matched = names.iter().position(|n| n == kind).or_else(|| {
                    let (parent, _) = kind.split_once('.')?;
                    names.iter().position(|n| n == parent)
                });
                if let Some(name) = matched {
                    out.push(Span { start: base + a, end: base + b, name });
                }
            }
            base += line.units;
        }
        let spans: Rc<[Span]> = out.into();
        doc.rendered = Some((names.to_vec(), spans.clone()));
        Ok(spans)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A chat's ```rust block (its file `code.rust`) colours its keyword, function name and string by the names asked about;
    /// asked about none, nothing is coloured (a scene with no `code_ink` draws code in one ink).
    #[test]
    fn a_fenced_rust_block_gets_its_captures() -> Result<(), String> {
        let mut h = Highlighter::default();
        let names: Vec<String> = ["function", "keyword", "string"].map(str::to_owned).to_vec();
        let text = "fn reverse(s: &str) -> String { \"x\".into() }";
        let spans = h.spans("code.rust", text, &names)?;
        let named = |n: usize| spans.iter().filter(|s| s.name == n).count();
        assert!(named(0) >= 1 && named(1) >= 1 && named(2) >= 1, "{spans:?}");
        assert!(h.spans("code.rust", text, &[])?.is_empty());
        Ok(())
    }

    #[test]
    fn moving_a_suffix_preserves_utf16_offsets_and_recolours_it() -> Result<(), String> {
        let mut h = Highlighter::default();
        let names = ["keyword".to_owned()];
        let first = h.spans("a.bl", "inline\nfn f()", &names)?;
        assert_eq!(first[1], Span { start: 7, end: 9, name: 0 });
        let second = h.spans("a.bl", "// 𐐀\nfn f()", &names)?;
        assert_eq!(&*second, &[Span { start: 6, end: 8, name: 0 }]);
        let third = h.spans("a.bl", "// 𐐀\nfn f()", &["function".to_owned()])?;
        assert_eq!(&*third, &[Span { start: 9, end: 10, name: 0 }]);
        Ok(())
    }
}
