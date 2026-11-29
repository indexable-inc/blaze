//! ast-grep, the one way toshow changes a file (AGENTS.md rule 72): each planned edit is a
//! rule for the node of one kind at one range, whose `fix` is the new text. The file's rules
//! are first queried, so an edit whose node ast-grep does not see is a wall (`unmatched`) and
//! is not sent; the rest are applied in one run.
//!
//! The JSON writer, the rule file, the match reader and the runner are tobstd's (to move into
//! `blaze_script` with tobstd's `fmt` mode deleted: one home).

use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
    time::Duration,
};

use blaze_script::{
    child::{Ended, run_logged},
    input, pyjson,
};

use crate::ToolError;
use crate::wall::Wall;

/// How long one ast-grep run may take.
const AST_GREP_LIMIT: Duration = Duration::from_secs(300);

/// A JSON value: ast-grep's rules (YAML reads JSON) and the summary.
#[derive(Debug, Clone)]
pub enum J {
    S(String),
    N(usize),
    O(Vec<(String, J)>),
}

pub fn s(text: &str) -> J {
    J::S(text.to_owned())
}

pub fn o(fields: &[(&str, J)]) -> J {
    J::O(fields.iter().map(|(k, v)| ((*k).to_owned(), v.clone())).collect())
}

impl J {
    fn write(&self, out: &mut String) {
        match self {
            J::S(text) => pyjson::string(out, text, false),
            J::N(n) => out.push_str(&n.to_string()),
            J::O(fields) => {
                out.push('{');
                for (at, (k, v)) in fields.iter().enumerate() {
                    if at > 0 {
                        out.push_str(", ");
                    }
                    pyjson::string(out, k, false);
                    out.push_str(": ");
                    v.write(out);
                }
                out.push('}');
            }
        }
    }

    pub fn text(&self) -> String {
        let mut out = String::new();
        self.write(&mut out);
        out
    }
}

/// One planned change: the node of `kind` at bytes `start..end`, its new text `fix` (written
/// as if the node began at column 0: ast-grep indents every line after the first by the
/// node's column).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Edit {
    pub kind: &'static str,
    pub start: usize,
    pub end: usize,
    pub fix: String,
    /// The replaced range runs on over the next sibling, of this kind, to this byte (a lone
    /// `#[derive(Debug)]` and the item after it, the item's text in `fix`). The query checks
    /// ast-grep's replacement ends there before anything is applied.
    pub expand: Option<(&'static str, usize)>,
}

/// `fix` for a node at column `col`: every line after the first loses `col` leading spaces,
/// which ast-grep adds back. A line with fewer (a string literal's continuation) or a blank
/// line (which would gain trailing spaces) when `col > 0` is a wall: the text would change.
pub fn deindent(fix: &str, col: usize) -> Result<String, Wall> {
    if col == 0 || !fix.contains('\n') {
        return Ok(fix.to_owned());
    }
    let pad = " ".repeat(col);
    let mut out = String::new();
    for (n, line) in fix.split('\n').enumerate() {
        if n == 0 {
            out.push_str(line);
            continue;
        }
        out.push('\n');
        match line.strip_prefix(&pad) {
            Some(rest) => out.push_str(rest),
            None => return Err(Wall::IndentedBlankLine),
        }
    }
    Ok(out)
}

/// A `$` before a capital, `_` or `$` would be read by ast-grep as a metavariable.
pub fn dollar_safe(fix: &str) -> bool {
    let b = fix.as_bytes();
    !b.windows(2).any(|w| w[0] == b'$' && (w[1].is_ascii_uppercase() || w[1] == b'_' || w[1] == b'$'))
}

/// A rule for `edit` in `text` (lines from 0, columns in characters).
fn edit_rule(id: &str, text: &str, edit: &Edit) -> Option<J> {
    let point = |at: usize| -> Option<J> {
        let before = text.get(..at)?;
        let line_start = before.rfind('\n').map_or(0, |n| n + 1);
        Some(o(&[("line", J::N(before.matches('\n').count())), ("column", J::N(before[line_start..].chars().count()))]))
    };
    let rule = o(&[("kind", s(edit.kind)), ("range", o(&[("start", point(edit.start)?), ("end", point(edit.end)?)]))]);
    let fix = match edit.expand {
        None => s(&edit.fix),
        Some((kind, _)) => o(&[("template", s(&edit.fix)), ("expandEnd", o(&[("kind", s(kind))]))]),
    };
    Some(o(&[("id", s(id)), ("language", s("rust")), ("rule", rule), ("fix", fix)]))
}

/// Runs a program under its limit in `cwd`, with this process's PATH and HOME: its standard
/// output and its error output; any status but 0 is a failure.
fn run_both(argv: &[String], cwd: &Path, tmp: &Path) -> Result<(String, String), ToolError> {
    let program = argv.first().cloned().unwrap_or_default();
    let keep = ["PATH", "HOME", "TMPDIR", "USER"];
    let env: Vec<(&str, String)> = keep.iter().filter_map(|k| std::env::var(k).ok().map(|v| (*k, v))).collect();
    let log = tmp.join("run");
    let ended = run_logged(argv, cwd, &env, &log, AST_GREP_LIMIT).map_err(|why| ToolError::Run { program: program.clone(), why })?;
    let read = |ext: &str| std::fs::read_to_string(log.with_extension(ext)).unwrap_or_default();
    match ended {
        Ended::TimedOut { after } => Err(ToolError::TimedOut { program, after }),
        Ended::Exited(m) if m.status == 0 => Ok((read("out"), read("err"))),
        Ended::Exited(m) => {
            let err = read("err");
            Err(ToolError::Failed { program, status: m.status, last: err.trim_end().rsplit('\n').next().unwrap_or("").to_owned() })
        }
    }
}

/// The rule ids ast-grep's `--json=stream` output matched: how many times, and where the
/// last match's replacement ends (its `replacementOffsets`, when it says).
fn matched_ids(out: &str) -> Result<BTreeMap<String, (usize, Option<usize>)>, ToolError> {
    let mut ids = BTreeMap::new();
    for line in out.split('\n').filter(|it| it.starts_with('{')) {
        let bad = || ToolError::Output { program: "ast-grep".to_owned(), line: line.to_owned() };
        let v = input::read(line).map_err(|_| bad())?;
        let id = v.get("ruleId").and_then(|r| r.as_str()).ok_or_else(bad)?;
        let end = v.get("replacementOffsets").and_then(|r| r.get("end")).and_then(|n| n.as_u64()).and_then(|n| usize::try_from(n).ok());
        let seen = ids.entry(id.to_owned()).or_insert((0, None));
        seen.0 += 1;
        seen.1 = end;
    }
    Ok(ids)
}

/// Applies `edits` to the file `file` (from `dir`) whose text is `text`: the edits ast-grep
/// did not see exactly once come back by index, unapplied. When the `required` edit (the
/// import the others need) is not seen, none is applied and all come back. Edits must not
/// overlap.
pub fn apply(dir: &Path, tmp: &Path, file: &str, text: &str, edits: &[Edit], required: Option<usize>) -> Result<Vec<usize>, ToolError> {
    if edits.is_empty() {
        return Ok(Vec::new());
    }
    let rules_at = |ids: &[usize]| -> Result<PathBuf, ToolError> {
        let docs: Vec<String> = ids.iter().filter_map(|n| edit_rule(&format!("e{n}"), text, &edits[*n]).map(|r| r.text())).collect();
        let path = tmp.join("rules.yml");
        std::fs::write(&path, docs.join("\n---\n") + "\n").map_err(|e| ToolError::File { path: path.display().to_string(), why: e.to_string() })?;
        Ok(path)
    };
    let all: Vec<usize> = (0..edits.len()).collect();
    let path = rules_at(&all)?;
    let argv = |extra: &str| vec!["ast-grep".to_owned(), "scan".to_owned(), "--rule".to_owned(), path.display().to_string(), extra.to_owned(), file.to_owned()];
    let (out, _) = run_both(&argv("--json=stream"), dir, tmp)?;
    let ids = matched_ids(&out)?;
    // Seen once, and an expanded edit's replacement ending where the scan said.
    let (seen, unseen): (Vec<usize>, Vec<usize>) = all.into_iter().partition(|n| match (ids.get(&format!("e{n}")), edits[*n].expand) {
        (Some((1, _)), None) => true,
        (Some((1, end)), Some((_, want))) => *end == Some(want),
        _ => false,
    });
    if seen.is_empty() || required.is_some_and(|r| unseen.contains(&r)) {
        return Ok((0..edits.len()).collect());
    }
    let path = rules_at(&seen)?;
    let argv = vec!["ast-grep".to_owned(), "scan".to_owned(), "--rule".to_owned(), path.display().to_string(), "-U".to_owned(), file.to_owned()];
    let (_, err) = run_both(&argv, dir, tmp)?;
    // ast-grep says "Applied N changes" on its error output; fewer than sent is a tool bug
    // the caller must hear of, not a quiet partial file.
    let applied = err
        .rsplit('\n')
        .find_map(|line| line.trim().strip_prefix("Applied ").and_then(|it| it.split(' ').next()).and_then(|n| n.parse::<usize>().ok()))
        .unwrap_or(0);
    if applied != seen.len() {
        return Err(ToolError::Partial { file: file.to_owned(), sent: seen.len(), applied });
    }
    Ok(unseen)
}

/// The crate's `.rs` files from `dir`, sorted; `target` is skipped and links are not followed.
pub fn rust_files(dir: &Path) -> Vec<String> {
    let mut out = Vec::new();
    let mut todo = vec![PathBuf::new()];
    // Bounded: each directory is listed once; links are not followed.
    while let Some(rel) = todo.pop() {
        let Ok(listed) = std::fs::read_dir(dir.join(&rel)) else { continue };
        for entry in listed.flatten() {
            let name = entry.file_name().to_string_lossy().into_owned();
            let path = rel.join(&name);
            let ty = entry.file_type();
            if ty.as_ref().is_ok_and(|t| t.is_dir()) && name != "target" {
                todo.push(path);
            } else if ty.is_ok_and(|t| t.is_file()) && name.ends_with(".rs") {
                out.push(path.to_string_lossy().into_owned());
            }
        }
    }
    out.sort();
    out
}
