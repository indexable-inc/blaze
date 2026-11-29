//! A finding: one place a ratchet counts, as the record `advise` ranks (AGENTS.md
//! findings-are-records, rule 81; docs/v2/plan/design/std.md, "What an author that does not tire
//! can write"). Every ratchet with sites (`ambient`, `allocs`, `casts`, `clones`, `recursion`,
//! `stops`, `untyped`) answers `{"command": "findings"}` with one [`document`] on standard output;
//! scripts/src/bin/advise.rs reads them all, refines and ranks them. This module is the one home
//! of the schema both sides share.
//!
//! The document, [`SCHEMA`]:
//!
//! ```text
//! {"schema": "blaze-findings/1", "source": "<ratchet>",
//!  "kinds": [{"name", "label", "rule", "instead", "mechanical"}, ..],
//!  "findings": [{"crate", "file", "line", "kind", "detail"}, ..]}
//! ```
//!
//! sorted by crate, file, line, kind and detail, so two runs over one tree print equal bytes. A
//! finding's `kind` is one of its document's kinds' names; `detail` is what the ratchet knows of
//! the site beyond its kind (a clone's `// clone:` comment, a recursive function's name), or null.

// The module and, by the same name, the `json!` macro.
use crate::{json, json::Value};

/// The schema every ratchet's `findings` document says it is.
pub const SCHEMA: &str = "blaze-findings/1";

/// A kind of finding: its name, its label in a sentence ("bare casts"), the rule it comes
/// from, what to write instead in one line, and whether its fix is mechanical: a rewrite a tool
/// makes from the text alone, with no judgement about the program.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Kind {
    pub name: &'static str,
    pub label: &'static str,
    pub rule: &'static str,
    pub instead: &'static str,
    pub mechanical: bool,
}

/// One site: its crate (by its directory under crates/), its file from the root, its line from 1,
/// its kind's name, and what else the ratchet knows of it.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Finding {
    pub krate: String,
    pub file: String,
    pub line: usize,
    pub kind: &'static str,
    pub detail: Option<String>,
}

/// The document of `source`'s findings: `kinds` as given, `findings` sorted.
pub fn document(source: &str, kinds: &[Kind], mut findings: Vec<Finding>) -> Value {
    findings.sort();
    let kinds = json::list(kinds.iter().map(|it| {
        json!({"name": it.name, "label": it.label, "rule": it.rule, "instead": it.instead, "mechanical": it.mechanical})
    }));
    let findings = json::list(findings.iter().map(|it| {
        json!({"crate": it.krate, "file": it.file, "line": it.line, "kind": it.kind, "detail": it.detail})
    }));
    json!({"schema": SCHEMA, "source": source, "kinds": kinds, "findings": findings})
}

/// [`document`] as the one line `findings` prints: [`json::to_string`]'s compact form, the
/// bytes it was before blaze-json (no float is in it; see [`crate::json`]).
pub fn line(source: &str, kinds: &[Kind], findings: Vec<Finding>) -> String {
    json::to_string(&document(source, kinds, findings))
}

/// Prints [`line`] on standard output.
pub fn print(source: &str, kinds: &[Kind], findings: Vec<Finding>) {
    println!("{}", line(source, kinds, findings));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_document_is_the_bytes_it_always_was() {
        let kind = Kind { name: "cast", label: "bare casts", rule: "r", instead: "i \"q\"", mechanical: true };
        let found = vec![
            Finding { krate: "b".to_owned(), file: "crates/b/x.rs".to_owned(), line: 2, kind: "cast", detail: None },
            Finding { krate: "a".to_owned(), file: "crates/a/é.rs".to_owned(), line: 9, kind: "cast", detail: Some("d".to_owned()) },
        ];
        assert_eq!(
            line("casts", &[kind], found),
            "{\"schema\":\"blaze-findings/1\",\"source\":\"casts\",\"kinds\":[{\"name\":\"cast\",\"label\":\"bare casts\",\
             \"rule\":\"r\",\"instead\":\"i \\\"q\\\"\",\"mechanical\":true}],\"findings\":[{\"crate\":\"a\",\
             \"file\":\"crates/a/é.rs\",\"line\":9,\"kind\":\"cast\",\"detail\":\"d\"},{\"crate\":\"b\",\
             \"file\":\"crates/b/x.rs\",\"line\":2,\"kind\":\"cast\",\"detail\":null}]}"
        );
    }
}
