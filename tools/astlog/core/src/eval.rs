//! The tree-sitter corpus as the engine's fact source.
//!
//! `match` atoms are materialized once into rows (one row per tree-sitter query match, one
//! column per `@capture`) when the source is made; the engine joins them. Every value is a syntax
//! node or a piece of text derived from one, so the universe is finite and evaluation terminates.

use std::alloc::Global;
use core::cell::Cell;
use core::ops::{ControlFlow, Range};
use std::borrow::Cow;

use ast_merge_langs::Lang;
use astlog_engine::{BodyAtom, Facts, Row};
use blaze_hash::HashMap;
use tree_sitter::StreamingIterator as _;

use crate::corpus::{Corpus, NodeRef, Value};
use crate::error::{Error, SourceError};
use crate::program::{Atom, MatchAtom, Program, TreeSitter};

#[derive(Debug, PartialEq, Eq, Hash)]
struct MatchKey<'a> {
    lang: Lang,
    query: &'a str,
}

/// Shared across all queries, including repeated source probes during joins.
struct QueryBudget {
    steps: Cell<usize>,
    cells: Cell<usize>,
}

impl QueryBudget {
    const STEPS: usize = 100_000_000;
    const CELLS: usize = 8_000_000;

    fn new() -> Self {
        Self { steps: Cell::new(Self::STEPS), cells: Cell::new(Self::CELLS) }
    }

    fn spend(&self, line: usize, steps: usize) -> Result<(), Error> {
        self.steps.set(self.steps.get().checked_sub(steps).ok_or(Error::Limit {
            line,
            resource: "tree-sitter query work",
            cap: Self::STEPS,
        })?);
        Ok(())
    }

    fn row(&self, line: usize, columns: usize) -> Result<(), Error> {
        // Include the row header even for a match with no captures.
        let cells = columns.saturating_add(1);
        self.cells.set(self.cells.get().checked_sub(cells).ok_or(Error::Limit {
            line,
            resource: "tree-sitter query row storage",
            cap: Self::CELLS,
        })?);
        Ok(())
    }
}

/// The corpus with every `match` query of a program run over it.
pub(crate) struct TreeFacts<'a> {
    corpus: &'a Corpus,
    matches: HashMap<MatchKey<'a>, Vec<Row<NodeRef>>, Global>,
    budget: QueryBudget,
}

impl<'a> TreeFacts<'a> {
    /// Compile and run every distinct `match` query in the program.
    ///
    /// # Errors
    ///
    /// Fails on an invalid tree-sitter query, a query using `#` predicates, a capture index the
    /// compiled query does not know, or a match that leaves a capture out.
    pub(crate) fn new(program: &'a Program, corpus: &'a Corpus) -> Result<Self, Error> {
        let mut matches = HashMap::new_in(Global);
        let budget = QueryBudget::new();
        // The engine's own row limit only takes effect after materialization.
        let mut remaining = astlog_engine::MAX_ROWS;
        let rule_atoms = program.rules.iter().flat_map(|rule| &rule.body);
        let rewrite_atoms = program.rewrites.iter().flat_map(|rewrite| &rewrite.body);
        for atom in rule_atoms.chain(rewrite_atoms) {
            // A negated `match` is asked for its rows the same way, to filter by them.
            let (BodyAtom::Source(source) | BodyAtom::NegatedSource(source)) = atom else {
                continue;
            };
            let Atom::Match(m) = &source.value else {
                continue;
            };
            let key = MatchKey { lang: m.lang, query: &m.query };
            if let blaze_hash::hash_map::Entry::Vacant(entry) = matches.entry(key) {
                let rows = materialize(corpus, m, source.line, remaining, &budget)?;
                remaining -= rows.len();
                entry.insert(rows);
            }
        }
        Ok(Self { corpus, matches, budget })
    }

    /// Whether any named sibling attached above `node` has a descendant with this kind and exact
    /// text. Walks preceding siblings nearest-first and stops at the first sibling of the same
    /// kind as `node` (the previous definition/clause), so only the annotation block directly
    /// above `node` (comments and `@...` attributes) is searched. Bounded to that block, not the
    /// whole file.
    fn attached_has_descendant(
        &self, node: NodeRef, kind: &str, text: &str, line: usize,
    ) -> Result<bool, Error> {
        let Some((file, current, _)) = self.corpus.lookup(node) else {
            return Ok(false);
        };
        let Some(parent) = current.parent else {
            return Ok(false);
        };
        let node_kind = current.kind;
        // Preorder node table: a node's preceding siblings have lower indices, and everything
        // between `parent` and `node` is inside `parent`. Walk backward, considering only direct
        // children of `parent`.
        for (index, info) in file.nodes.iter().enumerate().take(node.node).rev() {
            self.budget.spend(line, 1)?;
            if index < parent {
                break;
            }
            if info.parent != Some(parent) {
                continue; // a descendant of an earlier sibling, skip
            }
            if info.kind == node_kind {
                break; // previous same-kind sibling: the annotation block ends here
            }
            if info.named
                && self.has_descendant(NodeRef { file: node.file, node: index }, kind, text, line)?
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether `root` has a strict descendant with this kind and exact source text. Bounded to
    /// `root`'s subtree: in the preorder node table the strict descendants are the contiguous
    /// nodes after `root` whose start is within `root`'s byte span.
    fn has_descendant(
        &self, root: NodeRef, kind: &str, text: &str, line: usize,
    ) -> Result<bool, Error> {
        let Some((file, current, _)) = self.corpus.lookup(root) else {
            return Ok(false);
        };
        for info in file.nodes.iter().skip(root.node + 1) {
            self.budget.spend(line, 1)?;
            if info.start >= current.end {
                break; // past root's subtree
            }
            if info.kind == kind && info.end.saturating_sub(info.start) == text.len() {
                self.budget.spend(line, text.len())?;
                if file.text.get(info.start..info.end) == Some(text) {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }
}

impl Facts for TreeFacts<'_> {
    type Lang = TreeSitter;
    type Node = NodeRef;

    fn solve(
        &self,
        atom: &Atom,
        line: usize,
        inputs: &[Option<Value>],
        out: &mut Vec<Row<NodeRef>>,
    ) -> Result<(), Error> {
        match atom {
            Atom::Match(m) => {
                self.budget.spend(line, m.query.len())?;
                let key = MatchKey { lang: m.lang, query: &m.query };
                let rows = self.matches.get(&key).ok_or_else(|| {
                    Error::Internal {
                        what: format!("match query at line {line} was not materialized"),
                    }
                })?;
                self.budget.spend(line, rows.len().saturating_mul(inputs.len().max(1)))?;
                for row in rows {
                    if row.iter().zip(inputs).all(|(value, input)| match input {
                        Some(bound) => bound == value,
                        None => true,
                    }) {
                        self.budget.row(line, row.len())?;
                        out.push(row.clone());
                    }
                }
            }
            Atom::NoDescendant | Atom::AttachedSibling => {
                let [Some(Value::Node(node)), Some(kind), Some(text)] = inputs else {
                    let what =
                        inputs.first().and_then(Option::as_ref).map_or("unbound", Value::what);
                    let name = if matches!(atom, Atom::NoDescendant) {
                        "no-descendant"
                    } else {
                        "attached-sibling"
                    };
                    let arg = "the first argument";
                    return Err(SourceError::NotNode { line, name, arg, what }.into());
                };
                let kind = self.value_text(kind);
                let text = self.value_text(text);
                let holds = if matches!(atom, Atom::NoDescendant) {
                    !self.has_descendant(*node, &kind, &text, line)?
                } else {
                    self.attached_has_descendant(*node, &kind, &text, line)?
                };
                if holds {
                    self.budget.row(line, inputs.len())?;
                    out.push(inputs.iter().flatten().cloned().collect());
                }
            }
        }
        Ok(())
    }

    fn parent(&self, node: NodeRef) -> Option<NodeRef> {
        let parent = self.corpus.lookup(node)?.1.parent?;
        (parent < node.node).then_some(NodeRef { file: node.file, node: parent })
    }

    fn kind(&self, node: NodeRef) -> Cow<'_, str> {
        Cow::Borrowed(self.corpus.node_info(node).kind)
    }

    fn text(&self, node: NodeRef) -> Cow<'_, str> {
        Cow::Borrowed(self.corpus.node_text(node))
    }

    fn span(&self, node: NodeRef) -> Option<(usize, Range<usize>)> {
        let (_, info, _) = self.corpus.lookup(node)?;
        Some((node.file, info.start..info.end))
    }

    fn path(&self, file: usize) -> Cow<'_, str> {
        self.corpus.files.get(file).map_or(Cow::Borrowed(""), |f| f.path.to_string_lossy())
    }
}

/// Run one `match` query over every file of its language: one row per match, one column per
/// capture in [`MatchAtom::captures`] order.
fn materialize(
    corpus: &Corpus,
    m: &MatchAtom,
    line: usize,
    remaining: usize,
    budget: &QueryBudget,
) -> Result<Vec<Row<NodeRef>>, Error> {
    check_query(&m.query, line)?;
    let language = m.lang.to_tree_sitter();
    let query = tree_sitter::Query::new(&language, &m.query)
        .map_err(|source| SourceError::Query { line, source })?;
    let columns = query.capture_names().iter().map(|name| {
        m.captures.iter().position(|c| c.as_str() == *name).ok_or_else(|| Error::Internal {
            what: format!("capture `{name}` at rules:{line} is not a column"),
        })
    }).collect::<Result<Vec<_>, Error>>()?;
    let mut rows = Vec::new();
    for (file_index, file) in corpus.files.iter().enumerate() {
        budget.spend(line, 1)?;
        if file.lang != m.lang {
            continue;
        }
        // Tree-sitter checks cancellation every 100 cursor operations. Charge
        // the initial batch even if there are no matches or callbacks.
        budget.spend(line, 100)?;
        let mut cancelled = None;
        let mut progress = |_: &tree_sitter::QueryCursorState| {
            match budget.spend(line, 100) {
                Ok(()) => ControlFlow::Continue(()),
                Err(error) => {
                    cancelled = Some(error);
                    ControlFlow::Break(())
                }
            }
        };
        const MAX_MATCHES: u16 = 256;
        let mut cursor = tree_sitter::QueryCursor::new();
        cursor.set_match_limit(u32::from(MAX_MATCHES));
        let options = tree_sitter::QueryCursorOptions::new().progress_callback(&mut progress);
        let mut matches =
            cursor.matches_with_options(&query, file.root(), file.text.as_bytes(), options);
        while let Some(found) = matches.next() {
            if rows.len() >= remaining {
                return Err(Error::TooManySourceRows { line, cap: astlog_engine::MAX_ROWS });
            }
            budget.row(line, m.captures.len())?;
            budget.spend(line, found.captures.len())?;
            let mut row: Vec<Option<Value>> = vec![None; m.captures.len()];
            for capture in found.captures {
                let Ok(index) = usize::try_from(capture.index) else {
                    return Err(SourceError::CaptureIndex { line, index: capture.index })
                        .map_err(Into::into);
                };
                let Some(&column) = columns.get(index) else {
                    return Err(SourceError::CaptureIndex { line, index: capture.index })
                        .map_err(Into::into);
                };
                // A quantified capture contributes its first node per match.
                let slot = row.get_mut(column).ok_or_else(|| Error::Internal {
                    what: format!("missing capture column {column} at rules:{line}"),
                })?;
                if slot.is_some() {
                    continue;
                }
                let node = file.node_index(capture.node.id()).ok_or_else(|| {
                    Error::Internal {
                        what: format!("query capture column {column} missing from the node table"),
                    }
                })?;
                *slot = Some(Value::Node(NodeRef { file: file_index, node }));
            }
            let row = row
                .into_iter()
                .zip(&m.captures)
                .map(|(value, capture)| {
                    value.ok_or_else(|| {
                        Error::from(
                            SourceError::CaptureAbsent {
                                line,
                                capture: capture.clone(),
                                path: file.path.clone(),
                            },
                        )
                    })
                })
                .collect::<Result<Row<NodeRef>, Error>>()?;
            rows.push(row);
        }
        drop(matches);
        if let Some(error) = cancelled {
            let Error::Limit { line, resource, cap } = error else {
                return Err(error);
            };
            return Err(SourceError::QueryLimit {
                line, path: file.path.clone(), resource, cap,
            }.into());
        }
        // Tree-sitter can discard unfinished matches and still return a partial result.
        if cursor.did_exceed_match_limit() {
            return Err(SourceError::QueryLimit {
                line,
                path: file.path.clone(),
                resource: "tree-sitter match",
                cap: usize::from(MAX_MATCHES),
            }.into());
        }
    }
    Ok(rows)
}

/// Tree-sitter takes a u32 length and recursively parses groups, alternatives
/// and field prefixes, even in queries it will ultimately reject.
fn check_query(query: &str, line: usize) -> Result<(), Error> {
    const MAX_DEPTH: usize = 64;
    let mut parents = Vec::new();
    let mut depth = 0usize;
    let mut base = 0usize;
    let mut previous = None;
    let mut quantifiers = 0;
    let mut in_string = false;
    let mut chars = query.chars();
    while let Some(c) = chars.next() {
        if in_string {
            if c == '\\' {
                chars.next();
            } else if c == '"' {
                in_string = false;
            }
            continue;
        }
        match c {
            ';' => {
                for c in chars.by_ref() {
                    if c == '\n' {
                        break;
                    }
                }
                continue;
            }
            '#' => return Err(SourceError::PredicateUnsupported { line }.into()),
            // The legacy predicate syntax also accepts regex predicates.
            '.' if previous == Some('(') => {
                return Err(SourceError::PredicateUnsupported { line }.into());
            }
            '?' | '+' | '*' => {
                quantifiers += 1;
                if quantifiers > 8 {
                    return Err(Error::Dsl {
                        line, message: "tree-sitter query exceeds 8 quantifiers".to_owned(),
                    });
                }
            }
            '(' | '[' => {
                parents.push(base);
                depth += 1;
                base = depth;
            }
            ')' | ']' => {
                base = parents.pop().unwrap_or(0);
                depth = base;
            }
            ':' => depth += 1,
            // A bare wildcard completes the field just like a quoted token.
            // Keep counting prefixes for identifiers such as "_field:".
            '_' if previous == Some(':')
                && !chars.as_str().starts_with(|c: char| {
                    c.is_alphanumeric() || matches!(c, '_' | '-' | '.')
                }) => depth = base,
            '"' => {
                in_string = true;
                depth = base;
            }
            c if c.is_whitespace() => continue,
            _ => {}
        }
        if depth > MAX_DEPTH {
            return Err(Error::Dsl {
                line,
                message: format!("tree-sitter query nesting exceeds {MAX_DEPTH}"),
            });
        }
        previous = Some(c);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{Error, QueryBudget, check_query};

    #[test]
    fn query_parser_bounds_groups_fields_and_predicates() {
        assert!(check_query(&"(".repeat(65), 1).is_err());
        assert!(check_query(&"name: ".repeat(65), 1).is_err());
        assert!(check_query(&"name: _ ".repeat(65), 1).is_ok());
        assert!(check_query(&"_field: ".repeat(65), 1).is_err());
        assert!(check_query("((identifier) @x ( ; comment\n .match? @x \"a\"))", 1).is_err());
        assert!(check_query("(identifier) ; (.match?\n \"#\"", 1).is_ok());
    }

    #[test]
    fn wide_and_empty_rows_spend_the_same_shared_budget() {
        let budget = QueryBudget::new();
        assert!(budget.row(1, QueryBudget::CELLS - 6).is_ok());
        assert!(budget.row(1, 3).is_ok());
        assert!(budget.row(1, 0).is_ok());
        assert!(matches!(
            budget.row(2, 0),
            Err(Error::Limit { line: 2, cap: QueryBudget::CELLS, .. })
        ));
        assert!(budget.spend(1, QueryBudget::STEPS).is_ok());
        assert!(matches!(
            budget.spend(3, 1),
            Err(Error::Limit { line: 3, cap: QueryBudget::STEPS, .. })
        ));
    }
}
