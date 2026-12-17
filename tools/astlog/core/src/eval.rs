//! The tree-sitter corpus as the engine's fact source.
//!
//! `match` atoms are materialized once into rows (one row per tree-sitter query match, one
//! column per `@capture`) when the source is made; the engine joins them. Every value is a syntax
//! node or a piece of text derived from one, so the universe is finite and evaluation terminates.

use std::alloc::Global;
use core::ops::Range;
use std::borrow::Cow;

use ast_merge_langs::Lang;
use astlog_engine::{BodyAtom, Facts, Row};
use blaze_hash::HashMap;
use tree_sitter::StreamingIterator as _;

use crate::corpus::{Corpus, NodeRef, Value};
use crate::error::{Error, SourceError};
use crate::program::{Atom, MatchAtom, Program, TreeSitter};

#[derive(Debug, PartialEq, Eq, Hash)]
struct MatchKey {
    lang: Lang,
    query: String,
}

/// The corpus with every `match` query of a program run over it.
pub(crate) struct TreeFacts<'a> {
    corpus: &'a Corpus,
    matches: HashMap<MatchKey, Vec<Row<NodeRef>>, Global>,
}

impl<'a> TreeFacts<'a> {
    /// Compile and run every distinct `match` query in the program.
    ///
    /// # Errors
    ///
    /// Fails on an invalid tree-sitter query, a query using `#` predicates, a capture index the
    /// compiled query does not know, or a match that leaves a capture out.
    pub(crate) fn new(program: &Program, corpus: &'a Corpus) -> Result<Self, Error> {
        let mut matches = HashMap::new_in(Global);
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
            let key = MatchKey { lang: m.lang, query: m.query.clone() };
            if let blaze_hash::hash_map::Entry::Vacant(entry) = matches.entry(key) {
                let rows = materialize(corpus, m, source.line, remaining)?;
                remaining -= rows.len();
                entry.insert(rows);
            }
        }
        Ok(Self { corpus, matches })
    }

    /// Whether any named sibling attached above `node` has a descendant with this kind and exact
    /// text. Walks preceding siblings nearest-first and stops at the first sibling of the same
    /// kind as `node` (the previous definition/clause), so only the annotation block directly
    /// above `node` (comments and `@...` attributes) is searched. Bounded to that block, not the
    /// whole file.
    fn attached_has_descendant(&self, node: NodeRef, kind: &str, text: &str) -> bool {
        let Some((file, current, _)) = self.corpus.lookup(node) else {
            return false;
        };
        let Some(parent) = current.parent else {
            return false;
        };
        let node_kind = current.kind;
        // Preorder node table: a node's preceding siblings have lower indices, and everything
        // between `parent` and `node` is inside `parent`. Walk backward, considering only direct
        // children of `parent`.
        for (index, info) in file.nodes.iter().enumerate().take(node.node).rev() {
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
                && self.has_descendant(NodeRef { file: node.file, node: index }, kind, text)
            {
                return true;
            }
        }
        false
    }

    /// Whether `root` has a strict descendant with this kind and exact source text. Bounded to
    /// `root`'s subtree: in the preorder node table the strict descendants are the contiguous
    /// nodes after `root` whose start is within `root`'s byte span.
    fn has_descendant(&self, root: NodeRef, kind: &str, text: &str) -> bool {
        let Some((file, current, _)) = self.corpus.lookup(root) else {
            return false;
        };
        for info in file.nodes.iter().skip(root.node + 1) {
            if info.start >= current.end {
                break; // past root's subtree
            }
            if info.kind == kind && file.text.get(info.start..info.end) == Some(text) {
                return true;
            }
        }
        false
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
                let key = MatchKey { lang: m.lang, query: m.query.clone() };
                let rows = self.matches.get(&key).ok_or_else(|| {
                    Error::Internal {
                        what: format!("match query at line {line} was not materialized"),
                    }
                })?;
                out.extend(rows.iter().cloned());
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
                let holds = match atom {
                    Atom::NoDescendant => !self.has_descendant(*node, &kind, &text),
                    Atom::AttachedSibling | Atom::Match(_) => {
                        self.attached_has_descendant(*node, &kind, &text)
                    }
                };
                if holds {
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
) -> Result<Vec<Row<NodeRef>>, Error> {
    let depth = query_depth(&m.query, line)?;
    let language = m.lang.to_tree_sitter();
    let compile = || tree_sitter::Query::new(&language, &m.query);
    let compiled = if depth <= 512 {
        compile()
    } else {
        // Allow deep queries without relying on the caller's stack size.
        let stack = depth.checked_mul(4096).and_then(|n| n.checked_add(2 * 1024 * 1024))
            .ok_or_else(|| Error::Dsl {
                line,
                message: "tree-sitter query stack too large".to_owned(),
            })?;
        std::thread::scope(|scope| {
            let parser = std::thread::Builder::new()
                .stack_size(stack)
                .spawn_scoped(scope, compile)
                .map_err(|source| Error::Dsl {
                    line,
                    message: format!("cannot start tree-sitter query parser: {source}"),
                })?;
            parser.join().map_err(|_| Error::Dsl {
                line,
                message: "tree-sitter query parser failed".to_owned(),
            })
        })?
    };
    let query = compiled.map_err(|source| SourceError::Query { line, source })?;
    let names = query.capture_names();
    let mut rows = Vec::new();
    for (file_index, file) in corpus.files.iter().enumerate() {
        if file.lang != m.lang {
            continue;
        }
        let mut cursor = tree_sitter::QueryCursor::new();
        let mut matches = cursor.matches(&query, file.root(), file.text.as_bytes());
        while let Some(found) = matches.next() {
            if rows.len() >= remaining {
                return Err(Error::TooManySourceRows { line, cap: astlog_engine::MAX_ROWS });
            }
            let mut row: Vec<Option<Value>> = vec![None; m.captures.len()];
            for capture in found.captures {
                let Ok(index) = usize::try_from(capture.index) else {
                    return Err(SourceError::CaptureIndex { line, index: capture.index })
                        .map_err(Into::into);
                };
                let Some(name) = names.get(index) else {
                    return Err(SourceError::CaptureIndex { line, index: capture.index })
                        .map_err(Into::into);
                };
                let Some(column) = m.captures.iter().position(|c| c == name) else {
                    return Err(Error::Internal {
                        what: format!("capture `{name}` at rules:{line} is not a column"),
                    });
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
                        what: format!("query capture `{name}` missing from the node table"),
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
        // Tree-sitter can discard unfinished matches and still return a partial result.
        if cursor.did_exceed_match_limit() {
            return Err(Error::Dsl {
                line,
                message: format!("tree-sitter match limit exceeded in {}", file.path.display()),
            });
        }
    }
    Ok(rows)
}

/// Tree-sitter takes a u32 length and recursively parses groups, alternatives
/// and field prefixes, even in queries it will ultimately reject.
fn query_depth(query: &str, line: usize) -> Result<usize, Error> {
    if u32::try_from(query.len()).is_err() {
        return Err(Error::Dsl { line, message: "tree-sitter query too long".to_owned() });
    }
    // QueryStep.depth is u16 with its maximum reserved for PATTERN_DONE_MARKER.
    let max_depth = usize::from(u16::MAX) - 1;
    let mut parents = Vec::new();
    let mut depth = 0usize;
    let mut deepest = 0usize;
    let mut base = 0usize;
    let mut previous = None;
    let mut field_target = false;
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
            // A legacy dot predicate emits no step, so it cannot be the
            // target of a field. The native parser assumes a step exists.
            '.' if field_target => return Err(SourceError::PredicateUnsupported { line }.into()),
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
            '"' => {
                in_string = true;
                depth = base;
            }
            '_' if previous == Some(':') => depth = base,
            c if c.is_whitespace() => continue,
            _ => {}
        }
        deepest = deepest.max(depth);
        if depth > max_depth {
            return Err(Error::Dsl {
                line,
                message: format!("tree-sitter query nesting exceeds {max_depth}"),
            });
        }
        field_target = c == '(' && previous == Some(':');
        previous = Some(c);
    }
    Ok(deepest)
}
