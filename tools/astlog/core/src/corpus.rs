//! Source files parsed into queryable trees plus a flat node table.
//!
//! The node table (preorder, with parent indices) is what the Datalog builtins
//! walk: `parent`/`ancestor` follow indices instead of re-traversing trees,
//! and a [`NodeRef`] stays `Copy + Eq + Hash + Ord` so it can live in relation
//! rows.

use std::path::{Path, PathBuf};

use ast_merge_langs::Lang;
use blaze_hash::HashMap;
use std::alloc::Global;

use crate::error::{Error, SourceError};

/// One value in a relation row: a syntax node, derived text or a count.
pub type Value = astlog_engine::Value<NodeRef>;

/// A node identified by corpus file index and node-table index.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct NodeRef {
    pub file: usize,
    pub node: usize,
}

#[derive(Debug)]
pub struct NodeInfo {
    pub kind: &'static str,
    pub start: usize,
    pub end: usize,
    pub parent: Option<usize>,
    /// Tree-sitter "named" node (a grammar rule, not an anonymous token like
    /// `do` or `,`). Sibling-walking builtins skip anonymous nodes so they see
    /// the syntactic statements, not the punctuation between them.
    pub named: bool,
}

/// 1-based line/column of a byte offset.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LineCol {
    pub line: usize,
    pub column: usize,
}

#[derive(Debug)]
pub struct SourceFile {
    pub path: PathBuf,
    /// Identity and permissions of the descriptor used to read `text`.
    pub metadata: std::fs::Metadata,
    pub lang: Lang,
    pub text: String,
    pub nodes: Vec<NodeInfo>,
    line_starts: Vec<usize>,
    by_id: HashMap<usize, usize, Global>,
    tree: tree_sitter::Tree,
}

impl SourceFile {
    /// Recheck the entire path before publishing a replacement.
    ///
    /// # Errors
    ///
    /// Fails if any component disappeared or became a symbolic link.
    pub fn rewrite_metadata(&self) -> std::io::Result<std::fs::Metadata> {
        crate::walk::checked_metadata(&self.path)
    }

    /// Open without truncation. The writer must lock and revalidate the
    /// descriptor against `metadata` and `text` before publishing its changes.
    ///
    /// # Errors
    ///
    /// Fails if the path cannot be opened as a writable regular file.
    pub fn open_for_rewrite(&self) -> std::io::Result<std::fs::File> {
        let (file, _) = crate::walk::open_regular(&self.path, true)?;
        Ok(file)
    }

    pub(crate) fn root(&self) -> tree_sitter::Node<'_> {
        self.tree.root_node()
    }

    pub(crate) fn node_index(&self, id: usize) -> Option<usize> {
        self.by_id.get(&id).copied()
    }
}

#[derive(Debug)]
pub struct Corpus {
    pub files: Vec<SourceFile>,
}

impl Corpus {
    /// Load `paths` into parsed trees. Directories are walked recursively
    /// (gitignore-aware, see the `walk` module) and files without a known grammar
    /// are skipped; an explicitly listed file must have a known grammar.
    ///
    /// # Errors
    ///
    /// Fails on unreadable paths, walk errors, an explicitly listed file with
    /// no registered grammar, or a tree-sitter parser refusing a file.
    pub fn load(paths: &[PathBuf]) -> Result<Self, Error> {
        let mut sources: Vec<(PathBuf, Lang)> = Vec::new();
        let mut walk = crate::walk::Budget::new();
        for path in paths {
            walk.entry(path)?;
            let metadata = crate::walk::checked_metadata(path)
                .map_err(|source| SourceError::ReadFile { path: path.clone(), source })?;
            if metadata.is_dir() {
                collect_dir(path, &mut sources, &mut walk)?;
            } else {
                let lang = ast_merge_langs::detect(path_text(path)?)
                    .ok_or_else(|| SourceError::UnknownLanguage { path: path.clone() })?;
                sources.push((path.clone(), lang));
            }
        }
        sources.sort_by(|(a, _), (b, _)| a.cmp(b));
        sources.dedup_by(|(a, _), (b, _)| a == b);

        let mut parser = tree_sitter::Parser::new();
        let mut budget = ParseBudget {
            bytes: 64 << 20,
            nodes: 4_000_000,
            lines: 8_000_000,
            callbacks: 1_000_000,
        };
        let files = sources
            .into_iter()
            .map(|(path, lang)| load_file(&mut parser, path, lang, &mut budget))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self { files })
    }

    pub(crate) fn lookup(&self, node: NodeRef) -> Option<(&SourceFile, &NodeInfo, &str)> {
        let file = self.files.get(node.file)?;
        let info = file.nodes.get(node.node)?;
        let text = file.text.get(info.start..info.end)?;
        Some((file, info, text))
    }

    /// An invalid reference has an empty kind and no parent.
    #[must_use]
    pub fn node_info(&self, node: NodeRef) -> &NodeInfo {
        static INVALID: NodeInfo = NodeInfo {
            kind: "", start: 0, end: 0, parent: None, named: false,
        };
        self.lookup(node).map_or(&INVALID, |(_, info, _)| info)
    }

    #[must_use]
    pub fn node_text(&self, node: NodeRef) -> &str {
        self.lookup(node).map_or("", |(_, _, text)| text)
    }

    /// Text behind any value: a node's source slice, the text itself, or a count's digits.
    #[must_use]
    pub fn value_text<'a>(&'a self, value: &'a Value) -> std::borrow::Cow<'a, str> {
        match value {
            Value::Node(node) => std::borrow::Cow::Borrowed(self.node_text(*node)),
            Value::Text(text) => std::borrow::Cow::Borrowed(text),
            Value::Int(int) => std::borrow::Cow::Owned(int.to_string()),
        }
    }

    #[must_use]
    pub fn position(&self, file: usize, byte: usize) -> LineCol {
        let Some(file) = self.files.get(file) else {
            return LineCol { line: 0, column: 0 };
        };
        let line_starts = &file.line_starts;
        let byte = byte.min(file.text.len());
        let line = line_starts.partition_point(|&start| start <= byte);
        let Some(&start) = line_starts.get(..line).and_then(|lines| lines.last()) else {
            return LineCol { line: 0, column: 0 };
        };
        LineCol { line, column: byte - start + 1 }
    }
}

fn collect_dir(
    path: &Path,
    sources: &mut Vec<(PathBuf, Lang)>,
    budget: &mut crate::walk::Budget,
) -> Result<(), Error> {
    let mut files = Vec::new_in(Global);
    crate::walk::files(path, &mut files, budget)?;
    for file in files {
        if let Some(lang) = ast_merge_langs::detect(path_text(&file)?) {
            sources.push((file, lang));
        }
    }
    Ok(())
}

/// `path`'s text, which picks its grammar; a path that is not UTF-8 is refused by name, not
/// skipped.
fn path_text(path: &Path) -> Result<&str, Error> {
    Ok(path.to_str().ok_or_else(|| SourceError::PathNotUtf8 { path: path.to_path_buf() })?)
}

struct ParseBudget {
    bytes: usize,
    nodes: usize,
    lines: usize,
    callbacks: usize,
}

fn load_file(
    parser: &mut tree_sitter::Parser,
    path: PathBuf,
    lang: Lang,
    budget: &mut ParseBudget,
) -> Result<SourceFile, Error> {
    let (bytes, metadata) = crate::walk::read_regular(&path, budget.bytes.min(8 << 20))
        .map_err(|source| SourceError::ReadFile { path: path.clone(), source })?;
    budget.bytes -= bytes.len();
    let text = String::from_utf8(bytes).map_err(|source| SourceError::ReadFile {
        path: path.clone(),
        source: std::io::Error::new(std::io::ErrorKind::InvalidData, source.utf8_error()),
    })?;
    if let Err(source) = parser.set_language(&lang.to_tree_sitter()) {
        return Err(SourceError::Language { path, source }.into());
    }
    let mut progress = |_: &tree_sitter::ParseState| {
        if budget.callbacks == 0 {
            return std::ops::ControlFlow::Break(());
        }
        budget.callbacks -= 1;
        std::ops::ControlFlow::Continue(())
    };
    let options = tree_sitter::ParseOptions::new().progress_callback(&mut progress);
    let Some(tree) = parser.parse_with_options(
        &mut |offset, _| text.as_bytes().get(offset..).unwrap_or_default(),
        None,
        Some(options),
    ) else {
        if budget.callbacks == 0 {
            return Err(SourceError::CorpusLimit { path, resource: "parser work" }.into());
        }
        return Err(SourceError::ParseFile { path }.into());
    };
    let count = tree.root_node().descendant_count();
    budget.nodes = budget.nodes.checked_sub(count).ok_or_else(|| SourceError::CorpusLimit {
        path: path.clone(), resource: "syntax nodes",
    })?;
    let table = build_node_table(&tree, &text, &path)?;
    let line_starts = build_line_starts(&text, &mut budget.lines).ok_or_else(|| {
        SourceError::CorpusLimit { path: path.clone(), resource: "line index" }
    })?;
    Ok(SourceFile {
        path, metadata, lang, text, nodes: table.nodes, line_starts, by_id: table.by_id, tree,
    })
}

/// Preorder node table with parent indices, plus tree-sitter node id lookup.
struct NodeTable {
    nodes: Vec<NodeInfo>,
    by_id: HashMap<usize, usize, Global>,
}

fn build_node_table(
    tree: &tree_sitter::Tree,
    text: &str,
    path: &Path,
) -> Result<NodeTable, SourceError> {
    // The root has depth zero. Bound both the cursor stack and later ancestor walks.
    const MAX_NODE_DEPTH: usize = 512;
    let mut nodes = Vec::new();
    let mut by_id = HashMap::new_in(Global);
    let mut parents: Vec<usize> = Vec::new();
    let mut cursor = tree.walk();
    loop {
        let node = cursor.node();
        // Validate once before scan, eval and rewrite use the span as a UTF-8 slice.
        let start = node.start_byte();
        let end = node.end_byte();
        if text.get(start..end).is_none() {
            return Err(SourceError::ParseFile { path: path.to_path_buf() });
        }
        let index = nodes.len();
        by_id.insert(node.id(), index);
        nodes.push(NodeInfo {
            kind: node.kind(),
            start,
            end,
            parent: parents.last().copied(),
            named: node.is_named(),
        });
        if cursor.goto_first_child() {
            if parents.len() >= MAX_NODE_DEPTH {
                return Err(SourceError::CorpusLimit {
                    path: path.to_path_buf(),
                    resource: "syntax depth",
                });
            }
            parents.push(index);
            continue;
        }
        loop {
            if cursor.goto_next_sibling() {
                break;
            }
            if !cursor.goto_parent() {
                return Ok(NodeTable { nodes, by_id });
            }
            parents.pop();
        }
    }
}

fn build_line_starts(text: &str, remaining: &mut usize) -> Option<Vec<usize>> {
    *remaining = remaining.checked_sub(1)?;
    let mut starts = vec![0];
    for (at, _) in text.match_indices('\n') {
        *remaining = remaining.checked_sub(1)?;
        starts.push(at + 1);
    }
    Some(starts)
}
