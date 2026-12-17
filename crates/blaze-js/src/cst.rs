//! Compact flat concrete syntax tree (CST) built directly from Blaze's own `parser`
//! (`TopEntryPoint::SourceFile.parse_into_tree`) with all Blaze syntax extensions enabled
//! (`#![blaze::records]`, `#![blaze::error_unions]`, `#![blaze::uniq]`, `.do`, `using`).
//!
//! All storage uses caller-supplied explicit `Alloc<'_>` (Rule 11), dense `NodeId(u32)` handles
//! (Rule 73), and bounded node/depth caps (Rule 18). Zero `unsafe`, zero `core::fmt`, zero `as`.

#![blaze::sans_io]

use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith, LinearGuard};
use core::cell::Cell;
use edition::{Edition, Extensions};
use parser::{LexedStr, Message, SyntaxKind, TopEntryPoint, TreeSink};

use crate::{JsCompileLimits, JsEmitError, scoped};

/// Dense index of a node or token inside a [`Cst`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(transparent)]
pub struct NodeId(u32);

impl NodeId {
    #[inline]
    pub fn index(self) -> usize {
        usize::try_from(self.0).unwrap_or(0)
    }

    #[inline]
    fn from_usize(idx: usize) -> Option<NodeId> {
        match u32::try_from(idx) {
            Ok(v) => Some(NodeId(v)),
            Err(_) => None,
        }
    }
}

/// One node or leaf token in the flat CST arena.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct CstNode {
    pub(crate) kind: SyntaxKind,
    pub(crate) start: u32,
    pub(crate) end: u32,
    pub(crate) parent: Option<NodeId>,
    pub(crate) first_child: Option<NodeId>,
    pub(crate) last_child: Option<NodeId>,
    pub(crate) next_sibling: Option<NodeId>,
    pub(crate) is_token: bool,
}

/// Flat concrete syntax tree borrowing its source text.
#[blaze::linear]
pub(crate) struct Cst<'src> {
    source: &'src str,
    nodes: Vec<CstNode>,
    root: NodeId,
    read_error: Cell<Option<JsEmitError>>,
}

impl<'a> DropWith<Alloc<'a>> for Cst<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { nodes, .. } = self;
        nodes.drop_with(alloc);
    }
}

impl<'src> Cst<'src> {
    /// Parses `source` with Blaze's own `parser` crate under Edition 2024 + all Blaze extensions.
    pub(crate) fn parse(
        source: &'src str,
        limits: JsCompileLimits,
    ) -> Result<Cst<'src>, JsEmitError> using alloc: Alloc<'_> {
        if source.len() > limits.max_source_bytes {
            return Err(JsEmitError::SourceTooLarge {
                len: source.len(),
                limit: limits.max_source_bytes,
            });
        }
        if u32::try_from(source.len()).is_err() {
            return Err(JsEmitError::SourceTooLarge {
                len: source.len(),
                limit: limits.max_source_bytes,
            });
        }

        let lexed = LexedStr::new(Edition::Edition2024, source);
        if let Some((token, _)) = lexed.errors().next() {
            let byte_offset = u32::try_from(lexed.text_start(token)).unwrap_or(u32::MAX);
            return Err(JsEmitError::ParseError { byte_offset });
        }
        let input = lexed.to_input(Edition::Edition2024);
        let exts = Extensions::UNIQ
            .with(Extensions::ERROR_UNIONS)
            .with(Extensions::RECORDS);
        let tokens = input.tokens().with_extensions(exts);

        let mut nodes = scoped(Vec::new());
        let mut stack = scoped(Vec::new());
        let mut sink = FlatCstSink {
            alloc,
            nodes: &mut nodes,
            stack: &mut stack,
            limits,
            first_error: None,
            source_len: source.len(),
        };

        let consumed_all = TopEntryPoint::SourceFile.parse_into_tree(tokens, &lexed, false, &mut sink);
        if let Some(err) = sink.first_error {
            return Err(err);
        }
        if !consumed_all || sink.nodes.is_empty() {
            let offset = u32::try_from(source.len()).unwrap_or(u32::MAX);
            return Err(JsEmitError::ParseError { byte_offset: offset });
        }

        Ok(Cst {
            source,
            nodes: LinearGuard::dismiss(nodes),
            root: NodeId(0),
            read_error: Cell::new(None),
        })
    }

    #[inline]
    pub(crate) fn root(&self) -> NodeId {
        self.root
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.nodes.len()
    }

    #[inline]
    pub(crate) fn node(&self, id: NodeId) -> &CstNode {
        // Only this module mints IDs. An out-of-bounds link ends this branch
        // and invalidates the whole emission, including nested macro fragments.
        match self.nodes.as_slice().get(id.index()) {
            Some(node) => node,
            None => {
                self.read_error.set(Some(JsEmitError::ParseError {
                    byte_offset: u32::try_from(self.source.len()).unwrap_or(u32::MAX),
                }));
                &CstNode {
                    kind: SyntaxKind::ERROR,
                    start: u32::MAX,
                    end: u32::MAX,
                    parent: None,
                    first_child: None,
                    last_child: None,
                    next_sibling: None,
                    is_token: false,
                }
            }
        }
    }

    pub(crate) fn check_reads(&self) -> Result<(), JsEmitError> {
        match self.read_error.get() {
            Some(error) => Err(error),
            None => Ok(()),
        }
    }

    #[inline]
    pub(crate) fn kind(&self, id: NodeId) -> SyntaxKind {
        self.node(id).kind
    }

    #[inline]
    pub(crate) fn start_byte(&self, id: NodeId) -> u32 {
        self.node(id).start
    }

    #[inline]
    pub(crate) fn text(&self, id: NodeId) -> &'src str {
        let n = self.node(id);
        let start = usize::try_from(n.start).unwrap_or(0);
        let end = usize::try_from(n.end).unwrap_or(start);
        match self.source.get(start..end) {
            Some(s) => s,
            None => "",
        }
    }

    #[inline]
    pub(crate) fn all_nodes(&self) -> &[CstNode] {
        self.nodes.as_slice()
    }

    /// Iterates over all direct children of `parent`, skipping whitespace and comments.
    #[inline]
    pub(crate) fn children(&self, parent: NodeId) -> ChildIter<'_, 'src> {
        ChildIter {
            cst: self,
            next: self.node(parent).first_child,
        }
    }

    /// First direct non-trivia child of `parent` with the given `SyntaxKind`.
    pub(crate) fn child_of_kind(&self, parent: NodeId, kind: SyntaxKind) -> Option<NodeId> {
        let mut cur = self.node(parent).first_child;
        while let Some(id) = cur {
            let n = self.node(id);
            if n.kind == kind {
                return Some(id);
            }
            cur = n.next_sibling;
        }
        None
    }

    /// Returns whether `parent` has a direct non-trivia child of `kind`.
    #[inline]
    pub(crate) fn has_child_kind(&self, parent: NodeId, kind: SyntaxKind) -> bool {
        self.child_of_kind(parent, kind).is_some()
    }

    /// Trimmed source text of a node (strips leading/trailing ASCII whitespace).
    #[inline]
    pub(crate) fn trimmed_text(&self, id: NodeId) -> &'src str {
        self.text(id).trim()
    }
}

/// Iterator over non-trivia direct children of a CST node.
pub(crate) struct ChildIter<'a, 'src> {
    cst: &'a Cst<'src>,
    next: Option<NodeId>,
}

impl Iterator for ChildIter<'_, '_> {
    type Item = NodeId;

    fn next(&mut self) -> Option<NodeId> {
        while let Some(id) = self.next {
            let n = self.cst.node(id);
            self.next = n.next_sibling;
            if !is_trivia(n.kind) {
                return Some(id);
            }
        }
        None
    }
}

#[inline]
pub(crate) fn is_trivia(kind: SyntaxKind) -> bool {
    matches!(kind, SyntaxKind::WHITESPACE | SyntaxKind::COMMENT)
}

struct FlatCstSink<'s, 'a> {
    alloc: Alloc<'a>,
    nodes: &'s mut Vec<CstNode>,
    stack: &'s mut Vec<NodeId>,
    limits: JsCompileLimits,
    first_error: Option<JsEmitError>,
    source_len: usize,
}

impl FlatCstSink<'_, '_> {
    fn attach_child(&mut self, parent: NodeId, child: NodeId) {
        let Some(parent_node) = self.nodes.as_mut_slice().get_mut(parent.index()) else {
            self.error_invalid_link();
            return;
        };
        if let Some(prev) = parent_node.last_child.replace(child) {
            let Some(previous) = self.nodes.as_mut_slice().get_mut(prev.index()) else {
                self.error_invalid_link();
                return;
            };
            previous.next_sibling = Some(child);
        } else {
            parent_node.first_child = Some(child);
        }
    }

    fn error_invalid_link(&mut self) {
        self.first_error = Some(JsEmitError::ParseError {
            byte_offset: u32::try_from(self.source_len).unwrap_or(u32::MAX),
        });
    }

    fn extend_parent(&mut self, start: u32, end: u32) {
        if let Some(&parent) = self.stack.last() {
            let Some(node) = self.nodes.as_mut_slice().get_mut(parent.index()) else {
                self.error_invalid_link();
                return;
            };
            node.start = node.start.min(start);
            node.end = node.end.max(end);
        }
    }

    fn alloc_node(
        &mut self,
        kind: SyntaxKind,
        start: u32,
        end: u32,
        is_token: bool,
    ) -> Option<NodeId> using alloc: Alloc<'_> {
        if self.nodes.len() >= self.limits.max_nodes {
            if self.first_error.is_none() {
                self.first_error = Some(JsEmitError::NodeLimitExceeded {
                    nodes: self.nodes.len(),
                    limit: self.limits.max_nodes,
                });
            }
            return None;
        }
        let Some(id) = NodeId::from_usize(self.nodes.len()) else {
            if self.first_error.is_none() {
                self.first_error = Some(JsEmitError::NodeLimitExceeded {
                    nodes: self.nodes.len(),
                    limit: self.limits.max_nodes,
                });
            }
            return None;
        };
        let parent = self.stack.last().copied();
        if let Err(refused) = self.nodes.try_push(CstNode {
            kind,
            start,
            end,
            parent,
            first_child: None,
            last_child: None,
            next_sibling: None,
            is_token,
        }) {
            self.first_error = Some(JsEmitError::Allocation(refused.why));
            return None;
        }
        if let Some(p) = parent {
            self.attach_child(p, id);
            if self.first_error.is_some() {
                return None;
            }
        }
        Some(id)
    }
}

impl TreeSink for FlatCstSink<'_, '_> {
    fn start_node(&mut self, kind: SyntaxKind) {
        if self.first_error.is_some() {
            return;
        }
        let depth = u32::try_from(self.stack.len()).unwrap_or(u32::MAX);
        if depth >= self.limits.max_depth {
            self.first_error = Some(JsEmitError::DepthExceeded {
                depth,
                limit: self.limits.max_depth,
            });
            return;
        }
        with alloc = self.alloc {
            if let Some(id) = self.alloc_node(kind, u32::MAX, 0, false) {
                if let Err(refused) = self.stack.try_push(id) {
                    self.first_error = Some(JsEmitError::Allocation(refused.why));
                }
            }
        }
    }

    fn finish_node(&mut self) {
        if self.first_error.is_some() {
            return;
        }
        if let Some(id) = self.stack.pop() {
            let Some(node) = self.nodes.as_slice().get(id.index()) else {
                self.error_invalid_link();
                return;
            };
            if node.start == u32::MAX {
                // Empty node: inherit parent end or 0.
                let pos = if let Some(parent) = self.stack.last() {
                    let Some(p) = self.nodes.as_slice().get(parent.index()) else {
                        self.error_invalid_link();
                        return;
                    };
                    p.end
                } else {
                    0
                };
                let Some(empty) = self.nodes.as_mut_slice().get_mut(id.index()) else {
                    self.error_invalid_link();
                    return;
                };
                empty.start = pos;
                empty.end = pos;
                self.extend_parent(pos, pos);
            } else {
                let (start, end) = (node.start, node.end);
                self.extend_parent(start, end);
            }
        }
    }

    fn token(&mut self, kind: SyntaxKind, offset: usize, len: usize) {
        if self.first_error.is_some() {
            return;
        }
        let end_usize = offset.saturating_add(len).min(self.source_len);
        let start = u32::try_from(offset).unwrap_or(u32::MAX);
        let end = u32::try_from(end_usize).unwrap_or(u32::MAX);
        let attached = with alloc = self.alloc { self.alloc_node(kind, start, end, true) };
        if attached.is_some() {
            self.extend_parent(start, end);
        }
    }

    fn lazy(&mut self, kind: SyntaxKind, offset: usize, len: usize) {
        self.token(kind, offset, len);
    }

    fn error(&mut self, _msg: Message, pos: usize) {
        if self.first_error.is_none() {
            let byte_offset = u32::try_from(pos).unwrap_or(u32::MAX);
            self.first_error = Some(JsEmitError::ParseError { byte_offset });
        }
    }
}
