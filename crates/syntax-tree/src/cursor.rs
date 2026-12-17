//! The cursors: [`SyntaxNode`] and [`SyntaxToken`], an element of a [`FlatTree`] each.
//!
//! A cursor is the tree's root and an element's number, and moving is arithmetic on the
//! tree's arrays, with nothing allocated. Trees are immutable: an edit makes a new tree
//! ([`SyntaxNode::splice_children`], [`FlatTree::replace_subtree`]).
//!
//! A flat tree's lazy nodes are transparent: moving down into one moves into its part
//! (parsed then, once), whose root stands for the lazy node itself, and moving up or
//! sideways out of a part's children moves back into the file's tree.

// Implementation notes:
//
// A `FlatRoot` is counted by every cursor into its tree, and owns the tree. Cursors are not
// `Send`: the count is a `Cell`. Two roots of one tree have equal cursors: a cursor's identity
// is its file tree's address, its part (if any), and its number.
//
// A cursor into a lazy node's part points at a `FlatRoot` of the part, which the file's
// `FlatRoot` makes the first time a cursor enters the part and owns: such a root has no
// count of its own, and a cursor into it counts the file's root, so it lives as long as any
// cursor into the file. A cursor never points at a part's root element: that element is the
// lazy node, so a cursor at it points at the lazy node in the file's tree (`flat_ref`), and
// equal elements are equal cursors. Parts have no lazy nodes of their own (`FlatTree::part`
// checks), so a part's root is always a file root's.
//
// The unsafe here: every `NonNull<FlatRoot>` this module holds or passes is a root that a
// cursor the holder owns or borrows keeps alive (its own root's count, or its file root's for a
// part's root), so `flat` reads it as a shared reference; roots are boxes freed only in
// `Ref::drop` (a file's, at its last count) and `FlatRoot::drop` (its parts'). What the safe
// version costs: `Rc` roots with the file's parts as `Weak`s (a part must not own its file
// and be owned by it) free a part's root when its last cursor goes and allocate it again on
// the next entry, an allocation per entry where this has one per part; a cursor naming its
// part by its lazy node's index instead of a pointer finds its tree by a lookup through the
// file's tree on every step, several dependent loads where this has one.

use core::{
    cell::{Cell, RefCell},
    fmt,
    hash::{Hash, Hasher},
    iter,
    ops::Range,
    ptr,
};
use std::{boxed::Box, sync::Arc, vec::Vec};

use blaze_hash::{FixedState, Map, MapOpts};
use blaze_mem::Kept;

use crate::{
    flat::FlatTree, Direction, FlatTreeBuilder, NodeOrToken, SyntaxKind, SyntaxText, TextRange,
    TextSize, TokenAtOffset, WalkEvent,
};

struct FlatRoot {
    /// The cursors into this tree and its parts; unused in a part's root.
    rc: Cell<u32>,
    tree: Arc<FlatTree>,
    /// For a part's root: the file's root, which owns it, and the lazy node it is the part of.
    file: Option<(ptr::NonNull<FlatRoot>, u32)>,
    /// For a file's root: the roots of the parts cursors entered, by their lazy node; kept
    /// under the tree's tag, as the tree is ([`FlatRoot::parts_of`]).
    parts: RefCell<Map<u32, ptr::NonNull<FlatRoot>, FixedState, Kept>>,
}

impl FlatRoot {
    /// An empty table of parts for a root over `tree`, in the tree's tag: allocates nothing
    /// until a cursor enters a part.
    fn parts_of(tree: &FlatTree) -> RefCell<Map<u32, ptr::NonNull<FlatRoot>, FixedState, Kept>> {
        let alloc = Kept(tree.tag());
        RefCell::new(Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }))
    }
}

impl Drop for FlatRoot {
    fn drop(&mut self) {
        for (_, part) in self.parts.get_mut().drain() {
            // SAFETY: a part's root is made by `part_root` from a box and freed only here, once
            // (`drain`), when no cursor counts its file's root, so none points into the part.
            // Freeing it earlier would leave those cursors reading freed memory.
            drop(unsafe { Box::from_raw(part.as_ptr()) })
        }
    }
}

/// What a cursor points at: element `at` of the tree of `root`.
struct Ref {
    root: ptr::NonNull<FlatRoot>,
    at: u32,
}

impl Clone for Ref {
    #[inline]
    fn clone(&self) -> Self {
        flat(&owner(self.root)).inc_rc();
        Ref { root: self.root, at: self.at }
    }
}

impl Drop for Ref {
    #[inline]
    fn drop(&mut self) {
        let owner = owner(self.root);
        if flat(&owner).dec_rc() {
            // SAFETY: a file's root is made by `new_flat_root` from a box, and this was the
            // last cursor counting it (every cursor into its parts counts it too), so nothing
            // reads it after. A count off by one would free it under a live cursor.
            drop(unsafe { Box::from_raw(owner.as_ptr()) })
        }
    }
}

#[inline]
fn flat(root: &ptr::NonNull<FlatRoot>) -> &FlatRoot {
    // SAFETY: a root lives while a cursor counts it (its own, or its file's for a part's), and
    // every root this module passes is kept so by a cursor its holder has (the module's
    // notes); the reference is borrowed from that pointer. Roots are only read through shared
    // references (counts and parts are cells). A root freed early would be read after free.
    unsafe { root.as_ref() }
}

/// The root that owns `root` and counts the cursors into it: the file's for a part's.
#[inline]
fn owner(root: ptr::NonNull<FlatRoot>) -> ptr::NonNull<FlatRoot> {
    match flat(&root).file {
        Some((file, _)) => file,
        None => root,
    }
}

impl FlatRoot {
    /// The root of the part of lazy node `at` of this file's tree, made the first time.
    fn part_root(&self, this: ptr::NonNull<FlatRoot>, at: u32) -> ptr::NonNull<FlatRoot> {
        debug_assert!(self.file.is_none(), "a part has no lazy nodes");
        if let Some(&part) = self.parts.borrow().get(&at) {
            return part;
        }
        // clone: once per part, the first time a cursor enters it
        let tree = Arc::clone(self.tree.part(at));
        let parts = FlatRoot::parts_of(&tree);
        let part = FlatRoot { rc: Cell::new(0), tree, file: Some((this, at)), parts };
        // alloc: once per part, the first time a cursor enters it
        let part = ptr::NonNull::from(Box::leak(Box::new(part)));
        self.parts.borrow_mut().insert(at, part);
        part
    }

    #[inline]
    fn inc_rc(&self) {
        let rc = match self.rc.get().checked_add(1) {
            Some(it) => it,
            None => std::process::abort(),
        };
        self.rc.set(rc)
    }

    #[inline]
    fn dec_rc(&self) -> bool {
        let rc = self.rc.get() - 1;
        self.rc.set(rc);
        rc == 0
    }
}

/// A cursor at element `at` of the flat tree `root`: at the lazy node for a part's root.
#[inline]
fn flat_ref(root: ptr::NonNull<FlatRoot>, at: u32) -> Ref {
    let (root, at) = match flat(&root).file {
        Some(lazy) if at == 0 => lazy,
        Some(_) | None => (root, at),
    };
    flat(&owner(root)).inc_rc();
    Ref { root, at }
}

#[inline]
fn flat_element(root: ptr::NonNull<FlatRoot>, at: u32) -> SyntaxElement {
    let token = flat(&root).tree.is_token(at);
    let element = flat_ref(root, at);
    match token {
        true => NodeOrToken::Token(SyntaxToken(element)),
        false => NodeOrToken::Node(SyntaxNode(element)),
    }
}

/// Where the children of element `at` of `root` are: a lazy node's in its part, under the
/// part's root.
#[inline]
fn inner(root: ptr::NonNull<FlatRoot>, at: u32) -> (ptr::NonNull<FlatRoot>, u32) {
    match flat(&root).tree.is_lazy(at) {
        true => (flat(&root).part_root(root, at), 0),
        false => (root, at),
    }
}

/// The parent of element `at` of `root`: the lazy node for a child of a part's root.
#[inline]
fn up(root: ptr::NonNull<FlatRoot>, at: u32) -> Option<(ptr::NonNull<FlatRoot>, u32)> {
    let parent = flat(&root).tree.parent(at)?;
    Some(match flat(&root).file {
        Some(lazy) if parent == 0 => lazy,
        Some(_) | None => (root, parent),
    })
}

impl Ref {
    /// [`inner`] of this cursor, the tree borrowed from the cursor: where its children are.
    #[inline]
    fn inner_tree(&self) -> (&FlatTree, u32) {
        // Borrow the part through the file tree. No cursor escapes to need a part root.
        let tree = self.tree();
        match tree.is_lazy(self.at) {
            true => (tree.part(self.at), 0),
            false => (tree, self.at),
        }
    }
}

/// What stepping down by `child_or_token_at_range` from element `at` of `root` finds first
/// of `kind` and `range`, a range that is not empty. The arrays' search sees a lazy node as
/// a node without children, so when it finds nothing and the range is inside a lazy node,
/// the search goes on in its part: what is above the lazy node was searched already.
fn flat_node_at_range(
    root: ptr::NonNull<FlatRoot>,
    at: u32,
    range: TextRange,
    kind: SyntaxKind,
) -> Option<SyntaxNode> {
    let (root, at) = inner(root, at);
    let tree = &flat(&root).tree;
    if let Some(found) = tree.node_at_range(at, range, kind) {
        return Some(SyntaxNode(flat_ref(root, found)));
    }
    let lazy = tree
        .last_starting(at, range.start())
        .filter(|&it| tree.is_lazy(it) && tree.range(it).contains_range(range))?;
    let (part, at) = inner(root, lazy);
    flat(&part).tree.node_at_range(at, range, kind).map(|it| SyntaxNode(flat_ref(part, it)))
}

/// Gives `builder` `element` and its subtree, the parts of its lazy nodes in it.
pub(crate) fn copy_element(builder: &mut FlatTreeBuilder, element: &SyntaxElement) {
    match element {
        NodeOrToken::Token(token) => builder.token(token.kind(), token.text()),
        NodeOrToken::Node(node) => copy_node(builder, node),
    }
}

/// Gives `builder` `node` and its subtree, as [`copy_element`].
pub(crate) fn copy_node(builder: &mut FlatTreeBuilder, node: &SyntaxNode) {
    for event in node.preorder_with_tokens() {
        match event {
            WalkEvent::Enter(NodeOrToken::Node(it)) => builder.start_node(it.kind()),
            WalkEvent::Enter(NodeOrToken::Token(it)) => builder.token(it.kind(), it.text()),
            WalkEvent::Leave(NodeOrToken::Node(_)) => builder.finish_node(),
            WalkEvent::Leave(NodeOrToken::Token(_)) => {}
        }
    }
}

pub type SyntaxElement = NodeOrToken<SyntaxNode, SyntaxToken>;

impl<N: Eq, T> NodeOrToken<N, T> {
    /// Walk past empty subtrees, climbing only as far as the requested root.
    /// A next/previous token search can cross every ancestor in the file.
    pub(crate) fn edge_token(
        mut self,
        root: Option<&N>,
        child: impl Fn(&N) -> Option<Self>,
        sibling: impl Fn(&N) -> Option<Self>,
        parent: impl Fn(&N) -> Option<N>,
    ) -> Option<T> {
        loop {
            let mut node = match self {
                Self::Node(node) => node,
                Self::Token(token) => return Some(token),
            };
            self = match child(&node) {
                Some(first) => first,
                None => loop {
                    if Some(&node) == root {
                        return None;
                    }
                    if let Some(next) = sibling(&node) {
                        break next;
                    }
                    node = parent(&node)?;
                },
            };
        }
    }
}

#[derive(Clone)]
pub struct SyntaxNode(Ref);

#[derive(Clone)]
pub struct SyntaxToken(Ref);

impl Ref {
    #[inline]
    fn tree(&self) -> &FlatTree {
        &flat(&self.root).tree
    }

    #[inline]
    fn kind(&self) -> SyntaxKind {
        self.tree().kind(self.at)
    }

    #[inline]
    fn text_range(&self) -> TextRange {
        self.tree().range(self.at)
    }

    #[inline]
    fn index(&self) -> usize {
        self.tree().index(self.at)
    }

    #[inline]
    fn parent(&self) -> Option<SyntaxNode> {
        up(self.root, self.at).map(|(root, it)| SyntaxNode(flat_ref(root, it)))
    }

    #[inline]
    fn tree_top(&self) -> SyntaxNode {
        SyntaxNode(flat_ref(owner(self.root), 0))
    }

    fn debug_cursor(&self, name: &str, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct(name)
            .field("kind", &self.kind())
            .field("text_range", &self.text_range())
            .finish()
    }

    #[inline]
    fn next_sibling_or_token(&self) -> Option<SyntaxElement> {
        self.tree().next_sibling_or_token(self.at).map(|it| flat_element(self.root, it))
    }

    #[inline]
    fn prev_sibling_or_token(&self) -> Option<SyntaxElement> {
        self.tree().prev_sibling_or_token(self.at).map(|it| flat_element(self.root, it))
    }

    #[inline]
    fn key(&self) -> (*const FlatTree, u32, u32) {
        // Cloning a FlatTree shares the Arc of each already parsed part. Children
        // in the two files have distinct parents even when their part is shared.
        let (file, part) = match flat(&self.root).file {
            Some(location) => location,
            None => (self.root, crate::view::NodeId::FILE),
        };
        (Arc::as_ptr(&flat(&file).tree), part, self.at)
    }
}

impl SyntaxNode {
    /// The root of a flat tree.
    pub fn new_flat_root(tree: Arc<FlatTree>) -> SyntaxNode {
        assert!(!tree.is_empty() && !tree.is_token(0), "a tree's root is a node");
        let parts = FlatRoot::parts_of(&tree);
        let root = FlatRoot { rc: Cell::new(1), tree, file: None, parts };
        // alloc: once per tree, its root's count and parts
        let root = ptr::NonNull::from(Box::leak(Box::new(root)));
        SyntaxNode(Ref { root, at: 0 })
    }

    /// Whether this is a lazy node whose part is not parsed yet. Never parses.
    #[inline]
    pub fn is_lazy(&self) -> bool {
        let tree = self.0.tree();
        tree.is_lazy(self.0.at) && !tree.is_parsed(self.0.at)
    }

    /// The flat tree this node is in: a lazy node's part for a node inside it. Always `Some`.
    pub fn flat_tree(&self) -> Option<&Arc<FlatTree>> {
        Some(&flat(&self.0.root).tree)
    }

    /// The flat tree this node is in and the node's number in it: a lazy node's part for a
    /// node inside it, the file's tree for the lazy node itself. Always `Some`.
    #[inline]
    pub fn flat(&self) -> Option<(&Arc<FlatTree>, u32)> {
        Some((&flat(&self.0.root).tree, self.0.at))
    }

    /// Element `at` of the flat tree this node is in.
    #[inline]
    pub fn flat_element(&self, at: u32) -> SyntaxElement {
        flat_element(self.0.root, at)
    }

    /// This node, for a walk that reads the arrays: every node is in a flat tree.
    #[inline]
    pub fn to_flat(&self) -> SyntaxNode {
        // clone: the owned cursor the signature returns, a count bump
        self.clone()
    }

    /// The first child node whose kind `pred` accepts.
    #[inline]
    pub fn child_where(&self, mut pred: impl FnMut(SyntaxKind) -> bool) -> Option<SyntaxNode> {
        let (root, at) = inner(self.0.root, self.0.at);
        let tree = &flat(&root).tree;
        let child = tree.children(at).find(|&it| pred(tree.kind(it)))?;
        Some(SyntaxNode(flat_ref(root, child)))
    }

    /// The nearest of this node and its ancestors whose kind `pred` accepts.
    #[inline]
    pub fn ancestor_where(&self, mut pred: impl FnMut(SyntaxKind) -> bool) -> Option<SyntaxNode> {
        let (mut root, mut it) = (self.0.root, self.0.at);
        while !pred(flat(&root).tree.kind(it)) {
            (root, it) = up(root, it)?;
        }
        Some(SyntaxNode(flat_ref(root, it)))
    }

    /// The first child token of `kind`.
    #[inline]
    pub fn child_token(&self, kind: SyntaxKind) -> Option<SyntaxToken> {
        let (root, at) = inner(self.0.root, self.0.at);
        let tree = &flat(&root).tree;
        let token =
            tree.children_with_tokens(at).find(|&it| tree.is_token(it) && tree.kind(it) == kind)?;
        Some(SyntaxToken(flat_ref(root, token)))
    }

    /// The child nodes, each step taking the next whose kind a predicate accepts.
    #[inline]
    pub fn children_where(&self) -> SyntaxNodeChildrenWhere {
        let (root, at) = inner(self.0.root, self.0.at);
        let end = flat(&root).tree.end(at);
        // clone: keeps `root` alive while the iterator lives, a count bump
        SyntaxNodeChildrenWhere { _parent: self.clone(), root, next: at + 1, end }
    }

    /// An independent copy of the subtree rooted at this node: a tree of its own whose text
    /// starts at 0, its lazy nodes lazy.
    pub fn clone_subtree(&self) -> SyntaxNode {
        let (root, at) = (self.0.root, self.0.at);
        let tree = &flat(&root).tree;
        // A sourced root can begin at zero yet cover only a prefix of the file.
        let whole = at == 0 && flat(&root).file.is_none()
            && usize::from(tree.range(0).len()) == tree.text().len();
        match whole {
            true => SyntaxNode(flat_ref(root, 0)),
            // alloc: the copy's tree, shared by its cursors as every tree is
            false => SyntaxNode::new_flat_root(Arc::new(tree.subtree(at))),
        }
    }

    /// [`SyntaxNode::clone_subtree`] with the nodes `elided` under this one, in order and
    /// disjoint, each replaced by an empty node of its kind (`FlatTree::subtree_without`):
    /// what is left of the copy's text and elements, made without copying the elided ones.
    /// They must be in this node's flat tree (its part's, for a lazy node).
    pub fn clone_subtree_without<'a>(
        &self,
        elided: impl ExactSizeIterator<Item = &'a SyntaxNode>,
    ) -> SyntaxNode {
        if elided.len() == 0 {
            return self.clone_subtree();
        }
        let (root, at) = inner(self.0.root, self.0.at);
        let tree = &flat(&root).tree;
        let numbers = elided.map(|node| {
            let (of, it) = (&flat(&node.0.root).tree, node.0.at);
            assert!(
                Arc::ptr_eq(of, tree),
                "the elided {:?} at {:?} is not in the flat tree of the {:?} it is cut from",
                node.kind(),
                node.text_range(),
                self.kind(),
            );
            it
        });
        // alloc: the elided nodes' numbers, once per copy
        let numbers: Vec<u32> = numbers.collect();
        // alloc: the copy's tree, shared by its cursors as every tree is
        SyntaxNode::new_flat_root(Arc::new(tree.subtree_without(at, &numbers, None)))
    }

    /// The root of a new tree, the one this node is in but with this node's children (and
    /// tokens) at `range` replaced by copies of `with`. Only the text and structure carry
    /// over: the new tree's text is its own, its lazy nodes parsed into it, so its ranges
    /// start at 0 whatever this tree's did.
    pub fn splice_children(&self, range: Range<usize>, with: &[SyntaxElement]) -> SyntaxNode {
        self.splice_children_with(range, |builder| {
            with.iter().for_each(|it| copy_element(builder, it))
        })
    }

    /// [`SyntaxNode::splice_children`] with `with` giving the builder the copies, once.
    pub(crate) fn splice_children_with(
        &self,
        range: Range<usize>,
        mut with: impl FnMut(&mut FlatTreeBuilder),
    ) -> SyntaxNode {
        let top = self.tree_top();
        let mut builder = FlatTreeBuilder::with_capacity(usize::from(top.text_range().len()));
        let mut walk = top.preorder_with_tokens();
        while let Some(event) = walk.next() {
            match event {
                WalkEvent::Enter(NodeOrToken::Node(node)) if node == *self => {
                    builder.start_node(node.kind());
                    let len = node.children_with_tokens().count();
                    assert!(
                        range.start <= range.end && range.end <= len,
                        "children {range:?} of a {:?} of {} children",
                        node.kind(),
                        len,
                    );
                    for (i, it) in node.children_with_tokens().enumerate() {
                        if i == range.start {
                            with(&mut builder);
                        }
                        if !range.contains(&i) {
                            copy_element(&mut builder, &it);
                        }
                    }
                    if range.start == len {
                        with(&mut builder);
                    }
                    // The walk's next event is now leaving `node`, which finishes it.
                    walk.skip_subtree();
                }
                WalkEvent::Enter(NodeOrToken::Node(it)) => builder.start_node(it.kind()),
                WalkEvent::Enter(NodeOrToken::Token(it)) => builder.token(it.kind(), it.text()),
                WalkEvent::Leave(NodeOrToken::Node(_)) => builder.finish_node(),
                WalkEvent::Leave(NodeOrToken::Token(_)) => {}
            }
        }
        // alloc: the spliced tree, shared by its cursors as every tree is
        SyntaxNode::new_flat_root(Arc::new(builder.finish()))
    }

    #[inline]
    pub fn text(&self) -> SyntaxText {
        // clone: the text holds its node, a count bump
        SyntaxText::new(self.clone())
    }

    /// The text of the node's first child, when that is a token.
    #[inline]
    pub fn first_child_token_text(&self) -> Option<&str> {
        let (tree, at) = self.0.inner_tree();
        let first = tree.first_child_or_token(at).filter(|&it| tree.is_token(it))?;
        Some(tree.token_text(first))
    }

    #[inline]
    pub fn ancestors(&self) -> impl Iterator<Item = SyntaxNode> {
        // clone: the walk's owned first cursor, a count bump
        iter::successors(Some(self.clone()), SyntaxNode::parent)
    }

    #[inline]
    pub fn children(&self) -> SyntaxNodeChildren {
        SyntaxNodeChildren::new(self)
    }

    #[inline]
    pub fn children_with_tokens(&self) -> SyntaxElementChildren {
        SyntaxElementChildren::new(self)
    }

    pub fn first_child(&self) -> Option<SyntaxNode> {
        let (root, at) = inner(self.0.root, self.0.at);
        flat(&root).tree.first_child(at).map(|it| SyntaxNode(flat_ref(root, it)))
    }

    pub fn last_child(&self) -> Option<SyntaxNode> {
        let (root, at) = inner(self.0.root, self.0.at);
        let tree = &flat(&root).tree;
        tree.node_at_or_before(tree.last_child_or_token(at))
            .map(|it| SyntaxNode(flat_ref(root, it)))
    }

    pub fn first_child_or_token(&self) -> Option<SyntaxElement> {
        let (root, at) = inner(self.0.root, self.0.at);
        flat(&root).tree.first_child_or_token(at).map(|it| flat_element(root, it))
    }

    pub fn last_child_or_token(&self) -> Option<SyntaxElement> {
        let (root, at) = inner(self.0.root, self.0.at);
        flat(&root).tree.last_child_or_token(at).map(|it| flat_element(root, it))
    }

    pub fn next_sibling(&self) -> Option<SyntaxNode> {
        let root = self.0.root;
        flat(&root).tree.next_sibling(self.0.at).map(|it| SyntaxNode(flat_ref(root, it)))
    }

    pub fn prev_sibling(&self) -> Option<SyntaxNode> {
        let root = self.0.root;
        let tree = &flat(&root).tree;
        tree.node_at_or_before(tree.prev_sibling_or_token(self.0.at))
            .map(|it| SyntaxNode(flat_ref(root, it)))
    }

    pub fn first_token(&self) -> Option<SyntaxToken> {
        self.first_child_or_token()?.edge_token(
            Some(self),
            |node| node.first_child_or_token(),
            |node| node.next_sibling_or_token(),
            |node| node.parent(),
        )
    }

    pub fn last_token(&self) -> Option<SyntaxToken> {
        self.last_child_or_token()?.edge_token(
            Some(self),
            |node| node.last_child_or_token(),
            |node| node.prev_sibling_or_token(),
            |node| node.parent(),
        )
    }

    #[inline]
    pub fn siblings(&self, direction: Direction) -> impl Iterator<Item = SyntaxNode> {
        // clone: the walk's owned first cursor, a count bump
        iter::successors(Some(self.clone()), move |node| match direction {
            Direction::Next => node.next_sibling(),
            Direction::Prev => node.prev_sibling(),
        })
    }

    #[inline]
    pub fn descendants(&self) -> impl Iterator<Item = SyntaxNode> {
        self.preorder().filter_map(|event| event.entered())
    }

    #[inline]
    pub fn descendants_with_tokens(&self) -> impl Iterator<Item = SyntaxElement> {
        self.preorder_with_tokens().filter_map(|event| event.entered())
    }

    #[inline]
    pub fn preorder(&self) -> Preorder {
        // clone: the walk's owned start, a count bump
        Preorder::new(self.clone())
    }

    #[inline]
    pub fn preorder_with_tokens(&self) -> PreorderWithTokens {
        // clone: the walk's owned start, a count bump
        PreorderWithTokens::new(self.clone())
    }

    pub fn token_at_offset(&self, offset: TextSize) -> TokenAtOffset<SyntaxToken> {
        TokenAtOffset::at(self, self.text_range(), offset, |node, byte| {
            let (root, at) = inner(node.0.root, node.0.at);
            let leaf = flat(&root).tree.last_starting(at, byte)?;
            Some(flat_element(root, leaf))
        })
    }

    pub fn covering_element(&self, range: TextRange) -> SyntaxElement {
        // clone: keep the owned result when no child covers the range, a count bump
        let start: SyntaxElement = NodeOrToken::Node(self.clone());
        start.covering(
            range,
            |it| it.text_range(),
            |node, range| node.child_or_token_at_range(range),
        )
    }

    /// What stepping down by `child_or_token_at_range` from this node finds first of `kind`
    /// and `range`, when the range is not empty; `None` when it is, for the caller to step.
    pub(crate) fn flat_node_at_range(
        &self,
        range: TextRange,
        kind: SyntaxKind,
    ) -> Option<Option<SyntaxNode>> {
        (!range.is_empty()).then(|| flat_node_at_range(self.0.root, self.0.at, range, kind))
    }

    pub fn child_or_token_at_range(&self, range: TextRange) -> Option<SyntaxElement> {
        let (root, at) = inner(self.0.root, self.0.at);
        flat(&root).tree.child_at_range(at, range).map(|it| flat_element(root, it))
    }
}

impl SyntaxToken {
    #[inline]
    pub fn text(&self) -> &str {
        self.0.tree().token_text(self.0.at)
    }

    #[inline]
    pub fn ancestors(&self) -> impl Iterator<Item = SyntaxNode> {
        core::iter::successors(self.parent(), SyntaxNode::parent)
    }

    pub fn next_token(&self) -> Option<SyntaxToken> {
        self.next_sibling_or_token()
            .or_else(|| self.ancestors().find_map(|it| it.next_sibling_or_token()))?
            .edge_token(
                None,
                |node| node.first_child_or_token(),
                |node| node.next_sibling_or_token(),
                |node| node.parent(),
            )
    }

    pub fn prev_token(&self) -> Option<SyntaxToken> {
        self.prev_sibling_or_token()
            .or_else(|| self.ancestors().find_map(|it| it.prev_sibling_or_token()))?
            .edge_token(
                None,
                |node| node.last_child_or_token(),
                |node| node.prev_sibling_or_token(),
                |node| node.parent(),
            )
    }
}

impl SyntaxElement {
    #[inline]
    fn siblings_with_tokens(self, direction: Direction) -> impl Iterator<Item = Self> {
        iter::successors(Some(self), move |el| match direction {
            Direction::Next => el.next_sibling_or_token(),
            Direction::Prev => el.prev_sibling_or_token(),
        })
    }

    #[inline]
    pub fn text_range(&self) -> TextRange {
        self.dispatch(SyntaxNode::text_range, SyntaxToken::text_range)
    }

    #[inline]
    pub fn index(&self) -> usize {
        self.dispatch(SyntaxNode::index, SyntaxToken::index)
    }

    #[inline]
    pub fn kind(&self) -> SyntaxKind {
        self.dispatch(SyntaxNode::kind, SyntaxToken::kind)
    }

    #[inline]
    pub fn parent(&self) -> Option<SyntaxNode> {
        self.dispatch(SyntaxNode::parent, SyntaxToken::parent)
    }

    #[inline]
    pub fn ancestors(&self) -> impl Iterator<Item = SyntaxNode> {
        let first = match self {
            // clone: the walk's owned first cursor, a count bump
            NodeOrToken::Node(it) => Some(it.clone()),
            NodeOrToken::Token(it) => it.parent(),
        };
        iter::successors(first, SyntaxNode::parent)
    }

    #[inline]
    pub fn tree_top(&self) -> SyntaxNode {
        self.dispatch(SyntaxNode::tree_top, SyntaxToken::tree_top)
    }

    pub fn first_token(&self) -> Option<SyntaxToken> {
        // clone: the owned token the signature returns, a count bump
        self.dispatch(SyntaxNode::first_token, |it| Some(it.clone()))
    }

    pub fn last_token(&self) -> Option<SyntaxToken> {
        // clone: the owned token the signature returns, a count bump
        self.dispatch(SyntaxNode::last_token, |it| Some(it.clone()))
    }

    pub fn next_sibling_or_token(&self) -> Option<SyntaxElement> {
        self.dispatch(SyntaxNode::next_sibling_or_token, SyntaxToken::next_sibling_or_token)
    }

    pub fn prev_sibling_or_token(&self) -> Option<SyntaxElement> {
        self.dispatch(SyntaxNode::prev_sibling_or_token, SyntaxToken::prev_sibling_or_token)
    }
}

// region: impls

impl SyntaxNode {
    #[inline]
    pub fn kind(&self) -> SyntaxKind {
        self.0.kind()
    }

    #[inline]
    pub fn text_range(&self) -> TextRange {
        self.0.text_range()
    }

    #[inline]
    pub fn index(&self) -> usize {
        self.0.index()
    }

    #[inline]
    pub fn parent(&self) -> Option<SyntaxNode> {
        self.0.parent()
    }

    #[inline]
    pub fn tree_top(&self) -> SyntaxNode {
        self.0.tree_top()
    }

    pub fn next_sibling_or_token(&self) -> Option<SyntaxElement> {
        self.0.next_sibling_or_token()
    }

    pub fn prev_sibling_or_token(&self) -> Option<SyntaxElement> {
        self.0.prev_sibling_or_token()
    }

    #[inline]
    pub fn siblings_with_tokens(
        &self,
        direction: Direction,
    ) -> impl Iterator<Item = SyntaxElement> {
        // clone: the walk's owned first cursor, a count bump
        SyntaxElement::from(self.clone()).siblings_with_tokens(direction)
    }
}

impl PartialEq for SyntaxNode {
    #[inline]
    fn eq(&self, other: &SyntaxNode) -> bool {
        self.0.key() == other.0.key()
    }
}

impl Eq for SyntaxNode {}

impl Hash for SyntaxNode {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.key().hash(state);
    }
}

impl fmt::Debug for SyntaxNode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.debug_cursor("SyntaxNode", f)
    }
}

impl From<SyntaxNode> for SyntaxElement {
    #[inline]
    fn from(value: SyntaxNode) -> SyntaxElement {
        NodeOrToken::Node(value)
    }
}

impl SyntaxToken {
    #[inline]
    pub fn kind(&self) -> SyntaxKind {
        self.0.kind()
    }

    #[inline]
    pub fn text_range(&self) -> TextRange {
        self.0.text_range()
    }

    #[inline]
    pub fn index(&self) -> usize {
        self.0.index()
    }

    #[inline]
    pub fn parent(&self) -> Option<SyntaxNode> {
        self.0.parent()
    }

    #[inline]
    pub fn tree_top(&self) -> SyntaxNode {
        self.0.tree_top()
    }

    pub fn next_sibling_or_token(&self) -> Option<SyntaxElement> {
        self.0.next_sibling_or_token()
    }

    pub fn prev_sibling_or_token(&self) -> Option<SyntaxElement> {
        self.0.prev_sibling_or_token()
    }

    #[inline]
    pub fn siblings_with_tokens(
        &self,
        direction: Direction,
    ) -> impl Iterator<Item = SyntaxElement> {
        // clone: the walk's owned first cursor, a count bump
        SyntaxElement::from(self.clone()).siblings_with_tokens(direction)
    }
}

impl PartialEq for SyntaxToken {
    #[inline]
    fn eq(&self, other: &SyntaxToken) -> bool {
        self.0.key() == other.0.key()
    }
}

impl Eq for SyntaxToken {}

impl Hash for SyntaxToken {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.key().hash(state);
    }
}

impl fmt::Debug for SyntaxToken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.debug_cursor("SyntaxToken", f)
    }
}

impl From<SyntaxToken> for SyntaxElement {
    #[inline]
    fn from(value: SyntaxToken) -> SyntaxElement {
        NodeOrToken::Token(value)
    }
}

impl fmt::Display for SyntaxNode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Plain display needs only the source slice, even for unexpanded lazy bodies.
        // Explicit padding and truncation still apply to each token individually.
        if f.width().is_none() && f.precision().is_none() {
            let text = self.text_range().checked_slice(self.0.tree().text()).ok_or(fmt::Error)?;
            return f.write_str(text);
        }
        self.preorder_with_tokens()
            .filter_map(|event| match event {
                WalkEvent::Enter(NodeOrToken::Token(token)) => Some(token),
                WalkEvent::Enter(NodeOrToken::Node(_)) | WalkEvent::Leave(_) => None,
            })
            .try_for_each(|it| fmt::Display::fmt(&it, f))
    }
}

impl fmt::Display for SyntaxToken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self.text(), f)
    }
}

// endregion

// region: iterators

#[derive(Clone, Debug)]
pub struct SyntaxNodeChildren {
    next: Option<SyntaxNode>,
}

impl SyntaxNodeChildren {
    fn new(parent: &SyntaxNode) -> SyntaxNodeChildren {
        SyntaxNodeChildren { next: parent.first_child() }
    }
}

impl Iterator for SyntaxNodeChildren {
    type Item = SyntaxNode;
    fn next(&mut self) -> Option<SyntaxNode> {
        self.next.take().map(|next| {
            self.next = next.next_sibling();
            next
        })
    }
}

/// The child nodes of a node whose kinds a predicate accepts, from
/// [`SyntaxNode::children_where`], read off the arrays: only those taken are made cursors.
#[derive(Clone, Debug)]
pub struct SyntaxNodeChildrenWhere {
    /// The node whose children these are (in its part when it is a lazy node), keeping
    /// `root` alive.
    _parent: SyntaxNode,
    root: ptr::NonNull<FlatRoot>,
    next: u32,
    end: u32,
}

impl SyntaxNodeChildrenWhere {
    /// The next child whose kind `pred` accepts.
    #[inline]
    pub fn next_where(&mut self, mut pred: impl FnMut(SyntaxKind) -> bool) -> Option<SyntaxNode> {
        let root = self.root;
        let tree = &flat(&root).tree;
        while self.next < self.end {
            let it = self.next;
            self.next = tree.end(it);
            if !tree.is_token(it) && pred(tree.kind(it)) {
                return Some(SyntaxNode(flat_ref(root, it)));
            }
        }
        None
    }
}

#[derive(Clone, Debug)]
pub struct SyntaxElementChildren {
    next: Option<SyntaxElement>,
}

impl SyntaxElementChildren {
    fn new(parent: &SyntaxNode) -> SyntaxElementChildren {
        SyntaxElementChildren { next: parent.first_child_or_token() }
    }
}

impl Iterator for SyntaxElementChildren {
    type Item = SyntaxElement;
    fn next(&mut self) -> Option<SyntaxElement> {
        self.next.take().map(|next| {
            self.next = next.next_sibling_or_token();
            next
        })
    }
}

/// A walk of a node's subtree in preorder. Each step is taken when asked for, after a
/// [`Preorder::skip_subtree`] of the one before: entering a lazy node never moves into it, so
/// skipping it leaves its part unparsed.
#[derive(Debug, Clone)]
pub struct Preorder {
    start: SyntaxNode,
    /// The event returned last, `None` before the first and after the last.
    last: Option<WalkEvent<SyntaxNode>>,
    done: bool,
    skip_subtree: bool,
}

impl Preorder {
    fn new(start: SyntaxNode) -> Preorder {
        Preorder { start, last: None, done: false, skip_subtree: false }
    }

    /// Leaves the node entered last without walking its subtree; after a leave, leaves the
    /// parent without walking the siblings after.
    pub fn skip_subtree(&mut self) {
        self.skip_subtree = true;
    }
}

impl Iterator for Preorder {
    type Item = WalkEvent<SyntaxNode>;

    fn next(&mut self) -> Option<WalkEvent<SyntaxNode>> {
        let skip = core::mem::take(&mut self.skip_subtree);
        let event: Option<WalkEvent<SyntaxNode>> = WalkEvent::step(
            &self.start,
            self.last.take(),
            self.done,
            skip,
            |it| it.first_child(),
            |it| it.next_sibling(),
            |it| it.parent(),
        );
        self.done = event.is_none();
        // clone: the next step is taken from the event returned, a count bump
        self.last = event.clone();
        event
    }
}

/// [`Preorder`] with tokens, each step taken when asked for as there.
#[derive(Debug, Clone)]
pub struct PreorderWithTokens {
    start: SyntaxElement,
    /// The event returned last, `None` before the first and after the last.
    last: Option<WalkEvent<SyntaxElement>>,
    done: bool,
    skip_subtree: bool,
}

impl PreorderWithTokens {
    fn new(start: SyntaxNode) -> PreorderWithTokens {
        PreorderWithTokens { start: start.into(), last: None, done: false, skip_subtree: false }
    }

    /// As [`Preorder::skip_subtree`].
    pub fn skip_subtree(&mut self) {
        self.skip_subtree = true;
    }
}

impl Iterator for PreorderWithTokens {
    type Item = WalkEvent<SyntaxElement>;

    fn next(&mut self) -> Option<WalkEvent<SyntaxElement>> {
        let skip = core::mem::take(&mut self.skip_subtree);
        let event: Option<WalkEvent<SyntaxElement>> = WalkEvent::step(
            &self.start,
            self.last.take(),
            self.done,
            skip,
            |it| it.as_node()?.first_child_or_token(),
            |it| it.next_sibling_or_token(),
            |it| it.parent().map(NodeOrToken::Node),
        );
        self.done = event.is_none();
        // clone: the next step is taken from the event returned, a count bump
        self.last = event.clone();
        event
    }
}
// endregion

#[cfg(test)]
mod tests {
    use std::{boxed::Box, string::String, sync::Arc, vec::Vec};

    use super::SyntaxNode;
    use crate::{FlatTree, FlatTreeBuilder, SyntaxKind, Text, TextRange};

    const FILE: SyntaxKind = SyntaxKind(1);
    const BODY: SyntaxKind = SyntaxKind(2);
    const WORD: SyntaxKind = SyntaxKind(3);
    const STATEMENT: SyntaxKind = SyntaxKind(4);

    #[test]
    fn token_walks_skip_empty_branches_but_stay_inside_the_requested_subtree() {
        let mut builder = FlatTreeBuilder::new();
        builder.start_node(FILE);
        for text in ["a", "b", ""] {
            builder.start_node(BODY);
            builder.start_node(STATEMENT);
            builder.finish_node();
            builder.finish_node();
            if !text.is_empty() {
                builder.token(WORD, text);
            }
        }
        builder.finish_node();
        let root = SyntaxNode::new_flat_root(Arc::new(builder.finish()));
        let Some(first) = root.first_token() else { panic!("missing first token") };
        let Some(last) = root.last_token() else { panic!("missing last token") };
        assert_eq!((first.text(), last.text()), ("a", "b"));
        assert_eq!(first.next_token().as_ref(), Some(&last));
        assert_eq!(last.prev_token().as_ref(), Some(&first));
        assert!(first.prev_token().is_none());
        assert!(last.next_token().is_none());
        for empty in root.children() {
            assert!(empty.first_token().is_none());
            assert!(empty.last_token().is_none());
        }
    }

    /// A body's part: the body, one statement, its text one word.
    fn expand(
        kind: SyntaxKind,
        source: &Text,
        range: TextRange,
        _: u32,
    ) -> (FlatTree, Vec<(TextRange, Box<str>)>) {
        let mut builder = FlatTreeBuilder::sourced_range(source.clone(), range);
        builder.start_node(kind);
        builder.start_node(STATEMENT);
        builder.token(WORD, &source[range]);
        builder.finish_node();
        builder.finish_node();
        (builder.finish(), Vec::new())
    }

    /// The counted roots: a cursor into a part keeps its file's root, and the part's, after
    /// every other cursor is gone, and the last cursor frees both (each root holds its tree's
    /// `Arc`, so the counts show which roots live).
    #[test]
    fn a_cursor_into_a_part_keeps_its_file_and_the_last_frees_both() {
        let Ok(mut builder) = FlatTreeBuilder::sourced(String::from("ab{cd}").into()) else {
            panic!("the six-byte source must fit in a flat tree");
        };
        builder.start_node(FILE);
        builder.token(WORD, "ab");
        builder.lazy(BODY, 4);
        builder.finish_node();
        builder.expand_with(expand, 0);
        let tree = Arc::new(builder.finish());
        let root = SyntaxNode::new_flat_root(Arc::clone(&tree));
        let Some(body) = root.first_child() else { panic!("missing lazy body") };
        assert_eq!((body.kind(), body.is_lazy()), (BODY, true));
        let Some(statement) = body.first_child() else { panic!("missing expanded statement") };
        let part = Arc::clone(tree.part(2));
        assert_eq!(Arc::strong_count(&part), 3, "the tree's, the part's root's and this one");
        drop((root, body));
        assert_eq!(statement.kind(), STATEMENT);
        assert_eq!(statement.text_range(), TextRange::new(2.into(), 6.into()));
        let Some(up) = statement.parent() else { panic!("statement lost its parent") };
        assert_eq!((up.kind(), up.parent().map(|it| it.kind())), (BODY, Some(FILE)));
        assert_eq!(up.first_child_token_text(), None, "the body's first child is a statement");
        assert_eq!(statement.first_child_token_text(), Some("{cd}"));
        drop(up);
        assert_eq!((Arc::strong_count(&tree), Arc::strong_count(&part)), (2, 3));
        drop(statement);
        assert_eq!((Arc::strong_count(&tree), Arc::strong_count(&part)), (1, 2));
    }
}
