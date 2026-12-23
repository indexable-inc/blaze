//! Borrowed views of a [`FlatTree`]'s elements: [`Node`] and [`Token`], `Copy`, `Send` and
//! `Sync`, each the tree it is in and its number there. Nothing is counted, cloned or
//! allocated to make one, move one or walk with one: every step is arithmetic on the tree's
//! arrays. A view lives as long as the borrow of its tree; what must outlive it keeps the
//! element's [`NodeId`] (and finds it again with [`Node::at`]) or an `AstPtr`.
//!
//! Lazy nodes are transparent, as for the cursors: going down into one enters its part
//! ([`FlatTree::part`], parsed then, once), whose root stands for the lazy node itself, and going
//! up or sideways out of a part's children comes back to the file's tree. A view never stands at
//! a part's root element: that element is the lazy node, so equal elements are equal views.

use core::{
    fmt,
    hash::{Hash, Hasher},
    iter,
    marker::PhantomData,
};
use std::{sync::Arc, vec::Vec};

use crate::{
    flat::FlatTree, Direction, FlatTreeBuilder, Language, NodeOrToken, SyntaxKind, TextRange,
    TextSize, TokenAtOffset, WalkEvent,
};

/// Where an element is in a file's tree: its number `at` in the file's tree when `part` is
/// [`NodeId::FILE`], else its number in the part of the file's lazy node `part`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct NodeId {
    pub part: u32,
    pub at: u32,
}

impl NodeId {
    /// The `part` of an element of the file's tree itself.
    pub const FILE: u32 = u32::MAX;
}

const _: () = assert!(core::mem::size_of::<NodeId>() == 8);

/// The tree an element is in: the file's (`part == NodeId::FILE`, `tree == file`) or the part
/// of the file's lazy node `part`.
#[derive(Clone, Copy)]
struct Place<'t> {
    file: &'t Arc<FlatTree>,
    tree: &'t FlatTree,
    part: u32,
}

impl<'t> Place<'t> {
    #[inline]
    fn key(self, at: u32) -> (*const FlatTree, u32, u32) {
        (Arc::as_ptr(self.file), self.part, at)
    }

    #[inline]
    fn file(file: &'t Arc<FlatTree>) -> Place<'t> {
        Place { file, tree: file, part: NodeId::FILE }
    }

    /// Where the children of element `at` are: in its part, under the part's root, for a lazy
    /// node. Parts have no lazy nodes of their own.
    #[inline]
    fn inner(self, at: u32) -> (Place<'t>, u32) {
        match self.tree.is_lazy(at) {
            true => (Place { file: self.file, tree: self.tree.part(at), part: at }, 0),
            false => (self, at),
        }
    }

    /// The parent of element `at`: the lazy node for a child of a part's root.
    #[inline]
    fn up(self, at: u32) -> Option<(Place<'t>, u32)> {
        let parent = self.tree.parent(at)?;
        Some(match self.part != NodeId::FILE && parent == 0 {
            true => (Place::file(self.file), self.part),
            false => (self, parent),
        })
    }

    /// Element `at` of this tree, the lazy node for a part's root.
    #[inline]
    fn resolve(self, at: u32) -> (Place<'t>, u32) {
        match self.part != NodeId::FILE && at == 0 {
            true => (Place::file(self.file), self.part),
            false => (self, at),
        }
    }

    #[inline]
    fn node<L: Language>(self, at: u32) -> Node<'t, L> {
        let (place, at) = self.resolve(at);
        Node { file: place.file, tree: place.tree, part: place.part, at, _l: PhantomData }
    }

    /// Token `at` of this tree; a part's root is a node, so no token needs resolving.
    #[inline]
    fn token<L: Language>(self, at: u32) -> Token<'t, L> {
        Token { file: self.file, tree: self.tree, part: self.part, at, _l: PhantomData }
    }

    #[inline]
    fn element<L: Language>(self, at: u32) -> Element<'t, L> {
        match self.tree.is_token(at) {
            true => NodeOrToken::Token(self.token(at)),
            false => NodeOrToken::Node(self.node(at)),
        }
    }
}

/// A node of a flat tree, borrowed: 24 bytes, `Copy`.
#[derive(Clone, Copy)]
pub struct Node<'t, L: Language> {
    file: &'t Arc<FlatTree>,
    tree: &'t FlatTree,
    part: u32,
    at: u32,
    _l: PhantomData<L>,
}

/// A token of a flat tree, borrowed: 24 bytes, `Copy`.
#[derive(Clone, Copy)]
pub struct Token<'t, L: Language> {
    file: &'t Arc<FlatTree>,
    tree: &'t FlatTree,
    part: u32,
    at: u32,
    _l: PhantomData<L>,
}

pub type Element<'t, L> = NodeOrToken<Node<'t, L>, Token<'t, L>>;

// Nodes and tokens share file-relative identity and navigation. Only nodes can have children.
impl<'t, L: Language> Node<'t, L> {
    #[inline]
    fn place(self) -> Place<'t> {
        Place { file: self.file, tree: self.tree, part: self.part }
    }

    /// Where this element is in its file's tree.
    #[inline]
    pub fn id(self) -> NodeId {
        NodeId { part: self.part, at: self.at }
    }

    /// The file's tree this element is in, the root's for a node in a part.
    #[inline]
    pub fn file(self) -> &'t FlatTree {
        self.file
    }

    /// [`Self::file`], shared: a count of it (`Arc::clone`) keeps the tree past this view's
    /// borrow, to be viewed again by [`Node::at`].
    #[inline]
    pub fn shared_file(self) -> &'t Arc<FlatTree> {
        self.file
    }

    /// Tree and index of this element. A lazy node belongs to the file's tree,
    /// its children to its part.
    #[inline]
    pub fn flat(self) -> (&'t FlatTree, u32) {
        (self.tree, self.at)
    }

    #[inline]
    pub fn kind(self) -> L::Kind {
        L::kind_from_raw(self.raw_kind())
    }

    #[inline]
    pub fn raw_kind(self) -> SyntaxKind {
        self.tree.kind(self.at)
    }

    #[inline]
    pub fn text_range(self) -> TextRange {
        self.tree.range(self.at)
    }

    #[inline]
    pub fn index(self) -> usize {
        self.tree.index(self.at)
    }

    #[inline]
    pub fn parent(self) -> Option<Node<'t, L>> {
        self.place().up(self.at).map(|(place, it)| place.node(it))
    }

    /// The root of the file's tree this element is in.
    #[inline]
    pub fn tree_top(self) -> Node<'t, L> {
        Place::file(self.file).node(0)
    }

    #[inline]
    pub fn next_sibling_or_token(self) -> Option<Element<'t, L>> {
        let place = self.place();
        place.tree.next_sibling_or_token(self.at).map(|it| place.element(it))
    }

    #[inline]
    pub fn prev_sibling_or_token(self) -> Option<Element<'t, L>> {
        let place = self.place();
        place.tree.prev_sibling_or_token(self.at).map(|it| place.element(it))
    }

    #[inline]
    pub fn siblings_with_tokens(
        self,
        direction: Direction,
    ) -> SiblingsWithTokens<'t, L> {
        SiblingsWithTokens { next: Some(Element::from(self)), direction }
    }
}

impl<L: Language> PartialEq for Node<'_, L> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.place().key(self.at) == other.place().key(other.at)
    }
}

impl<L: Language> Eq for Node<'_, L> {}

impl<L: Language> Hash for Node<'_, L> {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.place().key(self.at).hash(state);
    }
}

impl<L: Language> fmt::Display for Node<'_, L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.text())
    }
}

impl<'t, L: Language> From<Node<'t, L>> for Element<'t, L> {
    #[inline]
    fn from(value: Node<'t, L>) -> Element<'t, L> {
        NodeOrToken::Node(value)
    }
}

impl<'t, L: Language> Token<'t, L> {
    #[inline]
    fn place(self) -> Place<'t> {
        Place { file: self.file, tree: self.tree, part: self.part }
    }

    /// Where this element is in its file's tree.
    #[inline]
    pub fn id(self) -> NodeId {
        NodeId { part: self.part, at: self.at }
    }

    /// The file's tree this element is in, the root's for a node in a part.
    #[inline]
    pub fn file(self) -> &'t FlatTree {
        self.file
    }

    /// [`Self::file`], shared: a count of it (`Arc::clone`) keeps the tree past this view's
    /// borrow, to be viewed again by [`Node::at`].
    #[inline]
    pub fn shared_file(self) -> &'t Arc<FlatTree> {
        self.file
    }

    /// Tree and index of this element. A lazy node belongs to the file's tree,
    /// its children to its part.
    #[inline]
    pub fn flat(self) -> (&'t FlatTree, u32) {
        (self.tree, self.at)
    }

    #[inline]
    pub fn kind(self) -> L::Kind {
        L::kind_from_raw(self.raw_kind())
    }

    #[inline]
    pub fn raw_kind(self) -> SyntaxKind {
        self.tree.kind(self.at)
    }

    #[inline]
    pub fn text_range(self) -> TextRange {
        self.tree.range(self.at)
    }

    #[inline]
    pub fn index(self) -> usize {
        self.tree.index(self.at)
    }

    #[inline]
    pub fn parent(self) -> Option<Node<'t, L>> {
        self.place().up(self.at).map(|(place, it)| place.node(it))
    }

    /// The root of the file's tree this element is in.
    #[inline]
    pub fn tree_top(self) -> Node<'t, L> {
        Place::file(self.file).node(0)
    }

    #[inline]
    pub fn next_sibling_or_token(self) -> Option<Element<'t, L>> {
        let place = self.place();
        place.tree.next_sibling_or_token(self.at).map(|it| place.element(it))
    }

    #[inline]
    pub fn prev_sibling_or_token(self) -> Option<Element<'t, L>> {
        let place = self.place();
        place.tree.prev_sibling_or_token(self.at).map(|it| place.element(it))
    }

    #[inline]
    pub fn siblings_with_tokens(
        self,
        direction: Direction,
    ) -> SiblingsWithTokens<'t, L> {
        SiblingsWithTokens { next: Some(Element::from(self)), direction }
    }
}

impl<L: Language> PartialEq for Token<'_, L> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.place().key(self.at) == other.place().key(other.at)
    }
}

impl<L: Language> Eq for Token<'_, L> {}

impl<L: Language> Hash for Token<'_, L> {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.place().key(self.at).hash(state);
    }
}

impl<L: Language> fmt::Display for Token<'_, L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.text())
    }
}

impl<'t, L: Language> From<Token<'t, L>> for Element<'t, L> {
    #[inline]
    fn from(value: Token<'t, L>) -> Element<'t, L> {
        NodeOrToken::Token(value)
    }
}

impl<'t, L: Language> Node<'t, L> {
    /// The root of `tree`, which is a node.
    #[inline]
    pub fn root(tree: &'t Arc<FlatTree>) -> Node<'t, L> {
        assert!(!tree.is_empty() && !tree.is_token(0), "a tree's root is a node");
        Place::file(tree).node(0)
    }

    /// The element `id` names in the file's tree `file`, parsing its part if it is in one that
    /// was not parsed yet.
    #[inline]
    pub fn at(file: &'t Arc<FlatTree>, id: NodeId) -> Element<'t, L> {
        let place = match id.part {
            NodeId::FILE => Place::file(file),
            part => Place { file, tree: file.part(part), part },
        };
        place.element(id.at)
    }

    #[inline]
    fn inner(self) -> (Place<'t>, u32) {
        self.place().inner(self.at)
    }

    /// The node's text: one slice of the source its tree shares.
    #[inline]
    pub fn text(self) -> &'t str {
        let Some(text) = self.text_range().checked_slice(self.tree.text()) else {
            panic!("a node must span a valid UTF-8 slice of its tree's source");
        };
        text
    }

    /// Whether this is a lazy node whose part is not parsed yet. Never parses.
    #[inline]
    pub fn is_lazy(self) -> bool {
        self.tree.is_lazy(self.at) && !self.tree.is_parsed(self.at)
    }

    #[inline]
    pub fn ancestors(self) -> impl Iterator<Item = Node<'t, L>> {
        iter::successors(Some(self), |it| it.parent())
    }

    #[inline]
    pub fn children(self) -> Children<'t, L> {
        let (place, at) = self.inner();
        Children { place, next: at + 1, end: place.tree.end(at), _l: PhantomData }
    }

    #[inline]
    pub fn children_with_tokens(self) -> ChildrenWithTokens<'t, L> {
        let (place, at) = self.inner();
        ChildrenWithTokens { place, next: at + 1, end: place.tree.end(at), _l: PhantomData }
    }

    #[inline]
    pub fn first_child(self) -> Option<Node<'t, L>> {
        let (place, at) = self.inner();
        place.tree.first_child(at).map(|it| place.node(it))
    }

    pub fn last_child(self) -> Option<Node<'t, L>> {
        let (place, at) = self.inner();
        let tree = place.tree;
        tree.node_at_or_before(tree.last_child_or_token(at))
            .map(|it| place.node(it))
    }

    #[inline]
    pub fn first_child_or_token(self) -> Option<Element<'t, L>> {
        let (place, at) = self.inner();
        place.tree.first_child_or_token(at).map(|it| place.element(it))
    }

    #[inline]
    pub fn last_child_or_token(self) -> Option<Element<'t, L>> {
        let (place, at) = self.inner();
        place.tree.last_child_or_token(at).map(|it| place.element(it))
    }

    #[inline]
    pub fn next_sibling(self) -> Option<Node<'t, L>> {
        let place = self.place();
        place.tree.next_sibling(self.at).map(|it| place.node(it))
    }

    pub fn prev_sibling(self) -> Option<Node<'t, L>> {
        let place = self.place();
        let tree = place.tree;
        tree.node_at_or_before(tree.prev_sibling_or_token(self.at))
            .map(|it| place.node(it))
    }

    pub fn first_token(self) -> Option<Token<'t, L>> {
        self.first_child_or_token()?.edge_token(
            Some(&self),
            |node| node.first_child_or_token(),
            |node| node.next_sibling_or_token(),
            |node| node.parent(),
        )
    }

    pub fn last_token(self) -> Option<Token<'t, L>> {
        self.last_child_or_token()?.edge_token(
            Some(&self),
            |node| node.last_child_or_token(),
            |node| node.prev_sibling_or_token(),
            |node| node.parent(),
        )
    }

    #[inline]
    pub fn siblings(self, direction: Direction) -> impl Iterator<Item = Node<'t, L>> {
        iter::successors(Some(self), move |node| match direction {
            Direction::Next => node.next_sibling(),
            Direction::Prev => node.prev_sibling(),
        })
    }

    /// This node and the nodes under it, in preorder: a scan of the element numbers.
    #[inline]
    pub fn descendants(self) -> Descendants<'t, L> {
        Descendants { scan: Scan::new(self.place(), self.at), _l: PhantomData }
    }

    /// This node and the elements under it, in preorder: a scan of the element numbers.
    #[inline]
    pub fn descendants_with_tokens(self) -> DescendantsWithTokens<'t, L> {
        DescendantsWithTokens { scan: Scan::new(self.place(), self.at), _l: PhantomData }
    }

    /// [`Self::descendants_with_tokens`] with each element's range. The walk carries the
    /// running offset, so a token's range is one add and a node's end at most a kept start and
    /// seven lengths, where asking each element's `text_range` reads up to fifteen words.
    #[inline]
    pub fn descendants_with_ranges(self) -> DescendantsWithRanges<'t, L> {
        DescendantsWithRanges {
            scan: Scan::new(self.place(), self.at),
            offset: self.tree.offset(self.at),
            after_part: 0,
            _l: PhantomData,
        }
    }

    #[inline]
    pub fn preorder(self) -> Preorder<'t, L> {
        Preorder { start: self, last: None, done: false, skip_subtree: false }
    }

    #[inline]
    pub fn preorder_with_tokens(self) -> PreorderWithTokens<'t, L> {
        let start = NodeOrToken::Node(self);
        PreorderWithTokens { start, last: None, done: false, skip_subtree: false }
    }

    /// The first child node whose kind `pred` accepts.
    #[inline]
    pub fn child_where(self, mut pred: impl FnMut(L::Kind) -> bool) -> Option<Node<'t, L>> {
        let (place, at) = self.inner();
        let tree = place.tree;
        let child = tree.children(at).find(|&it| pred(L::kind_from_raw(tree.kind(it))))?;
        Some(place.node(child))
    }

    /// The nearest of this node and its ancestors whose kind `pred` accepts.
    #[inline]
    pub fn ancestor_where(self, mut pred: impl FnMut(L::Kind) -> bool) -> Option<Node<'t, L>> {
        let (mut place, mut it) = (self.place(), self.at);
        while !pred(L::kind_from_raw(place.tree.kind(it))) {
            (place, it) = place.up(it)?;
        }
        Some(place.node(it))
    }

    /// The first child token of `kind`.
    #[inline]
    pub fn child_token(self, kind: L::Kind) -> Option<Token<'t, L>> {
        let (place, at) = self.inner();
        let (tree, kind) = (place.tree, L::kind_to_raw(kind));
        let token =
            tree.children_with_tokens(at).find(|&it| tree.is_token(it) && tree.kind(it) == kind)?;
        Some(place.token(token))
    }

    /// The text of the node's first child, when that is a token.
    #[inline]
    pub fn first_child_token_text(self) -> Option<&'t str> {
        let (place, at) = self.inner();
        let tree = place.tree;
        let first = tree.first_child_or_token(at).filter(|&it| tree.is_token(it))?;
        Some(tree.token_text(first))
    }

    pub fn token_at_offset(self, offset: TextSize) -> TokenAtOffset<Token<'t, L>> {
        TokenAtOffset::at(&self, self.text_range(), offset, |node, byte| {
            let (place, at) = node.inner();
            let leaf = place.tree.last_starting(at, byte)?;
            Some(place.element(leaf))
        })
    }

    /// The deepest element holding `range`, or this node for an outside range.
    pub fn covering_element(self, range: TextRange) -> Element<'t, L> {
        let start: Element<'t, L> = NodeOrToken::Node(self);
        start.covering(
            range,
            |it| it.text_range(),
            |node, range| node.child_or_token_at_range(range),
        )
    }

    /// The child or token holding `range`, found by binary search.
    #[inline]
    pub fn child_or_token_at_range(self, range: TextRange) -> Option<Element<'t, L>> {
        let (place, at) = self.inner();
        place.tree.child_at_range(at, range).map(|it| place.element(it))
    }

    /// The first node of `kind` at `range` that stepping down from this node by
    /// [`Self::child_or_token_at_range`] finds: for a range that is not empty, from the bottom
    /// up, in steps as many as the nodes around the range no larger than it. If descent
    /// misses an empty range, also search the other subtrees touching that offset.
    pub fn descendant_at_range(self, range: TextRange, kind: L::Kind) -> Option<Node<'t, L>> {
        if range.is_empty() {
            return iter::successors(Some(self), |it| {
                it.child_or_token_at_range(range)?.into_node()
            })
            .find(|it| it.text_range() == range && it.kind() == kind)
            .or_else(|| {
                WalkEvent::find_empty(
                    self.preorder(),
                    range,
                    Preorder::skip_subtree,
                    |node| node.text_range(),
                    |node| node.kind() == kind,
                )
            });
        }
        let raw = L::kind_to_raw(kind);
        let (place, at) = self.inner();
        let tree = place.tree;
        if let Some(found) = tree.node_at_range(at, range, raw) {
            return Some(place.node(found));
        }
        // The arrays see a lazy node as a node without children, so what is not found above it
        // may be in its part.
        let lazy = tree
            .last_starting(at, range.start())
            .filter(|&it| tree.is_lazy(it) && tree.range(it).contains_range(range))?;
        let (part, at) = place.inner(lazy);
        part.tree.node_at_range(at, range, raw).map(|it| part.node(it))
    }

    /// An independent copy of this node's subtree: a tree of its own whose text starts at 0,
    /// its lazy nodes lazy.
    pub fn subtree(self) -> FlatTree {
        self.tree.subtree(self.at)
    }

    /// [`Self::subtree`] with the nodes `elided` under this one, ascending and disjoint, each
    /// replaced by an empty node of its kind ([`FlatTree::subtree_without`]): the cursors'
    /// `clone_subtree_without`. They must be in the tree this node's children are in (its
    /// part's, for a lazy node).
    pub fn subtree_without(self, elided: &[Node<'t, L>]) -> FlatTree {
        self.subtree_without_in(elided, None)
    }

    /// [`Self::subtree_without`] with every elided node replaced by an empty node of
    /// `placeholder`, whatever its own kind: a copy that an edit turning an elided node into one
    /// of another kind leaves the same.
    pub fn subtree_without_as(self, elided: &[Node<'t, L>], placeholder: L::Kind) -> FlatTree {
        self.subtree_without_in(elided, Some(L::kind_to_raw(placeholder)))
    }

    fn subtree_without_in(
        self,
        elided: &[Node<'t, L>],
        placeholder: Option<SyntaxKind>,
    ) -> FlatTree {
        if elided.is_empty() {
            return self.subtree();
        }
        let (place, at) = self.inner();
        let numbers = elided.iter().map(|node| {
            assert!(
                core::ptr::eq(node.tree, place.tree),
                "the elided {:?} at {:?} is not in the flat tree of the {:?} it is cut from",
                node.kind(),
                node.text_range(),
                self.kind(),
            );
            node.at
        });
        // alloc: the elided nodes' numbers, once per copy
        let numbers: Vec<u32> = numbers.collect();
        place.tree.subtree_without(at, &numbers, placeholder)
    }
}

impl<'t, L: Language> Token<'t, L> {
    #[inline]
    pub fn text(self) -> &'t str {
        self.tree.token_text(self.at)
    }

    /// The ancestors of this token, its parent first.
    #[inline]
    pub fn parent_ancestors(self) -> impl Iterator<Item = Node<'t, L>> {
        iter::successors(self.parent(), |it| it.parent())
    }

    /// [`Self::parent_ancestors`].
    #[inline]
    pub fn ancestors(self) -> impl Iterator<Item = Node<'t, L>> {
        self.parent_ancestors()
    }

    /// The next token in the tree, not necessarily a sibling.
    pub fn next_token(self) -> Option<Token<'t, L>> {
        self.next_sibling_or_token()
            .or_else(|| self.parent_ancestors().find_map(|it| it.next_sibling_or_token()))?
            .edge_token(
                None,
                |node| node.first_child_or_token(),
                |node| node.next_sibling_or_token(),
                |node| node.parent(),
            )
    }

    /// The previous token in the tree, not necessarily a sibling.
    pub fn prev_token(self) -> Option<Token<'t, L>> {
        self.prev_sibling_or_token()
            .or_else(|| self.parent_ancestors().find_map(|it| it.prev_sibling_or_token()))?
            .edge_token(
                None,
                |node| node.last_child_or_token(),
                |node| node.prev_sibling_or_token(),
                |node| node.parent(),
            )
    }
}

/// Sibling elements starting at the supplied node or token.
#[derive(Clone)]
pub struct SiblingsWithTokens<'t, L: Language> {
    next: Option<Element<'t, L>>,
    direction: Direction,
}

impl<'t, L: Language> Iterator for SiblingsWithTokens<'t, L> {
    type Item = Element<'t, L>;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        let current = self.next.take()?;
        self.next = match self.direction {
            Direction::Next => current.next_sibling_or_token(),
            Direction::Prev => current.prev_sibling_or_token(),
        };
        Some(current)
    }
}

impl<'t, L: Language> NodeOrToken<Node<'t, L>, Token<'t, L>> {
    #[inline]
    pub fn id(self) -> NodeId {
        self.dispatch(|it| it.id(), |it| it.id())
    }

    #[inline]
    pub fn text_range(self) -> TextRange {
        self.dispatch(|it| it.text_range(), |it| it.text_range())
    }

    #[inline]
    pub fn index(self) -> usize {
        self.dispatch(|it| it.index(), |it| it.index())
    }

    #[inline]
    pub fn kind(self) -> L::Kind {
        self.dispatch(|it| it.kind(), |it| it.kind())
    }

    #[inline]
    pub fn parent(self) -> Option<Node<'t, L>> {
        self.dispatch(|it| it.parent(), |it| it.parent())
    }

    /// This node and its ancestors, or this token's ancestors.
    #[inline]
    pub fn ancestors(self) -> impl Iterator<Item = Node<'t, L>> {
        let first = match self {
            NodeOrToken::Node(it) => Some(it),
            NodeOrToken::Token(it) => it.parent(),
        };
        iter::successors(first, |it| it.parent())
    }

    #[inline]
    pub fn tree_top(self) -> Node<'t, L> {
        self.dispatch(|it| it.tree_top(), |it| it.tree_top())
    }

    pub fn first_token(self) -> Option<Token<'t, L>> {
        self.dispatch(|it| it.first_token(), |it| Some(*it))
    }

    pub fn last_token(self) -> Option<Token<'t, L>> {
        self.dispatch(|it| it.last_token(), |it| Some(*it))
    }

    #[inline]
    pub fn next_sibling_or_token(self) -> Option<Element<'t, L>> {
        self.dispatch(|it| it.next_sibling_or_token(), |it| it.next_sibling_or_token())
    }

    #[inline]
    pub fn prev_sibling_or_token(self) -> Option<Element<'t, L>> {
        self.dispatch(|it| it.prev_sibling_or_token(), |it| it.prev_sibling_or_token())
    }
}

impl FlatTreeBuilder {
    /// Gives the builder a copy of `element` and its subtree, the parts of its lazy nodes in it.
    pub fn view<L: Language>(&mut self, element: Element<'_, L>) {
        let node = match element {
            NodeOrToken::Token(token) => return self.token(token.raw_kind(), token.text()),
            NodeOrToken::Node(node) => node,
        };
        for event in node.preorder_with_tokens() {
            match event {
                WalkEvent::Enter(NodeOrToken::Node(it)) => self.start_node(it.raw_kind()),
                WalkEvent::Enter(NodeOrToken::Token(it)) => self.token(it.raw_kind(), it.text()),
                WalkEvent::Leave(NodeOrToken::Node(_)) => self.finish_node(),
                WalkEvent::Leave(NodeOrToken::Token(_)) => {}
            }
        }
    }
}

impl<L: Language> fmt::Debug for Node<'_, L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if !f.alternate() {
            return write!(f, "{:?}@{:?}", self.kind(), self.text_range());
        }
        crate::utility_types::debug_tree::<Self, Token<'_, L>>(f, self.preorder_with_tokens())
    }
}

impl<L: Language> fmt::Debug for Token<'_, L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        crate::utility_types::debug_token(f, self.kind(), self.text_range(), self.text())
    }
}

// region: iterators

/// The child nodes of a node, stepping over each child's subtree by its size.
#[derive(Clone)]
pub struct Children<'t, L: Language> {
    place: Place<'t>,
    next: u32,
    end: u32,
    _l: PhantomData<L>,
}

impl<'t, L: Language> Iterator for Children<'t, L> {
    type Item = Node<'t, L>;

    #[inline]
    fn next(&mut self) -> Option<Node<'t, L>> {
        let tree = self.place.tree;
        while self.next < self.end {
            let it = self.next;
            self.next = tree.end(it);
            if !tree.is_token(it) {
                return Some(self.place.node(it));
            }
        }
        None
    }
}

/// The children and tokens of a node, stepping over each child's subtree by its size.
#[derive(Clone)]
pub struct ChildrenWithTokens<'t, L: Language> {
    place: Place<'t>,
    next: u32,
    end: u32,
    _l: PhantomData<L>,
}

impl<'t, L: Language> Iterator for ChildrenWithTokens<'t, L> {
    type Item = Element<'t, L>;

    #[inline]
    fn next(&mut self) -> Option<Element<'t, L>> {
        let it = self.next;
        if it >= self.end {
            return None;
        }
        self.next = self.place.tree.end(it);
        Some(self.place.element(it))
    }
}

/// A scan of the element numbers of a subtree in preorder, into the part of each lazy node it
/// passes and back out (parts have no lazy nodes, so one level).
#[derive(Clone)]
struct Scan<'t> {
    place: Place<'t>,
    next: u32,
    end: u32,
    /// Where the scan goes on in the file's tree once the part it is in ends.
    resume: Option<(u32, u32)>,
}

impl<'t> Scan<'t> {
    #[inline]
    fn new(place: Place<'t>, at: u32) -> Scan<'t> {
        Scan { place, next: at, end: place.tree.end(at), resume: None }
    }

    #[inline]
    fn step(&mut self, tokens: bool) -> Option<(Place<'t>, u32)> {
        loop {
            while self.next < self.end {
                let (place, it) = (self.place, self.next);
                self.next += 1;
                if place.tree.is_lazy(it) {
                    let (part, _) = place.inner(it);
                    self.resume = Some((self.next, self.end));
                    (self.place, self.next, self.end) = (part, 1, part.tree.len());
                    return Some((place, it));
                }
                if tokens || !place.tree.is_token(it) {
                    return Some((place, it));
                }
            }
            let (next, end) = self.resume.take()?;
            (self.place, self.next, self.end) = (Place::file(self.place.file), next, end);
        }
    }
}

#[derive(Clone)]
pub struct Descendants<'t, L: Language> {
    scan: Scan<'t>,
    _l: PhantomData<L>,
}

impl<'t, L: Language> Iterator for Descendants<'t, L> {
    type Item = Node<'t, L>;

    #[inline]
    fn next(&mut self) -> Option<Node<'t, L>> {
        self.scan.step(false).map(|(place, it)| place.node(it))
    }
}

#[derive(Clone)]
pub struct DescendantsWithTokens<'t, L: Language> {
    scan: Scan<'t>,
    _l: PhantomData<L>,
}

impl<'t, L: Language> Iterator for DescendantsWithTokens<'t, L> {
    type Item = Element<'t, L>;

    #[inline]
    fn next(&mut self) -> Option<Element<'t, L>> {
        self.scan.step(true).map(|(place, it)| place.element(it))
    }
}

#[derive(Clone)]
pub struct DescendantsWithRanges<'t, L: Language> {
    scan: Scan<'t>,
    /// Where the next element starts.
    offset: u32,
    /// Where the lazy node whose part the scan is in ends.
    after_part: u32,
    _l: PhantomData<L>,
}

impl<'t, L: Language> Iterator for DescendantsWithRanges<'t, L> {
    type Item = (Element<'t, L>, TextRange);

    #[inline]
    fn next(&mut self) -> Option<(Element<'t, L>, TextRange)> {
        let in_part = self.scan.place.part != NodeId::FILE;
        let (place, it) = self.scan.step(true)?;
        if in_part && place.part == NodeId::FILE {
            self.offset = self.after_part;
        }
        let tree = place.tree;
        let start = self.offset;
        let end = if tree.is_token(it) {
            self.offset = start.checked_add(tree.text_len(it))?;
            self.offset
        } else if tree.is_lazy(it) {
            // A part's elements index the file's source, so its children start where it does.
            self.after_part = start.checked_add(tree.text_len(it))?;
            self.after_part
        } else {
            tree.node_end(it, start)
        };
        Some((place.element(it), TextRange::new(TextSize::from(start), TextSize::from(end))))
    }
}

/// A walk of a node's subtree in preorder. Each step is taken when asked for, after a
/// [`Preorder::skip_subtree`] of the one before: entering a lazy node never moves into it, so
/// skipping it leaves its part unparsed.
#[derive(Clone)]
pub struct Preorder<'t, L: Language> {
    start: Node<'t, L>,
    /// The event returned last, `None` before the first and after the last.
    last: Option<WalkEvent<Node<'t, L>>>,
    done: bool,
    skip_subtree: bool,
}

impl<L: Language> Preorder<'_, L> {
    /// Leaves the node entered last without walking its subtree; after a leave, leaves the
    /// parent without walking the siblings after.
    pub fn skip_subtree(&mut self) {
        self.skip_subtree = true;
    }
}

impl<'t, L: Language> Iterator for Preorder<'t, L> {
    type Item = WalkEvent<Node<'t, L>>;

    fn next(&mut self) -> Option<WalkEvent<Node<'t, L>>> {
        let skip = core::mem::take(&mut self.skip_subtree);
        let event: Option<WalkEvent<Node<'t, L>>> = WalkEvent::step(
            &self.start,
            self.last,
            self.done,
            skip,
            |it| it.first_child(),
            |it| it.next_sibling(),
            |it| it.parent(),
        );
        (self.last, self.done) = (event, event.is_none());
        event
    }
}

/// [`Preorder`] with tokens, each step taken when asked for as there.
#[derive(Clone)]
pub struct PreorderWithTokens<'t, L: Language> {
    start: Element<'t, L>,
    /// The event returned last, `None` before the first and after the last.
    last: Option<WalkEvent<Element<'t, L>>>,
    done: bool,
    skip_subtree: bool,
}

impl<L: Language> PreorderWithTokens<'_, L> {
    /// As [`Preorder::skip_subtree`].
    pub fn skip_subtree(&mut self) {
        self.skip_subtree = true;
    }
}

impl<'t, L: Language> Iterator for PreorderWithTokens<'t, L> {
    type Item = WalkEvent<Element<'t, L>>;

    fn next(&mut self) -> Option<WalkEvent<Element<'t, L>>> {
        let skip = core::mem::take(&mut self.skip_subtree);
        let event: Option<WalkEvent<Element<'t, L>>> = WalkEvent::step(
            &self.start,
            self.last,
            self.done,
            skip,
            |it| it.as_node()?.first_child_or_token(),
            |it| it.next_sibling_or_token(),
            |it| it.parent().map(NodeOrToken::Node),
        );
        (self.last, self.done) = (event, event.is_none());
        event
    }
}

// endregion

#[cfg(test)]
mod tests;
