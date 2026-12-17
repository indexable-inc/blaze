use core::fmt;

use crate::{FlatTree, TextRange, TextSize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NodeOrToken<N, T> {
    Node(N),
    Token(T),
}

impl<N, T> NodeOrToken<N, T> {
    pub fn into_node(self) -> Option<N> {
        match self {
            NodeOrToken::Node(node) => Some(node),
            NodeOrToken::Token(_) => None,
        }
    }

    pub fn into_token(self) -> Option<T> {
        match self {
            NodeOrToken::Node(_) => None,
            NodeOrToken::Token(token) => Some(token),
        }
    }

    pub fn as_node(&self) -> Option<&N> {
        match self {
            NodeOrToken::Node(node) => Some(node),
            NodeOrToken::Token(_) => None,
        }
    }

    pub fn as_token(&self) -> Option<&T> {
        match self {
            NodeOrToken::Node(_) => None,
            NodeOrToken::Token(token) => Some(token),
        }
    }

    #[inline]
    pub(crate) fn dispatch<R>(&self, node: impl FnOnce(&N) -> R, token: impl FnOnce(&T) -> R) -> R {
        match self {
            Self::Node(it) => node(it),
            Self::Token(it) => token(it),
        }
    }

    pub(crate) fn covering(
        mut self,
        range: TextRange,
        range_of: impl Fn(&Self) -> TextRange,
        child: impl Fn(&N, TextRange) -> Option<Self>,
    ) -> Self {
        loop {
            if !range_of(&self).contains_range(range) {
                return self;
            }
            match self.as_node().and_then(|node| child(node, range)) {
                Some(it) => self = it,
                None => return self,
            }
        }
    }
}

impl<N: fmt::Display, T: fmt::Display> fmt::Display for NodeOrToken<N, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NodeOrToken::Node(node) => fmt::Display::fmt(node, f),
            NodeOrToken::Token(token) => fmt::Display::fmt(token, f),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Direction {
    Next,
    Prev,
}

/// `WalkEvent` describes tree walking process.
#[derive(Debug, Copy, Clone)]
pub enum WalkEvent<T> {
    /// Fired before traversing the node.
    Enter(T),
    /// Fired after the node is traversed.
    Leave(T),
}

impl<T> WalkEvent<T> {
    /// An empty range can belong to either side of a boundary or several empty siblings.
    /// Keep the usual descent's tie break, then search only subtrees touching the offset.
    pub(crate) fn find_empty<I: Iterator<Item = Self>>(
        mut walk: I,
        range: TextRange,
        skip: impl Fn(&mut I),
        range_of: impl Fn(&T) -> TextRange,
        matches_kind: impl Fn(&T) -> bool,
    ) -> Option<T> {
        while let Some(event) = walk.next() {
            if let Self::Enter(node) = event {
                let span = range_of(&node);
                if span.start() > range.start() {
                    break;
                }
                if !span.contains_range(range) {
                    skip(&mut walk);
                } else if span == range && matches_kind(&node) {
                    return Some(node);
                }
            }
        }
        None
    }

    pub(crate) fn entered(self) -> Option<T> {
        match self {
            Self::Enter(it) => Some(it),
            Self::Leave(_) => None,
        }
    }

    pub fn map<F: FnOnce(T) -> U, U>(self, f: F) -> WalkEvent<U> {
        match self {
            WalkEvent::Enter(it) => WalkEvent::Enter(f(it)),
            WalkEvent::Leave(it) => WalkEvent::Leave(f(it)),
        }
    }
}

/// There might be zero, one or two leaves at a given offset.
#[derive(Clone, Debug)]
pub enum TokenAtOffset<T> {
    /// No leaves at offset -- possible for the empty file.
    None,
    /// Only a single leaf at offset.
    Single(T),
    /// Offset is exactly between two leaves.
    Between(T, T),
}

impl<T> TokenAtOffset<T> {
    pub fn map<F: Fn(T) -> U, U>(self, f: F) -> TokenAtOffset<U> {
        match self {
            TokenAtOffset::None => TokenAtOffset::None,
            TokenAtOffset::Single(it) => TokenAtOffset::Single(f(it)),
            TokenAtOffset::Between(l, r) => TokenAtOffset::Between(f(l), f(r)),
        }
    }

    /// Convert to option, preferring the right leaf in case of a tie.
    pub fn right_biased(self) -> Option<T> {
        match self {
            TokenAtOffset::None => None,
            TokenAtOffset::Single(node) => Some(node),
            TokenAtOffset::Between(_, right) => Some(right),
        }
    }

    /// Convert to option, preferring the left leaf in case of a tie.
    pub fn left_biased(self) -> Option<T> {
        match self {
            TokenAtOffset::None => None,
            TokenAtOffset::Single(node) => Some(node),
            TokenAtOffset::Between(left, _) => Some(left),
        }
    }
}

impl<T> Iterator for TokenAtOffset<T> {
    type Item = T;

    fn next(&mut self) -> Option<T> {
        match core::mem::replace(self, TokenAtOffset::None) {
            TokenAtOffset::None => None,
            TokenAtOffset::Single(node) => {
                *self = TokenAtOffset::None;
                Some(node)
            }
            TokenAtOffset::Between(left, right) => {
                *self = TokenAtOffset::Single(right);
                Some(left)
            }
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        match self {
            TokenAtOffset::None => (0, Some(0)),
            TokenAtOffset::Single(_) => (1, Some(1)),
            TokenAtOffset::Between(_, _) => (2, Some(2)),
        }
    }
}

impl<T> ExactSizeIterator for TokenAtOffset<T> {}

impl FlatTree {
    /// Scan backwards from a last child or previous sibling, skipping tokens.
    pub(crate) fn node_at_or_before(&self, mut at: Option<u32>) -> Option<u32> {
        while let Some(it) = at {
            if !self.is_token(it) {
                return Some(it);
            }
            at = self.prev_sibling_or_token(it);
        }
        None
    }
}

impl<T: Clone + Eq> WalkEvent<T> {
    /// One preorder step. Skipping on entry omits children, skipping on exit omits siblings.
    #[inline]
    pub(crate) fn step(
        start: &T,
        last: Option<Self>,
        done: bool,
        skip: bool,
        child: impl FnOnce(&T) -> Option<T>,
        sibling: impl FnOnce(&T) -> Option<T>,
        parent: impl FnOnce(&T) -> Option<T>,
    ) -> Option<Self> {
        match last {
            None if done => None,
            // clone: the walk keeps its start to stop at and returns entering it
            None => Some(Self::Enter(start.clone())),
            Some(Self::Enter(it)) => Some(match if skip { None } else { child(&it) } {
                Some(next) => Self::Enter(next),
                None => Self::Leave(it),
            }),
            Some(Self::Leave(it)) if &it == start => None,
            Some(Self::Leave(it)) => match if skip { None } else { sibling(&it) } {
                Some(next) => Some(Self::Enter(next)),
                None => parent(&it).map(Self::Leave),
            },
        }
    }
}

impl<T: Eq> TokenAtOffset<T> {
    pub(crate) fn at<N>(
        node: &N,
        range: TextRange,
        offset: TextSize,
        leaf: impl Fn(&N, TextSize) -> Option<NodeOrToken<N, T>>,
    ) -> Self {
        if range.is_empty() || !range.contains_inclusive(offset) {
            return Self::None;
        }

        // Binary search jumps directly to a token or a lazy leaf. A parsed
        // part has no lazy nodes, so there is at most one more search.
        let token = |byte| match leaf(node, byte)? {
            NodeOrToken::Token(it) => Some(it),
            NodeOrToken::Node(lazy) => leaf(&lazy, byte)?.into_token(),
        };
        let left = (offset > range.start()).then(|| token(offset - TextSize::from(1))).flatten();
        let right = (offset < range.end()).then(|| token(offset)).flatten();
        match (left, right) {
            (Some(left), Some(right)) if left != right => Self::Between(left, right),
            (Some(it), Some(_) | None) | (None, Some(it)) => Self::Single(it),
            (None, None) => Self::None,
        }
    }
}

pub(crate) fn debug_tree<N: fmt::Debug, T: fmt::Debug>(
    f: &mut fmt::Formatter<'_>,
    events: impl Iterator<Item = WalkEvent<NodeOrToken<N, T>>>,
) -> fmt::Result {
    let mut level = 0usize;
    for event in events {
        match event {
            WalkEvent::Enter(element) => {
                // A chain would otherwise emit quadratic whitespace. Keep its exact depth.
                if level > 64 {
                    write!(f, "[depth {level}] ")?;
                } else {
                    for _ in 0..level {
                        f.write_str("  ")?;
                    }
                }
                match element {
                    NodeOrToken::Node(node) => writeln!(f, "{node:?}")?,
                    NodeOrToken::Token(token) => writeln!(f, "{token:?}")?,
                }
                level += 1;
            }
            WalkEvent::Leave(_) => level = level.checked_sub(1).ok_or(fmt::Error)?,
        }
    }
    if level == 0 { Ok(()) } else { Err(fmt::Error) }
}

pub(crate) fn debug_token(
    f: &mut fmt::Formatter<'_>,
    kind: impl fmt::Debug,
    range: TextRange,
    text: &str,
) -> fmt::Result {
    write!(f, "{kind:?}@{range:?}")?;
    if text.len() < 25 {
        return write!(f, " {text:?}");
    }
    let prefix = (21..25).find_map(|cut| text.get(..cut)).ok_or(fmt::Error)?;
    // alloc: debug output only, quote the truncated text together with the ellipsis
    let text = std::format!("{prefix} ...");
    write!(f, " {text:?}")
}
