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
            let here = range_of(&self);
            assert!(here.contains_range(range), "Bad range: node range {here:?}, range {range:?}");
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

impl<T> TokenAtOffset<T> {
    pub(crate) fn at<E: Eq>(
        range: TextRange,
        offset: TextSize,
        child: impl Fn(TextRange) -> Option<E>,
        descend: impl Fn(&E, TextSize) -> Self,
    ) -> Self {
        assert!(
            range.start() <= offset && offset <= range.end(),
            "Bad offset: range {range:?} offset {offset:?}",
        );
        if range.is_empty() {
            return Self::None;
        }

        // Binary search for the children on either side of the offset. At a boundary
        // they differ and each contributes exactly one leaf.
        let one = TextSize::from(1);
        let left = (offset > range.start())
            .then(|| child(TextRange::new(offset - one, offset)))
            .flatten();
        let right = (offset < range.end())
            .then(|| child(TextRange::new(offset, offset + one)))
            .flatten();
        match (left, right) {
            (Some(left), Some(right)) if left != right => {
                match (descend(&left, offset), descend(&right, offset)) {
                    (Self::Single(left), Self::Single(right)) => Self::Between(left, right),
                    (Self::None | Self::Between(..), _)
                    | (Self::Single(_), Self::None | Self::Between(..)) => {
                        unreachable!("each side of a child boundary contributes one token")
                    }
                }
            }
            (Some(it), _) | (None, Some(it)) => descend(&it, offset),
            (None, None) => unreachable!("a node that is not empty has a child at {offset:?}"),
        }
    }
}

pub(crate) fn debug_tree<N: fmt::Debug, T: fmt::Debug>(
    f: &mut fmt::Formatter<'_>,
    events: impl Iterator<Item = WalkEvent<NodeOrToken<N, T>>>,
) -> fmt::Result {
    let mut level = 0;
    for event in events {
        match event {
            WalkEvent::Enter(element) => {
                for _ in 0..level {
                    write!(f, "  ")?;
                }
                match element {
                    NodeOrToken::Node(node) => writeln!(f, "{node:?}")?,
                    NodeOrToken::Token(token) => writeln!(f, "{token:?}")?,
                }
                level += 1;
            }
            WalkEvent::Leave(_) => level -= 1,
        }
    }
    assert_eq!(level, 0);
    Ok(())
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
    let cut = (21..25).find(|&it| text.is_char_boundary(it)).expect("a char is 4 bytes at most");
    // alloc: debug output only, quote the truncated text together with the ellipsis
    let text = std::format!("{} ...", &text[..cut]);
    write!(f, " {text:?}")
}
