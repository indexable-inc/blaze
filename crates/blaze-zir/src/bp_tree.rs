//! A preorder forest in two bits per node, with a range min-max tree over 1,024-bit blocks.
//!
//! The wire format is `BPT1`, a little-endian u32 node count, then the parentheses in
//! little-endian u64 words (least significant bit first, zero padding). Leaf summaries
//! follow in block order as triples of i16. The internal summaries follow in preorder as
//! triples of i32. Each internal node splits its blocks in half, with the extra block on
//! the right. There are exactly B leaves and B-1 internal nodes for B nonempty blocks.
//!
//! Excess at a bit boundary is opens minus closes before that boundary. Each summary holds
//! the final excess and the minimum and maximum over all boundaries, relative to its start.
//! The span length and final excess also give the open count used by rank and select.

use blaze_own::{Alloc, cap::Vec};
use blaze_surface::Item;
use core::{fmt, ops::RangeInclusive};

use crate::scratch::{Guarded, guard};

const MAGIC: [u8; 4] = *b"BPT1";
const HEADER: usize = 8;
const EMPTY_FOREST: &[u8; HEADER] = b"BPT1\0\0\0\0";
const BLOCK: usize = 16 * 64;
const MAX_NODES: u32 = (1 << 30) - 1;

/// Why a balanced-parentheses forest could not be built or read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BpTreeError {
    /// The node count exceeds the format's excess limit or available storage.
    TooManyNodes,
    /// A close had no open node, or the stream ended with open nodes.
    Unbalanced,
    /// The header, size, padding, or range summaries were invalid.
    InvalidEncoding,
}

impl fmt::Display for BpTreeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::TooManyNodes => "the BP forest exceeds the node limit",
            Self::Unbalanced => "the BP forest is unbalanced",
            Self::InvalidEncoding => "the BP forest encoding is invalid",
        })
    }
}

impl core::error::Error for BpTreeError {}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Summary {
    sum: i32,
    min: i32,
    max: i32,
}

impl Summary {
    fn followed_by(self, right: Self) -> Self {
        Self {
            sum: self.sum + right.sum,
            min: self.min.min(self.sum + right.min),
            max: self.max.max(self.sum + right.max),
        }
    }

    fn opens(self, bits: usize) -> Option<u32> {
        // Widen before adding two quantities that can each occupy an i32.
        u32::try_from((i64::try_from(bits).ok()? + i64::from(self.sum)) / 2).ok()
    }
}

#[derive(Clone, Copy, Debug)]
struct Layout {
    nodes: u32,
    bits: usize,
    leaves: usize,
    internal: usize,
    len: usize,
}

impl Layout {
    const EMPTY: Self = Self { nodes: 0, bits: 0, leaves: HEADER, internal: HEADER, len: HEADER };

    fn new(nodes: u32) -> Result<Self, BpTreeError> {
        if nodes > MAX_NODES {
            return Err(BpTreeError::TooManyNodes);
        }
        // At most 2^31 - 2 bits and 2^21 blocks. All offsets below fit
        // even a 32-bit address space, and every excess fits i32.
        let Ok(bits) = usize::try_from(nodes * 2) else {
            return Err(BpTreeError::TooManyNodes);
        };
        let blocks = bits / BLOCK + usize::from(bits % BLOCK != 0);
        let words = bits / 64 + usize::from(bits % 64 != 0);
        let leaves = HEADER + words * 8;
        let internal = leaves + blocks * 6;
        let len = internal + blocks.saturating_sub(1) * 12;
        Ok(Self { nodes, bits, leaves, internal, len })
    }

    fn root(self) -> Segment {
        let blocks = self.bits / BLOCK + usize::from(self.bits % BLOCK != 0);
        Segment { block: 0, blocks, slot: 0 }
    }
}

/// A contiguous run of blocks and its internal summary slot, if it has children.
#[derive(Clone, Copy)]
struct Segment {
    block: usize,
    blocks: usize,
    slot: usize,
}

impl Segment {
    // A nonempty segment with at least two blocks splits into strictly smaller
    // halves. Layout caps the root at 2^21 blocks, so descent takes at most 21 splits.
    fn split(self) -> (Self, Self) {
        let left = self.blocks / 2;
        (
            Self { block: self.block, blocks: left, slot: self.slot + 1 },
            Self { block: self.block + left, blocks: self.blocks - left, slot: self.slot + left },
        )
    }

    fn boundaries(self, layout: Layout) -> (usize, usize) {
        (self.block * BLOCK, ((self.block + self.blocks) * BLOCK).min(layout.bits))
    }

    fn summary_at(self, layout: Layout) -> usize {
        if self.blocks == 1 {
            layout.leaves + self.block * 6
        } else {
            layout.internal + self.slot * 12
        }
    }

    fn summary(self, layout: Layout, bytes: &[u8]) -> Option<Summary> {
        let at = self.summary_at(layout);
        let field = |index: usize| -> Option<i32> {
            if self.blocks == 1 {
                let at = at + index * 2;
                Some(i32::from(i16::from_le_bytes(bytes.get(at..)?.get(..2)?.try_into().ok()?)))
            } else {
                let at = at + index * 4;
                Some(i32::from_le_bytes(bytes.get(at..)?.get(..4)?.try_into().ok()?))
            }
        };
        Some(Summary { sum: field(0)?, min: field(1)?, max: field(2)? })
    }

    fn write(self, layout: Layout, bytes: &mut [u8]) -> Option<Summary> {
        if self.blocks == 0 {
            return None;
        }
        let at = self.summary_at(layout);
        if self.blocks == 1 {
            let (start, end) = self.boundaries(layout);
            let summary = summarize(bytes, start, end);
            for (index, field) in [summary.sum, summary.min, summary.max].into_iter().enumerate() {
                let at = at + index * 2;
                let encoded = i16::try_from(field).ok()?.to_le_bytes();
                bytes.get_mut(at..)?.get_mut(..2)?.copy_from_slice(&encoded);
            }
            Some(summary)
        } else {
            let (left, right) = self.split();
            let summary = left.write(layout, bytes)?.followed_by(right.write(layout, bytes)?);
            for (index, field) in [summary.sum, summary.min, summary.max].into_iter().enumerate() {
                let at = at + index * 4;
                bytes.get_mut(at..)?.get_mut(..4)?.copy_from_slice(&field.to_le_bytes());
            }
            Some(summary)
        }
    }

    fn validate(self, layout: Layout, bytes: &[u8]) -> Result<Summary, BpTreeError> {
        if self.blocks == 0 {
            return Err(BpTreeError::InvalidEncoding);
        }
        let expected = if self.blocks == 1 {
            let (start, end) = self.boundaries(layout);
            summarize(bytes, start, end)
        } else {
            let (left, right) = self.split();
            left.validate(layout, bytes)?.followed_by(right.validate(layout, bytes)?)
        };
        if self.summary(layout, bytes) != Some(expected) {
            return Err(BpTreeError::InvalidEncoding);
        }
        Ok(expected)
    }
}

fn is_open(bytes: &[u8], bit: usize) -> bool {
    bytes.get(HEADER + bit / 8).is_some_and(|byte| *byte & (1 << (bit % 8)) != 0)
}

fn step(bytes: &[u8], bit: usize) -> i32 {
    if is_open(bytes, bit) { 1 } else { -1 }
}

fn summarize(bytes: &[u8], start: usize, end: usize) -> Summary {
    let mut summary = Summary::default();
    for bit in start..end {
        summary.sum += step(bytes, bit);
        summary.min = summary.min.min(summary.sum);
        summary.max = summary.max.max(summary.sum);
    }
    summary
}

/// Builds a forest by appending opens and closes in depth-first order.
pub struct BpTreeBuilder<'a> {
    bytes: Guarded<'a, Vec<u8>>,
    bits: usize,
    nodes: u32,
    depth: u32,
}

impl<'a> BpTreeBuilder<'a> {
    /// Start an empty forest in the caller's allocator.
    pub fn new() -> Self using alloc: Alloc<'a> {
        let bytes = guard(Vec::from_slice(EMPTY_FOREST), alloc);
        Self { bytes, bits: 0, nodes: 0, depth: 0 }
    }

    fn push(&mut self, open: bool) -> Result<(), BpTreeError> {
        if self.bits % 8 == 0 {
            let pushed = with alloc = self.bytes.alloc() { self.bytes.try_push(0) };
            if pushed.is_err() {
                return Err(BpTreeError::TooManyNodes);
            }
        }
        if open {
            *self.bytes.last_mut().ok_or(BpTreeError::InvalidEncoding)? |= 1 << (self.bits % 8);
        }
        self.bits += 1;
        Ok(())
    }

    /// Open a node and return its zero-based preorder ID.
    pub fn open(&mut self) -> Result<u32, BpTreeError> {
        if self.nodes == MAX_NODES {
            return Err(BpTreeError::TooManyNodes);
        }
        let node = self.nodes;
        self.push(true)?;
        self.nodes += 1;
        self.depth += 1;
        Ok(node)
    }

    /// Close the current node.
    pub fn close(&mut self) -> Result<(), BpTreeError> {
        if self.depth == 0 {
            return Err(BpTreeError::Unbalanced);
        }
        self.push(false)?;
        self.depth -= 1;
        Ok(())
    }

    /// Finish the forest and write its range summaries.
    pub fn finish(mut self) -> Result<BpTree<'a>, BpTreeError> {
        if self.depth != 0 {
            return Err(BpTreeError::Unbalanced);
        }
        let layout = Layout::new(self.nodes)?;
        // Both constructors seed the magic from EMPTY_FOREST.
        self.bytes.get_mut(4..HEADER).ok_or(BpTreeError::InvalidEncoding)?
            .copy_from_slice(&self.nodes.to_le_bytes());
        let resized = with alloc = self.bytes.alloc() { self.bytes.try_resize(layout.len, 0) };
        if resized.is_err() {
            return Err(BpTreeError::TooManyNodes);
        }
        if self.nodes != 0 {
            layout.root().write(layout, &mut self.bytes).ok_or(BpTreeError::InvalidEncoding)?;
        }
        Ok(BpTree { bytes: self.bytes, layout })
    }
}

/// Owned bytes of a balanced-parentheses forest.
pub struct BpTree<'a> {
    bytes: Guarded<'a, Vec<u8>>,
    layout: Layout,
}

impl<'a> BpTree<'a> {
    /// Encode the topology of a preorder item slice whose subtree ends are exclusive.
    /// Malformed or unrepresentable directories yield an empty forest, so a
    /// nonempty directory cannot pass the topology length check.
    pub fn from_items(items: &[Item]) -> Self using alloc: Alloc<'a> {
        match Self::try_from_items(items) {
            Ok(tree) => tree,
            Err(BpTreeError::Unbalanced | BpTreeError::TooManyNodes | BpTreeError::InvalidEncoding) => {
                Self { bytes: guard(Vec::from_slice(EMPTY_FOREST), alloc), layout: Layout::EMPTY }
            }
        }
    }

    fn try_from_items(items: &[Item]) -> Result<Self, BpTreeError> using alloc: Alloc<'a> {
        let Ok(nodes) = u32::try_from(items.len()) else {
            return Err(BpTreeError::TooManyNodes);
        };
        let layout = Layout::new(nodes)?;
        let Ok(buffer) = Vec::<u8>::try_with_capacity(layout.len) else {
            return Err(BpTreeError::TooManyNodes);
        };
        let mut bytes = guard(buffer, alloc);
        bytes.extend_from_slice(EMPTY_FOREST);
        let mut builder = BpTreeBuilder { bytes, bits: 0, nodes: 0, depth: 0 };
        let mut current: Option<usize> = None;
        for at in 0..=items.len() {
            while let Some(node) = current {
                let item = items.get(node).ok_or(BpTreeError::Unbalanced)?;
                if item.end.at() != at {
                    break;
                }
                builder.close()?;
                current = item.parent.map(|parent| parent.at());
            }
            if let Some(item) = items.get(at) {
                if item.parent.map(|parent| parent.at()) != current || item.end.at() <= at || item.end.at() > items.len() {
                    return Err(BpTreeError::Unbalanced);
                }
                builder.open()?;
                current = Some(at);
            }
        }
        builder.finish()
    }

    /// Copy the encoded forest into the caller's allocator.
    pub fn copy_in<'b>(&self) -> BpTree<'b> using alloc: Alloc<'b> {
        let bytes = guard(Vec::from_slice(&self.bytes), alloc);
        BpTree { bytes, layout: self.layout }
    }

    /// The serialized topology and range summaries, including the header.
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Transfer ownership of the serialized bytes.
    pub fn into_bytes(self) -> crate::Guarded<'a, Vec<u8>> {
        self.bytes.freeze()
    }

    /// Borrow the builder's already validated topology.
    pub fn view(&self) -> BpTreeView<'_> {
        BpTreeView { bytes: self.as_bytes(), layout: self.layout }
    }
}

/// A zero-copy forest over validated bytes. Node IDs are zero-based DFS preorder indices.
/// Invalid IDs return `None` from navigation and zero from size and depth.
#[derive(Clone, Copy, Debug)]
pub struct BpTreeView<'a> {
    bytes: &'a [u8],
    layout: Layout,
}

impl PartialEq for BpTreeView<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.bytes == other.bytes
    }
}

impl Eq for BpTreeView<'_> {}

impl<'a> BpTreeView<'a> {
    pub(crate) fn empty() -> Self {
        Self { bytes: EMPTY_FOREST, layout: Layout::EMPTY }
    }

    /// Reborrow the encoding emitted by a finished builder in this process.
    pub(crate) fn from_built(bytes: &'a [u8], nodes: u32) -> Self {
        // Only the private builder-owned column takes this O(1) path.
        // Persisted columns must pass from_bytes, including all summaries.
        match Layout::new(nodes) {
            Ok(layout) if bytes.len() == layout.len && bytes.starts_with(&MAGIC) => Self { bytes, layout },
            Ok(_) | Err(_) => Self::empty(),
        }
    }

    /// Validate the complete encoding once, including padding, balance and every summary.
    pub fn from_bytes(bytes: &'a [u8]) -> Result<Self, BpTreeError> {
        let Some(&[a, b, c, d, ..]) = bytes.strip_prefix(&MAGIC) else {
            return Err(BpTreeError::InvalidEncoding);
        };
        let nodes = u32::from_le_bytes([a, b, c, d]);
        let layout = Layout::new(nodes)?;
        if bytes.len() != layout.len {
            return Err(BpTreeError::InvalidEncoding);
        }
        if nodes != 0 {
            let tail = layout.bits % 64;
            if tail != 0 && word(bytes, layout.bits / 64).ok_or(BpTreeError::InvalidEncoding)? >> tail != 0 {
                return Err(BpTreeError::InvalidEncoding);
            }
            let summary = layout.root().validate(layout, bytes)?;
            if summary.min < 0 || summary.sum != 0 {
                return Err(BpTreeError::Unbalanced);
            }
        }
        Ok(Self { bytes, layout })
    }

    /// The number of nodes in the forest.
    pub fn len(self) -> u32 {
        self.layout.nodes
    }

    /// Whether the forest contains no nodes.
    pub fn is_empty(self) -> bool {
        self.layout.bits == 0
    }

    /// Read a parenthesis during a sequential walk of the validated forest.
    pub(crate) fn is_open_at(self, bit: usize) -> bool {
        bit < self.layout.bits && is_open(self.bytes, bit)
    }

    fn summary(self, segment: Segment) -> Option<Summary> {
        segment.summary(self.layout, self.bytes)
    }

    // The start is a block boundary, hence also the start of a word.
    fn block_rank(self, start: usize, boundary: usize) -> Option<u32> {
        let mut opens = 0u32;
        for at in (start..boundary).step_by(64) {
            let width = (boundary - at).min(64);
            opens += (word(self.bytes, at / 64)? & (u64::MAX >> (64 - width))).count_ones();
        }
        Some(opens)
    }

    fn block_excess(self, start: usize, boundary: usize) -> Option<i32> {
        let opens = i32::try_from(self.block_rank(start, boundary)?).ok()?;
        Some(2 * opens - i32::try_from(boundary.checked_sub(start)?).ok()?)
    }

    /// Open position and excess just before it. Left-subtree counts come from their sums.
    fn select1(self, node: u32) -> Option<(usize, i32)> {
        if node >= self.len() {
            return None;
        }
        let mut remaining = node;
        let mut excess = 0i32;
        let mut segment = self.layout.root();
        while segment.blocks > 1 {
            let (left, right) = segment.split();
            let summary = self.summary(left)?;
            let (start, end) = left.boundaries(self.layout);
            let opens = summary.opens(end - start)?;
            if remaining < opens {
                segment = left;
            } else {
                remaining -= opens;
                excess = excess.checked_add(summary.sum)?;
                segment = right;
            }
        }
        let (start, end) = segment.boundaries(self.layout);
        for at in (start..end).step_by(64) {
            let mut bits = word(self.bytes, at / 64)?;
            let opens = bits.count_ones();
            if remaining < opens {
                for _ in 0..remaining {
                    bits &= bits - 1;
                }
                let offset = bits.trailing_zeros();
                let bit = at.checked_add(usize::try_from(offset).ok()?)?;
                let delta = 2 * i32::try_from(remaining).ok()? - i32::try_from(offset).ok()?;
                return Some((bit, excess.checked_add(delta)?));
            }
            remaining -= opens;
            let delta = 2 * i32::try_from(opens).ok()? - i32::try_from((end - at).min(64)).ok()?;
            excess = excess.checked_add(delta)?;
        }
        None
    }

    /// Number of opens strictly before a bit boundary.
    fn rank1(self, boundary: usize) -> Option<u32> {
        let mut opens = 0u32;
        let mut segment = self.layout.root();
        while segment.blocks > 1 {
            let (left, right) = segment.split();
            let (start, end) = left.boundaries(self.layout);
            if boundary < end {
                segment = left;
            } else {
                opens = opens.checked_add(self.summary(left)?.opens(end - start)?)?;
                segment = right;
            }
        }
        let (start, _) = segment.boundaries(self.layout);
        opens.checked_add(self.block_rank(start, boundary)?)
    }

    // At most two partially covered branches per tree level. A wholly covered segment
    // containing the target has a match because excess changes by exactly one at each bit.
    fn search(
        self,
        segment: Segment,
        base: i32,
        range: &RangeInclusive<usize>,
        target: i32,
        backward: bool,
        visit: &mut impl FnMut(),
    ) -> Option<usize> {
        // Halving a segment leaves at most one deferred sibling per level.
        let mut pending = [(segment, base); 32];
        let mut len = 1usize;
        while len != 0 {
            len -= 1;
            let (segment, base) = *pending.get(len)?;
            visit();
            let (start, end) = segment.boundaries(self.layout);
            let lo = start.max(*range.start());
            let hi = end.min(*range.end());
            if lo > hi {
                continue;
            }
            let summary = self.summary(segment)?;
            if target < base.checked_add(summary.min)? || target > base.checked_add(summary.max)? {
                continue;
            }
            if segment.blocks == 1 {
                if let Some(at) = self.search_block(start, lo, hi, base, target, backward) {
                    return Some(at);
                }
                continue;
            }
            let (left, right) = segment.split();
            let middle = base.checked_add(self.summary(left)?.sum)?;
            let left = (left, base);
            let right = (right, middle);
            let (first, second) = if backward { (right, left) } else { (left, right) };
            *pending.get_mut(len)? = second;
            *pending.get_mut(len + 1)? = first;
            len += 2;
        }
        None
    }

    fn search_block(self, start: usize, lo: usize, hi: usize, base: i32, target: i32, backward: bool) -> Option<usize> {
        if backward {
            let mut excess = base.checked_add(self.block_excess(start, hi)?)?;
            for at in (lo..=hi).rev() {
                if excess == target {
                    return Some(at);
                }
                if at > lo {
                    excess = excess.checked_sub(step(self.bytes, at - 1))?;
                }
            }
        } else {
            let mut excess = base.checked_add(self.block_excess(start, lo)?)?;
            for at in lo..=hi {
                if excess == target {
                    return Some(at);
                }
                if at < hi {
                    excess = excess.checked_add(step(self.bytes, at))?;
                }
            }
        }
        None
    }

    fn fwd_search(self, start: usize, target: i32, visit: &mut impl FnMut()) -> Option<usize> {
        self.search(self.layout.root(), 0, &(start..=self.layout.bits), target, false, visit)
    }

    fn bwd_search(self, end: usize, target: i32) -> Option<usize> {
        self.search(self.layout.root(), 0, &(0..=end), target, true, &mut || {})
    }

    fn rmq(self, segment: Segment, base: i32, lo: usize, hi: usize) -> Option<i32> {
        let mut pending = [(segment, base); 32];
        let mut len = 1usize;
        let mut minimum = i32::MAX;
        while len != 0 {
            len -= 1;
            let (segment, base) = *pending.get(len)?;
            let (start, end) = segment.boundaries(self.layout);
            if lo <= start && end <= hi {
                minimum = minimum.min(base.checked_add(self.summary(segment)?.min)?);
            } else if segment.blocks == 1 {
                let lo = start.max(lo);
                let hi = end.min(hi);
                let excess = base.checked_add(self.block_excess(start, lo)?)?;
                minimum = minimum.min(excess.checked_add(summarize(self.bytes, lo, hi).min)?);
            } else {
                let (left, right) = segment.split();
                let (_, split) = left.boundaries(self.layout);
                if hi > split {
                    *pending.get_mut(len)? = (right, base.checked_add(self.summary(left)?.sum)?);
                    len += 1;
                }
                if hi <= split || lo < split {
                    *pending.get_mut(len)? = (left, base);
                    len += 1;
                }
            }
        }
        Some(minimum)
    }

    fn close_boundary(self, open: usize, depth: i32) -> Option<usize> {
        if is_open(self.bytes, open + 1) {
            self.fwd_search(open + 1, depth, &mut || {})
        } else {
            (open + 2 <= self.layout.bits).then_some(open + 2)
        }
    }

    /// The enclosing node, if any.
    pub fn parent(self, v: u32) -> Option<u32> {
        let (open, depth) = self.select1(v)?;
        if depth == 0 {
            return None;
        }
        let parent = self.bwd_search(open, depth.checked_sub(1)?)?;
        self.rank1(parent)
    }

    /// The first child, if any.
    pub fn first_child(self, v: u32) -> Option<u32> {
        let (open, _) = self.select1(v)?;
        is_open(self.bytes, open + 1).then_some(v + 1)
    }

    /// The next sibling, including adjacent roots of the forest.
    pub fn next_sibling(self, v: u32) -> Option<u32> {
        let (open, depth) = self.select1(v)?;
        let after = self.close_boundary(open, depth)?;
        if !self.is_open_at(after) {
            return None;
        }
        v.checked_add(u32::try_from(after.checked_sub(open)? / 2).ok()?)
    }

    /// The number of nodes in the subtree, including `v`.
    pub fn subtree_size(self, v: u32) -> u32 {
        self.select1(v)
            .and_then(|(open, depth)| {
                let bits = self.close_boundary(open, depth)?.checked_sub(open)?;
                u32::try_from(bits / 2).ok()
            })
            .unwrap_or(0)
    }

    /// The number of ancestors of `v`. A root has depth zero.
    pub fn depth(self, v: u32) -> u32 {
        self.select1(v).and_then(|(_, depth)| u32::try_from(depth).ok()).unwrap_or(0)
    }

    /// The lowest common ancestor, including either input when it encloses the other.
    pub fn lca(self, u: u32, v: u32) -> Option<u32> {
        let (u, v) = (u.min(v), u.max(v));
        let (left, depth) = self.select1(u)?;
        if u == v {
            return Some(u);
        }
        let (right, _) = self.select1(v)?;
        let min = self.rmq(self.layout.root(), 0, left + 1, right)?;
        if min > depth {
            return Some(u);
        }
        if min == 0 {
            return None;
        }
        self.rank1(self.bwd_search(left, min.checked_sub(1)?)?)
    }
}

fn word(bytes: &[u8], index: usize) -> Option<u64> {
    let at = HEADER.checked_add(index.checked_mul(8)?)?;
    Some(u64::from_le_bytes(bytes.get(at..)?.get(..8)?.try_into().ok()?))
}

#[cfg(test)]
mod tests {
    use super::{
        Alloc, BpTree, BpTreeBuilder, BpTreeError, BpTreeView, Guarded, HEADER, Layout, MAGIC, Vec,
        guard,
    };
    use crate::syntax::wide;
    use crate::scratch::vector;

    #[derive(Clone, Copy, Debug)]
    enum Shape {
        Chain,
        Star,
        Bush,
        Random,
        Forest,
    }

    fn random(seed: &mut u64, limit: u32) -> u32 {
        *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        let [_, _, _, _, a, b, c, d] = seed.to_le_bytes();
        u32::from_le_bytes([a, b, c, d]) % limit
    }

    #[derive(Default)]
    struct Reference {
        parent: Option<u32>,
        first: Option<u32>,
        next: Option<u32>,
        depth: u32,
        size: u32,
    }

    fn reference_lca(rows: &[Reference], u: u32, v: u32) -> Option<u32> {
        let (mut u, mut v) = (u, v);
        while u != v {
            if rows[wide(u)].depth >= rows[wide(v)].depth {
                u = rows[wide(u)].parent?;
            } else {
                v = rows[wide(v)].parent?;
            }
        }
        Some(u)
    }

    fn verify(nodes: u32, shape: Shape, seed: u64) -> Result<BpTree<'static>, BpTreeError> {
        with alloc = blaze_own::testing::heap().alloc() { verify_tree(nodes, shape, seed) }
    }

    fn verify_tree<'a>(nodes: u32, shape: Shape, mut seed: u64) -> Result<BpTree<'a>, BpTreeError> using alloc: Alloc<'a> {
        // Generate a pointer-style tree in insertion order, then number it in DFS preorder.
        // The extra adjacency list is a virtual root for the forest.
        let mut children = guard(Vec::<Guarded<'_, Vec<u32>>>::with_capacity(wide(nodes) + 1), alloc);
        for _ in 0..=nodes {
            children.push(vector::<u32>(alloc));
        }
        for node in 0..nodes {
            let parent = match (shape, node) {
                (_, 0) => nodes,
                (Shape::Chain, _) => node - 1,
                (Shape::Star, _) => 0,
                (Shape::Bush, _) => (node - 1) / 4,
                (Shape::Random, _) => random(&mut seed, node),
                (Shape::Forest, _) if random(&mut seed, 7) == 0 => nodes,
                (Shape::Forest, _) => random(&mut seed, node),
            };
            children[wide(parent)].push(node);
        }
        let mut builder = BpTreeBuilder::new();
        let mut rows = vector::<Reference>(alloc);
        let mut last_child = guard(Vec::<Option<u32>>::from_elem(None, wide(nodes) + 1), alloc);
        let mut stack = vector::<(u32, Option<u32>, core::slice::Iter<'_, u32>)>(alloc);
        stack.push((nodes, None, children[wide(nodes)].iter()));
        while let Some((old_parent, parent, siblings)) = stack.last_mut() {
            if let Some(&child) = siblings.next() {
                let id = u32::try_from(rows.len()).map_err(|_| BpTreeError::TooManyNodes)?;
                let parent = *parent;
                let depth = parent.map_or(0, |p: u32| rows[wide(p)].depth + 1);
                if let Some(previous) = last_child[wide(*old_parent)].replace(id) {
                    rows[wide(previous)].next = Some(id);
                } else if let Some(parent) = parent {
                    rows[wide(parent)].first = Some(id);
                }
                rows.push(Reference { parent, depth, ..Reference::default() });
                assert_eq!(builder.open(), Ok(id));
                stack.push((child, Some(id), children[wide(child)].iter()));
            } else if let Some((_, Some(id), _)) = stack.pop() {
                rows[wide(id)].size = u32::try_from(rows.len()).map_err(|_| BpTreeError::TooManyNodes)? - id;
                builder.close()?;
            }
        }

        let tree = builder.finish()?;
        let view = BpTreeView::from_bytes(tree.as_bytes())?;
        assert_eq!(view.len(), nodes);
        assert_eq!(view.is_empty(), nodes == 0);
        assert_eq!(view.parent(nodes), None);
        assert_eq!(view.first_child(nodes), None);
        assert_eq!(view.next_sibling(nodes), None);
        assert_eq!(view.subtree_size(nodes), 0);
        assert_eq!(view.depth(nodes), 0);
        assert_eq!(view.lca(0, nodes), None);
        assert_eq!(rows.len(), wide(nodes));
        for (v, row) in (0..nodes).zip(rows.iter()) {
            assert_eq!(view.parent(v), row.parent, "{shape:?} parent({v})");
            assert_eq!(view.first_child(v), row.first, "{shape:?} first_child({v})");
            assert_eq!(view.next_sibling(v), row.next, "{shape:?} next_sibling({v})");
            assert_eq!(view.subtree_size(v), row.size, "{shape:?} subtree_size({v})");
            assert_eq!(view.depth(v), row.depth, "{shape:?} depth({v})");
            assert_eq!(view.lca(v, v), Some(v));
            if let Some(parent) = row.parent {
                assert_eq!(view.lca(v, parent), Some(parent));
            }
        }
        for u in 0..nodes.min(65) {
            for v in 0..nodes.min(65) {
                assert_eq!(view.lca(u, v), reference_lca(&rows, u, v), "{shape:?} lca({u}, {v})");
            }
        }
        if nodes != 0 {
            let pairs = if matches!(shape, Shape::Chain) { 128 } else { nodes };
            for _ in 0..pairs {
                let u = random(&mut seed, nodes);
                let v = random(&mut seed, nodes);
                assert_eq!(view.lca(u, v), reference_lca(&rows, u, v), "{shape:?} lca({u}, {v})");
            }
        }
        Ok(tree)
    }

    #[test]
    fn bp_tree_property_parity() -> Result<(), BpTreeError> {
        for shape in [Shape::Chain, Shape::Star, Shape::Bush, Shape::Random, Shape::Forest] {
            for nodes in [0, 1, 2, 3, 31, 32, 33, 63, 64, 65, 511, 512, 513, 1024, 1025, 50_000] {
                verify(nodes, shape, 0x6a09_e667_f3bc_c909)?;
            }
        }
        for seed in 0..16 {
            verify(1537, Shape::Random, seed)?;
            verify(1537, Shape::Forest, seed)?;
        }
        Ok(())
    }

    #[test]
    fn bp_tree_metrics_and_range_pruning() -> Result<(), BpTreeError> {
        const NODES: u32 = 50_000;
        let mut builder = with alloc = blaze_own::testing::heap().alloc() { BpTreeBuilder::new() };
        for _ in 0..NODES {
            builder.open()?;
        }
        for _ in 0..NODES {
            builder.close()?;
        }
        let tree = builder.finish()?;
        let view = BpTreeView::from_bytes(tree.as_bytes())?;
        assert_eq!(view.len(), NODES);
        let bytes = tree.as_bytes().len();
        let bits = u32::try_from(bytes * 8).map_err(|_| BpTreeError::TooManyNodes)?;
        let bits_per_node = f64::from(bits) / f64::from(view.len());
        assert!((2.1..=2.3).contains(&bits_per_node));
        assert!((bytes * 8) * 100 < wide(view.len()) * 235);
        let mut visits = 0;
        assert_eq!(view.fwd_search(1, 0, &mut || visits += 1), Some(2 * wide(NODES)));
        let blocks = view.layout.root().blocks;
        let height = wide((blocks - 1).ilog2()) + 1;
        // Includes rejected segments and the two boundary leaves. Each leaf inspects at most
        // BLOCK bits, so the bound rules out a scan across all blocks.
        assert!(visits <= 4 * height + 1 && visits < blocks / 2, "{visits} RMM segments");
        assert_eq!(view.subtree_size(0), NODES);
        Ok(())
    }

    #[test]
    fn bp_tree_rejects_malformed_bytes() -> Result<(), BpTreeError> {
        let tree = verify(1025, Shape::Forest, 2)?;
        let bytes = tree.as_bytes();
        let alloc = blaze_own::testing::heap().alloc();
        let copied = with alloc = alloc { tree.copy_in().into_bytes() };
        assert_eq!(copied.as_slice(), bytes);
        let mut unaligned = vector::<u8>(alloc);
        with alloc = alloc {
            unaligned.push(0);
            unaligned.extend_from_slice(bytes);
        }
        assert_eq!(BpTreeView::from_bytes(&unaligned[1..])?.len(), 1025);
        for end in 0..bytes.len() {
            assert!(BpTreeView::from_bytes(&bytes[..end]).is_err());
        }
        let mut corrupt = with alloc = alloc { guard(Vec::from_slice(bytes), alloc) };
        with alloc = alloc { corrupt.push(0) }
        assert!(BpTreeView::from_bytes(&corrupt).is_err());
        for index in [
            0,
            4,
            tree.layout.leaves - 1,
            tree.layout.leaves,
            tree.layout.internal,
            bytes.len() - 1,
        ] {
            let mut corrupt = with alloc = alloc { guard(Vec::from_slice(bytes), alloc) };
            corrupt[index] ^= 0x80;
            assert!(BpTreeView::from_bytes(&corrupt).is_err(), "corruption at {index}");
        }

        // Give the invalid parentheses their own correct summary so balance is checked too.
        let layout = Layout::new(1)?;
        let mut unbalanced = with alloc = alloc { guard(Vec::from_elem(0, layout.len), alloc) };
        unbalanced[..4].copy_from_slice(&MAGIC);
        unbalanced[4..HEADER].copy_from_slice(&1u32.to_le_bytes());
        for bits in [0b10, 0b11] {
            unbalanced[HEADER] = bits;
            layout.root().write(layout, &mut unbalanced);
            assert!(matches!(BpTreeView::from_bytes(&unbalanced), Err(BpTreeError::Unbalanced)));
        }
        let mut builder = with alloc = alloc { BpTreeBuilder::new() };
        assert_eq!(builder.close(), Err(BpTreeError::Unbalanced));
        builder.open()?;
        assert!(matches!(builder.finish(), Err(BpTreeError::Unbalanced)));
        Ok(())
    }
}
