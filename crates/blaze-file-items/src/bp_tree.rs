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

use blaze_own::{AVec, Alloc};
use blaze_surface::Item;
use core::{fmt, ops::RangeInclusive};

const MAGIC: [u8; 4] = *b"BPT1";
const HEADER: usize = 8;
const BLOCK: usize = 16 * 64;
const MAX_NODES: u32 = i32::MAX as u32 / 2;

/// Why a balanced-parentheses forest could not be built or read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BpTreeError {
    /// The encoded node count exceeds the format's excess limit.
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

    fn opens(self, bits: usize) -> u32 {
        // Widen before adding two quantities that can each occupy an i32.
        ((bits as i64 + i64::from(self.sum)) / 2) as u32
    }
}

#[derive(Clone, Copy, Debug)]
struct Layout {
    bits: usize,
    leaves: usize,
    internal: usize,
    len: usize,
}

impl Layout {
    fn new(nodes: u32) -> Result<Self, BpTreeError> {
        if nodes > MAX_NODES {
            return Err(BpTreeError::TooManyNodes);
        }
        let bits = nodes as usize * 2;
        let blocks = bits.div_ceil(BLOCK);
        let leaves = HEADER + bits.div_ceil(64) * 8;
        let internal = leaves + blocks * 6;
        let len = internal + blocks.saturating_sub(1) * 12;
        Ok(Self { bits, leaves, internal, len })
    }

    fn root(self) -> Segment {
        Segment { block: 0, blocks: self.bits.div_ceil(BLOCK), slot: 0 }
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
        if self.blocks == 1 { layout.leaves + self.block * 6 } else { layout.internal + self.slot * 12 }
    }

    fn summary(self, layout: Layout, bytes: &[u8]) -> Summary {
        let at = self.summary_at(layout);
        let field = |index: usize| {
            if self.blocks == 1 {
                let at = at + index * 2;
                i32::from(i16::from_le_bytes([bytes[at], bytes[at + 1]]))
            } else {
                let at = at + index * 4;
                i32::from_le_bytes(bytes[at..at + 4].try_into().expect("a summary field is four bytes"))
            }
        };
        Summary { sum: field(0), min: field(1), max: field(2) }
    }

    fn write(self, layout: Layout, bytes: &mut [u8]) -> Summary {
        let at = self.summary_at(layout);
        if self.blocks == 1 {
            let (start, end) = self.boundaries(layout);
            let summary = summarize(bytes, start, end);
            for (index, field) in [summary.sum, summary.min, summary.max].into_iter().enumerate() {
                let at = at + index * 2;
                bytes[at..at + 2].copy_from_slice(&(field as i16).to_le_bytes());
            }
            summary
        } else {
            let (left, right) = self.split();
            let summary = left.write(layout, bytes).followed_by(right.write(layout, bytes));
            for (index, field) in [summary.sum, summary.min, summary.max].into_iter().enumerate() {
                let at = at + index * 4;
                bytes[at..at + 4].copy_from_slice(&field.to_le_bytes());
            }
            summary
        }
    }

    fn validate(self, layout: Layout, bytes: &[u8]) -> Result<Summary, BpTreeError> {
        let expected = if self.blocks == 1 {
            let (start, end) = self.boundaries(layout);
            summarize(bytes, start, end)
        } else {
            let (left, right) = self.split();
            left.validate(layout, bytes)?.followed_by(right.validate(layout, bytes)?)
        };
        if self.summary(layout, bytes) != expected {
            return Err(BpTreeError::InvalidEncoding);
        }
        Ok(expected)
    }
}

fn is_open(bytes: &[u8], bit: usize) -> bool {
    bytes[HEADER + bit / 8] & (1 << (bit % 8)) != 0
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
    bytes: AVec<'a, u8>,
    bits: usize,
    nodes: u32,
    depth: u32,
}

impl<'a> BpTreeBuilder<'a> {
    /// Start an empty forest in the caller's allocator.
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        Self::with_capacity_in(Layout::new(0).expect("an empty forest fits"), alloc)
    }

    fn with_capacity_in(layout: Layout, alloc: Alloc<'a>) -> Self {
        let mut bytes = AVec::with_capacity_in(layout.len, alloc);
        bytes.extend_from_slice(&[0; HEADER]);
        Self { bytes, bits: 0, nodes: 0, depth: 0 }
    }

    fn push(&mut self, open: bool) {
        if self.bits % 8 == 0 {
            self.bytes.push(0);
        }
        if open {
            self.bytes[HEADER + self.bits / 8] |= 1 << (self.bits % 8);
        }
        self.bits += 1;
    }

    /// Open a node and return its zero-based preorder ID.
    pub fn open(&mut self) -> Result<u32, BpTreeError> {
        if self.nodes == MAX_NODES {
            return Err(BpTreeError::TooManyNodes);
        }
        let node = self.nodes;
        self.nodes += 1;
        self.depth += 1;
        self.push(true);
        Ok(node)
    }

    /// Close the current node.
    pub fn close(&mut self) -> Result<(), BpTreeError> {
        if self.depth == 0 {
            return Err(BpTreeError::Unbalanced);
        }
        self.depth -= 1;
        self.push(false);
        Ok(())
    }

    /// Finish the forest and write its range summaries.
    pub fn finish(mut self) -> Result<BpTree<'a>, BpTreeError> {
        if self.depth != 0 {
            return Err(BpTreeError::Unbalanced);
        }
        let layout = Layout::new(self.nodes)?;
        self.bytes[..4].copy_from_slice(&MAGIC);
        self.bytes[4..HEADER].copy_from_slice(&self.nodes.to_le_bytes());
        self.bytes.resize(layout.len, 0);
        if self.nodes != 0 {
            layout.root().write(layout, &mut self.bytes);
        }
        Ok(BpTree { bytes: self.bytes, layout })
    }
}

/// Owned bytes of a balanced-parentheses forest.
pub struct BpTree<'a> {
    bytes: AVec<'a, u8>,
    layout: Layout,
}

impl<'a> BpTree<'a> {
    pub(crate) fn from_items(items: &[Item], alloc: Alloc<'a>) -> Self {
        let nodes = u32::try_from(items.len()).expect("outline item count fits in u32");
        let layout = Layout::new(nodes).expect("outline item count fits in BP");
        let mut builder = BpTreeBuilder::with_capacity_in(layout, alloc);
        let mut current: Option<usize> = None;
        for at in 0..=items.len() {
            while let Some(node) = current {
                let item = &items[node];
                if item.end.at() != at {
                    break;
                }
                builder.close().expect("closing an open outline item");
                current = item.parent.map(|parent| parent.at());
            }
            if at < items.len() {
                builder.open().expect("outline item count fits in BP");
                current = Some(at);
            }
        }
        builder.finish().expect("the outline's item ranges form a forest")
    }

    pub(crate) fn copy_in<'b>(&self, alloc: Alloc<'b>) -> BpTree<'b> {
        let mut bytes = AVec::with_capacity_in(self.bytes.len(), alloc);
        bytes.extend_from_slice(&self.bytes);
        BpTree { bytes, layout: self.layout }
    }

    /// The serialized topology and range summaries, including the header.
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Transfer ownership of the serialized bytes.
    pub fn into_bytes(self) -> AVec<'a, u8> {
        self.bytes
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

impl<'a> BpTreeView<'a> {
    /// Validate the complete encoding once, including padding, balance and every summary.
    pub fn from_bytes(bytes: &'a [u8]) -> Result<Self, BpTreeError> {
        if bytes.len() < HEADER || bytes[..4] != MAGIC {
            return Err(BpTreeError::InvalidEncoding);
        }
        let nodes = u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]);
        let layout = Layout::new(nodes)?;
        if bytes.len() != layout.len {
            return Err(BpTreeError::InvalidEncoding);
        }
        if nodes != 0 {
            let tail = layout.bits % 64;
            if tail != 0 && word(bytes, layout.bits / 64) >> tail != 0 {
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
        (self.layout.bits / 2) as u32
    }

    /// Whether the forest contains no nodes.
    pub fn is_empty(self) -> bool {
        self.layout.bits == 0
    }

    fn summary(self, segment: Segment) -> Summary {
        segment.summary(self.layout, self.bytes)
    }

    // The start is a block boundary, hence also the start of a word.
    fn block_rank(self, start: usize, boundary: usize) -> u32 {
        let mut opens = 0;
        for at in (start..boundary).step_by(64) {
            let width = (boundary - at).min(64);
            opens += (word(self.bytes, at / 64) & (u64::MAX >> (64 - width))).count_ones();
        }
        opens
    }

    fn block_excess(self, start: usize, boundary: usize) -> i32 {
        2 * self.block_rank(start, boundary) as i32 - (boundary - start) as i32
    }

    /// Open position and excess just before it. Left-subtree counts come from their sums.
    fn select1(self, node: u32) -> Option<(usize, i32)> {
        if node >= self.len() {
            return None;
        }
        let mut remaining = node;
        let mut excess = 0;
        let mut segment = self.layout.root();
        while segment.blocks > 1 {
            let (left, right) = segment.split();
            let summary = self.summary(left);
            let (start, end) = left.boundaries(self.layout);
            let opens = summary.opens(end - start);
            if remaining < opens {
                segment = left;
            } else {
                remaining -= opens;
                excess += summary.sum;
                segment = right;
            }
        }
        let (start, end) = segment.boundaries(self.layout);
        for at in (start..end).step_by(64) {
            let mut bits = word(self.bytes, at / 64);
            let opens = bits.count_ones();
            if remaining < opens {
                for _ in 0..remaining {
                    bits &= bits - 1;
                }
                let offset = bits.trailing_zeros();
                return Some((at + offset as usize, excess + 2 * remaining as i32 - offset as i32));
            }
            remaining -= opens;
            excess += 2 * opens as i32 - (end - at).min(64) as i32;
        }
        unreachable!("the validated summaries count every open")
    }

    /// Number of opens strictly before a bit boundary.
    fn rank1(self, boundary: usize) -> u32 {
        let mut opens = 0;
        let mut segment = self.layout.root();
        while segment.blocks > 1 {
            let (left, right) = segment.split();
            let (start, end) = left.boundaries(self.layout);
            if boundary < end {
                segment = left;
            } else {
                opens += self.summary(left).opens(end - start);
                segment = right;
            }
        }
        let (start, _) = segment.boundaries(self.layout);
        opens + self.block_rank(start, boundary)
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
        let mut pending = [(segment, base); usize::BITS as usize];
        let mut len = 1;
        while len != 0 {
            len -= 1;
            let (segment, base) = pending[len];
            visit();
            let (start, end) = segment.boundaries(self.layout);
            let lo = start.max(*range.start());
            let hi = end.min(*range.end());
            if lo > hi {
                continue;
            }
            let summary = self.summary(segment);
            if target < base + summary.min || target > base + summary.max {
                continue;
            }
            if segment.blocks == 1 {
                if let Some(at) = self.search_block(start, lo, hi, base, target, backward) {
                    return Some(at);
                }
                continue;
            }
            let (left, right) = segment.split();
            let middle = base + self.summary(left).sum;
            let left = (left, base);
            let right = (right, middle);
            let (first, second) = if backward { (right, left) } else { (left, right) };
            pending[len] = second;
            pending[len + 1] = first;
            len += 2;
        }
        None
    }

    fn search_block(self, start: usize, lo: usize, hi: usize, base: i32, target: i32, backward: bool) -> Option<usize> {
        if backward {
            let mut excess = base + self.block_excess(start, hi);
            for at in (lo..=hi).rev() {
                if excess == target {
                    return Some(at);
                }
                if at > lo {
                    excess -= step(self.bytes, at - 1);
                }
            }
        } else {
            let mut excess = base + self.block_excess(start, lo);
            for at in lo..=hi {
                if excess == target {
                    return Some(at);
                }
                if at < hi {
                    excess += step(self.bytes, at);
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

    fn rmq(self, segment: Segment, base: i32, lo: usize, hi: usize) -> i32 {
        let mut pending = [(segment, base); usize::BITS as usize];
        let mut len = 1;
        let mut minimum = i32::MAX;
        while len != 0 {
            len -= 1;
            let (segment, base) = pending[len];
            let (start, end) = segment.boundaries(self.layout);
            if lo <= start && end <= hi {
                minimum = minimum.min(base + self.summary(segment).min);
            } else if segment.blocks == 1 {
                let lo = start.max(lo);
                let hi = end.min(hi);
                let excess = base + self.block_excess(start, lo);
                minimum = minimum.min(excess + summarize(self.bytes, lo, hi).min);
            } else {
                let (left, right) = segment.split();
                let (_, split) = left.boundaries(self.layout);
                if hi > split {
                    pending[len] = (right, base + self.summary(left).sum);
                    len += 1;
                }
                if hi <= split || lo < split {
                    pending[len] = (left, base);
                    len += 1;
                }
            }
        }
        minimum
    }

    fn close_boundary(self, open: usize, depth: i32) -> usize {
        if is_open(self.bytes, open + 1) {
            self.fwd_search(open + 1, depth, &mut || {}).expect("a validated open has a close")
        } else {
            open + 2
        }
    }

    /// The enclosing node, if any.
    pub fn parent(self, v: u32) -> Option<u32> {
        let (open, depth) = self.select1(v)?;
        if depth == 0 {
            return None;
        }
        let parent = self.bwd_search(open, depth - 1)?;
        Some(self.rank1(parent))
    }

    /// The first child, if any.
    pub fn first_child(self, v: u32) -> Option<u32> {
        let (open, _) = self.select1(v)?;
        is_open(self.bytes, open + 1).then_some(v + 1)
    }

    /// The next sibling, including adjacent roots of the forest.
    pub fn next_sibling(self, v: u32) -> Option<u32> {
        let (open, depth) = self.select1(v)?;
        let after = self.close_boundary(open, depth);
        (after < self.layout.bits && is_open(self.bytes, after)).then(|| v + ((after - open) / 2) as u32)
    }

    /// The number of nodes in the subtree, including `v`.
    pub fn subtree_size(self, v: u32) -> u32 {
        self.select1(v).map_or(0, |(open, depth)| ((self.close_boundary(open, depth) - open) / 2) as u32)
    }

    /// The number of ancestors of `v`. A root has depth zero.
    pub fn depth(self, v: u32) -> u32 {
        self.select1(v).map_or(0, |(_, depth)| depth as u32)
    }

    /// The lowest common ancestor, including either input when it encloses the other.
    pub fn lca(self, u: u32, v: u32) -> Option<u32> {
        let (u, v) = (u.min(v), u.max(v));
        let (left, depth) = self.select1(u)?;
        if u == v {
            return Some(u);
        }
        let (right, _) = self.select1(v)?;
        let min = self.rmq(self.layout.root(), 0, left + 1, right);
        if min > depth {
            return Some(u);
        }
        if min == 0 {
            return None;
        }
        self.bwd_search(left, min - 1).map(|open| self.rank1(open))
    }
}

fn word(bytes: &[u8], index: usize) -> u64 {
    let at = HEADER + index * 8;
    u64::from_le_bytes(bytes[at..at + 8].try_into().expect("the bitvector stores whole words"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{vec, vec::Vec};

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
        ((*seed >> 32) % u64::from(limit)) as u32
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
            if rows[u as usize].depth >= rows[v as usize].depth {
                u = rows[u as usize].parent?;
            } else {
                v = rows[v as usize].parent?;
            }
        }
        Some(u)
    }

    fn verify(nodes: u32, shape: Shape, mut seed: u64) -> BpTree<'static> {
        // Generate a pointer-style tree in insertion order, then number it in DFS preorder.
        // The extra adjacency list is a virtual root for the forest.
        let mut children = vec![Vec::new(); nodes as usize + 1];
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
            children[parent as usize].push(node);
        }
        let mut builder = BpTreeBuilder::new_in(Alloc::global());
        let mut rows: Vec<Reference> = Vec::new();
        let mut last_child = vec![None; nodes as usize + 1];
        let mut stack = vec![(nodes, None, children[nodes as usize].iter())];
        while let Some((old_parent, parent, siblings)) = stack.last_mut() {
            if let Some(&child) = siblings.next() {
                let id = rows.len() as u32;
                let parent = *parent;
                let depth = parent.map_or(0, |p: u32| rows[p as usize].depth + 1);
                if let Some(previous) = last_child[*old_parent as usize].replace(id) {
                    rows[previous as usize].next = Some(id);
                } else if let Some(parent) = parent {
                    rows[parent as usize].first = Some(id);
                }
                rows.push(Reference { parent, depth, ..Reference::default() });
                assert_eq!(builder.open(), Ok(id));
                stack.push((child, Some(id), children[child as usize].iter()));
            } else if let Some((_, Some(id), _)) = stack.pop() {
                rows[id as usize].size = rows.len() as u32 - id;
                builder.close().unwrap();
            }
        }

        let tree = builder.finish().unwrap();
        let view = BpTreeView::from_bytes(tree.as_bytes()).unwrap();
        assert_eq!(view.len(), nodes);
        assert_eq!(view.is_empty(), nodes == 0);
        assert_eq!(view.parent(nodes), None);
        assert_eq!(view.first_child(nodes), None);
        assert_eq!(view.next_sibling(nodes), None);
        assert_eq!(view.subtree_size(nodes), 0);
        assert_eq!(view.depth(nodes), 0);
        assert_eq!(view.lca(0, nodes), None);
        for (index, row) in rows.iter().enumerate() {
            let v = index as u32;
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
        tree
    }

    #[test]
    fn bp_tree_property_parity() {
        for shape in [Shape::Chain, Shape::Star, Shape::Bush, Shape::Random, Shape::Forest] {
            for nodes in [0, 1, 2, 3, 31, 32, 33, 63, 64, 65, 511, 512, 513, 1024, 1025, 50_000] {
                verify(nodes, shape, 0x6a09_e667_f3bc_c909);
            }
        }
        for seed in 0..16 {
            verify(1537, Shape::Random, seed);
            verify(1537, Shape::Forest, seed);
        }
    }

    #[test]
    fn bp_tree_metrics_and_range_pruning() {
        const NODES: u32 = 50_000;
        let mut builder = BpTreeBuilder::new_in(Alloc::global());
        for _ in 0..NODES {
            builder.open().unwrap();
        }
        for _ in 0..NODES {
            builder.close().unwrap();
        }
        let tree = builder.finish().unwrap();
        let view = BpTreeView::from_bytes(tree.as_bytes()).unwrap();
        assert_eq!(view.len(), NODES);
        let bytes = tree.as_bytes().len();
        let bits_per_node = (bytes * 8) as f64 / f64::from(view.len());
        assert!((2.1..=2.3).contains(&bits_per_node));
        assert!((bytes * 8) * 100 < view.len() as usize * 235);
        let mut visits = 0;
        assert_eq!(view.fwd_search(1, 0, &mut || visits += 1), Some(2 * NODES as usize));
        let blocks = view.layout.root().blocks;
        let height = (blocks - 1).ilog2() as usize + 1;
        // Includes rejected segments and the two boundary leaves. Each leaf inspects at most
        // BLOCK bits, so the bound rules out a scan across all blocks.
        assert!(visits <= 4 * height + 1 && visits < blocks / 2, "{visits} RMM segments");
        assert_eq!(view.subtree_size(0), NODES);
        std::eprintln!(
            "BP_TREE_METRICS: {NODES} nodes, {bytes} bytes, {bits_per_node:.5} bits/node, {:.2}x vs 128-bit, {:.2}x vs 192-bit",
            128.0 / bits_per_node,
            192.0 / bits_per_node
        );
    }

    #[test]
    fn bp_tree_rejects_malformed_bytes() {
        let tree = verify(1025, Shape::Forest, 2);
        let bytes = tree.as_bytes();
        let mut unaligned = vec![0];
        unaligned.extend_from_slice(bytes);
        assert_eq!(BpTreeView::from_bytes(&unaligned[1..]).unwrap().len(), 1025);
        for end in 0..bytes.len() {
            assert!(BpTreeView::from_bytes(&bytes[..end]).is_err());
        }
        let mut corrupt = bytes.to_vec();
        corrupt.push(0);
        assert!(BpTreeView::from_bytes(&corrupt).is_err());
        for index in [0, 4, tree.layout.leaves - 1, tree.layout.leaves, tree.layout.internal, bytes.len() - 1] {
            let mut corrupt = bytes.to_vec();
            corrupt[index] ^= 0x80;
            assert!(BpTreeView::from_bytes(&corrupt).is_err(), "corruption at {index}");
        }

        // Give the invalid parentheses their own correct summary so balance is checked too.
        let layout = Layout::new(1).unwrap();
        let mut unbalanced = vec![0; layout.len];
        unbalanced[..4].copy_from_slice(&MAGIC);
        unbalanced[4..HEADER].copy_from_slice(&1u32.to_le_bytes());
        for bits in [0b10, 0b11] {
            unbalanced[HEADER] = bits;
            layout.root().write(layout, &mut unbalanced);
            assert!(matches!(BpTreeView::from_bytes(&unbalanced), Err(BpTreeError::Unbalanced)));
        }
        let mut builder = BpTreeBuilder::new_in(Alloc::global());
        assert_eq!(builder.close(), Err(BpTreeError::Unbalanced));
        builder.open().unwrap();
        assert!(matches!(builder.finish(), Err(BpTreeError::Unbalanced)));
    }

    #[test]
    fn bp_tree_outline_children() {
        use crate::{Assembled, outline};
        use blaze_surface::{Edition, ItemIndex};

        let alloc = Alloc::global();
        let first = "mod m { struct S { x: u32 } fn f() {} }";
        let second = "enum E { A, B(u32) }";
        let left = outline(first, Edition::E2024, alloc);
        let right = outline(second, Edition::E2024, alloc);
        let parts = [(0, &left), (first.len() as u32, &right)];
        let assembled = Assembled::new(parts.into_iter(), alloc).to_outline(alloc);
        let copied = assembled.copy_in(alloc);
        for outline in [&left, &right, &assembled, &copied] {
            let topology = outline.topology();
            assert_eq!(topology.len() as usize, outline.items().len());
            for (index, item) in outline.items().iter().enumerate() {
                let index = ItemIndex(index as u32);
                assert_eq!(outline.parent(index), item.parent);
                assert_eq!(outline.subtree_size(index), item.end.0 - index.0);
                let ancestors: Vec<_> = core::iter::successors(Some(index), |&id| outline.item(id).parent)
                    .collect();
                assert_eq!(outline.depth(index) as usize, ancestors.len() - 1);
                for other in (0..topology.len()).map(ItemIndex) {
                    let expected = ancestors.iter().copied().find(|&ancestor| {
                        ancestor.0 <= other.0 && other.0 < outline.item(ancestor).end.0
                    });
                    assert_eq!(outline.lca(index, other), expected);
                }
            }
            for parent in core::iter::once(None).chain((0..topology.len()).map(|id| Some(ItemIndex(id)))) {
                let expected: Vec<_> = outline.items().iter().enumerate()
                    .filter(|(_, item)| item.parent == parent)
                    .map(|(index, _)| ItemIndex(index as u32))
                    .collect();
                let actual: Vec<_> = outline.children(parent).map(|(index, _)| index).collect();
                assert_eq!(actual, expected);
                if let Some(parent) = parent {
                    assert_eq!(outline.first_child(parent), expected.first().copied());
                }
                for (i, &child) in expected.iter().enumerate() {
                    assert_eq!(outline.next_sibling(child), expected.get(i + 1).copied());
                }
            }
        }
    }
}
