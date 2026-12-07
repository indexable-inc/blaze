//! Incremental minimal acyclic transducer for sorted byte keys and additive u64 outputs.
#![blaze::sans_io]

use core::cmp::Ordering;

use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, DropWith, LinearGuard};

const MAGIC: &[u8; 4] = b"FST2";
const VERSION: u32 = 1;
const HEADER: usize = 20;
const NODE_HEADER: usize = 6;
const ALPHABET: usize = 256;
/// Maximum key length supported by the fixed-stack prefix traversal.
pub const MAX_KEY_LEN: usize = 4096;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FstError {
    OutOfOrder,
    Duplicate,
    Malformed,
    TooLarge,
    Allocation,
    Poisoned,
}

#[derive(Clone, Copy)]
struct Arc {
    label: u8,
    output: u64,
    target: u32,
}

#[derive(Clone, Copy)]
struct Pending {
    start: usize,
    final_output: Option<u64>,
}

/// Only states on the last key remain mutable. Their outgoing arcs occupy consecutive
/// ranges in `arcs`; the last arc in each parent range leads to the next frontier state.
#[blaze::linear]
pub struct FstBuilder {
    frontier: CompactVec<Pending>,
    arcs: CompactVec<Arc>,
    previous: CompactVec<u8>,
    bytes: CompactVec<u8>,
    addresses: CompactVec<u32>,
    registry: CompactVec<u32>,
    entries: u32,
    poisoned: bool,
}

impl FstBuilder {
    pub fn new() -> Result<Self, FstError> using alloc: Alloc<'_> {
        let mut bytes = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<u8>| v.drop_with(alloc),
        );
        bytes.try_resize(HEADER, 0).map_err(|_| FstError::Allocation)?;
        let mut frontier = CompactVec::new();
        if frontier.try_push(Pending { start: 0, final_output: None }).is_err() {
            frontier.drop_with(alloc);
            return Err(FstError::Allocation);
        }
        Ok(Self {
            frontier,
            arcs: CompactVec::new(),
            previous: CompactVec::new(),
            bytes: LinearGuard::dismiss(bytes),
            addresses: CompactVec::new(),
            registry: CompactVec::new(),
            entries: 0,
            poisoned: false,
        })
    }

    /// Ordering and length errors leave the builder usable. A failed allocation during
    /// insertion poisons it because some of the previous frontier may already be frozen.
    pub fn push(&mut self, key: &[u8], value: u64) -> Result<(), FstError> using alloc: Alloc<'_> {
        if self.poisoned {
            return Err(FstError::Poisoned);
        }
        if key.len() > MAX_KEY_LEN || self.entries == u32::MAX {
            return Err(FstError::TooLarge);
        }
        if self.entries != 0 {
            match self.previous.as_slice().cmp(key) {
                Ordering::Less => {}
                Ordering::Equal => return Err(FstError::Duplicate),
                Ordering::Greater => return Err(FstError::OutOfOrder),
            }
        }
        let lcp = self.previous.as_slice().iter().zip(key).take_while(|(a, b)| a == b).count();
        self.poisoned = true;
        self.insert(key, value, lcp)?;
        self.entries += 1;
        self.poisoned = false;
        Ok(())
    }

    fn insert(
        &mut self,
        key: &[u8],
        mut remaining: u64,
        lcp: usize,
    ) -> Result<(), FstError> using alloc: Alloc<'_> {
        while self.frontier.len() > lcp + 1 {
            self.freeze_child()?;
        }
        for depth in 1..=lcp {
            let start = self.frontier[depth].start;
            let end = self.frontier.as_slice().get(depth + 1)
                .map_or(self.arcs.len(), |state| state.start);
            let incoming = &mut self.arcs[start - 1].output;
            let common = (*incoming).min(remaining);
            let excess = *incoming - common;
            *incoming = common;
            remaining -= common;
            for arc in &mut self.arcs.as_mut_slice()[start..end] {
                arc.output += excess;
            }
            if let Some(output) = &mut self.frontier[depth].final_output {
                *output += excess;
            }
        }
        for &label in &key[lcp..] {
            self.arcs.try_push(Arc { label, output: remaining, target: 0 })
                .map_err(|_| FstError::Allocation)?;
            self.frontier.try_push(Pending { start: self.arcs.len(), final_output: None })
                .map_err(|_| FstError::Allocation)?;
            remaining = 0;
        }
        self.frontier[key.len()].final_output = Some(remaining);
        self.previous.clear();
        self.previous.try_extend_from_slice(key).map_err(|_| FstError::Allocation)
    }

    fn freeze_child(&mut self) -> Result<(), FstError> using alloc: Alloc<'_> {
        let state = self.frontier[self.frontier.len() - 1];
        let target = self.intern(state)?;
        let _ = self.frontier.pop();
        self.arcs.truncate(state.start);
        self.arcs[state.start - 1].target = target;
        Ok(())
    }

    fn intern(&mut self, state: Pending) -> Result<u32, FstError> using alloc: Alloc<'_> {
        let arcs = &self.arcs.as_slice()[state.start..];
        let target_width = width(arcs.iter().map(|arc| u64::from(arc.target)).max().unwrap_or(0));
        let output_width = width(arcs.iter().map(|arc| arc.output)
            .chain(state.final_output).max().unwrap_or(0));
        let mut height = 0;
        let mut entries = u32::from(state.final_output.is_some());
        let mut max_output = state.final_output.unwrap_or(0);
        for arc in arcs {
            let child = Node::read(self.bytes.as_slice(), arc.target as usize)
                .ok_or(FstError::Malformed)?;
            height = height.max(child.height + 1);
            entries = entries.checked_add(child.entries).ok_or(FstError::TooLarge)?;
            max_output = max_output.max(arc.output.checked_add(child.max_output).ok_or(FstError::TooLarge)?);
        }

        // A state signature includes its final output and canonical child addresses.
        // Labels occupy the first byte of each fixed-stride arc for binary search.
        let mut signature = [0; NODE_HEADER + 4 + 8 + 8 + ALPHABET * 13];
        let count_width = width(u64::from(entries));
        let max_width = width(max_output);
        signature[0] = u8::from(state.final_output.is_some())
            | ((target_width as u8) << 1)
            | ((output_width as u8) << 4);
        signature[1..3].copy_from_slice(&(arcs.len() as u16).to_le_bytes());
        signature[3..5].copy_from_slice(&(height as u16).to_le_bytes());
        signature[5] = (count_width as u8) | ((max_width as u8) << 3);
        let mut end = NODE_HEADER;
        // Derived summaries make the depth, entry count and overflow checks local.
        write_uint(&mut signature, &mut end, u64::from(entries), count_width);
        write_uint(&mut signature, &mut end, max_output, max_width);
        if let Some(output) = state.final_output {
            write_uint(&mut signature, &mut end, output, output_width);
        }
        for arc in arcs {
            signature[end] = arc.label;
            end += 1;
            write_uint(&mut signature, &mut end, arc.output, output_width);
            write_uint(&mut signature, &mut end, u64::from(arc.target), target_width);
        }
        let signature = &signature[..end];

        if self.addresses.len() >= self.registry.len() / 2 {
            let capacity = self.registry.len().max(8).checked_mul(2).ok_or(FstError::TooLarge)?;
            self.registry.try_resize(capacity, 0).map_err(|_| FstError::Allocation)?;
            self.registry.as_mut_slice().fill(0);
            for &address in self.addresses.as_slice() {
                let encoded = Node::read(self.bytes.as_slice(), address as usize)
                    .ok_or(FstError::Malformed)?.encoded;
                let slot = probe(self.registry.as_slice(), encoded, |_| false);
                self.registry[slot] = address;
            }
        }
        let slot = probe(self.registry.as_slice(), signature, |address| {
            let at = address as usize;
            Node::read(self.bytes.as_slice(), at).is_some_and(|node| node.encoded == signature)
        });
        if self.registry[slot] != 0 {
            return Ok(self.registry[slot]);
        }
        let address = u32::try_from(self.bytes.len()).map_err(|_| FstError::TooLarge)?;
        self.bytes.try_extend_from_slice(signature).map_err(|_| FstError::Allocation)?;
        self.addresses.try_push(address).map_err(|_| FstError::Allocation)?;
        self.registry[slot] = address;
        Ok(address)
    }

    #[blaze::consumes]
    pub fn finish(self) -> Result<CompactVec<u8>, FstError> using alloc: Alloc<'_> {
        let mut builder = LinearGuard::new(self, move |v: Self| v.drop_with(alloc));
        builder.seal()?;
        let Self { frontier, arcs, previous, bytes, addresses, registry, .. } =
            LinearGuard::dismiss(builder);
        frontier.drop_with(alloc);
        arcs.drop_with(alloc);
        previous.drop_with(alloc);
        addresses.drop_with(alloc);
        registry.drop_with(alloc);
        Ok(bytes)
    }

    fn seal(&mut self) -> Result<(), FstError> using alloc: Alloc<'_> {
        if self.poisoned {
            return Err(FstError::Poisoned);
        }
        while self.frontier.len() > 1 {
            self.freeze_child()?;
        }
        let state = self.frontier[0];
        let root = self.intern(state)?;
        self.bytes.as_mut_slice()[..4].copy_from_slice(MAGIC);
        self.bytes.as_mut_slice()[4..8].copy_from_slice(&VERSION.to_le_bytes());
        self.bytes.as_mut_slice()[8..12].copy_from_slice(&self.entries.to_le_bytes());
        self.bytes.as_mut_slice()[12..16].copy_from_slice(&(self.addresses.len() as u32).to_le_bytes());
        self.bytes.as_mut_slice()[16..20].copy_from_slice(&root.to_le_bytes());
        // The sorted directory follows the node bytes. It makes state boundaries
        // verifiable without allocating, and is bypassed by exact and prefix walks.
        for &address in self.addresses.as_slice() {
            self.bytes.try_extend_from_slice(&address.to_le_bytes())
                .map_err(|_| FstError::Allocation)?;
        }
        Ok(())
    }
}

impl<'a> DropWith<Alloc<'a>> for FstBuilder {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { frontier, arcs, previous, bytes, addresses, registry, .. } = self;
        frontier.drop_with(alloc);
        arcs.drop_with(alloc);
        previous.drop_with(alloc);
        bytes.drop_with(alloc);
        addresses.drop_with(alloc);
        registry.drop_with(alloc);
    }
}

pub(crate) fn build_fst<'a>(
    entries: impl IntoIterator<Item = (&'a [u8], u64)>,
) -> Result<CompactVec<u8>, FstError> using alloc: Alloc<'_> {
    let mut builder = LinearGuard::new(FstBuilder::new()?, move |v: FstBuilder| v.drop_with(alloc));
    for (key, value) in entries {
        builder.push(key, value)?;
    }
    LinearGuard::dismiss(builder).finish()
}

fn probe(table: &[u32], signature: &[u8], matches: impl Fn(u32) -> bool) -> usize {
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    for &byte in signature {
        hash = (hash ^ u64::from(byte)).wrapping_mul(0x100_0000_01b3);
    }
    let mask = table.len() - 1;
    let mut slot = (hash ^ (hash >> 32)) as usize & mask;
    while table[slot] != 0 && !matches(table[slot]) {
        slot = (slot + 1) & mask;
    }
    slot
}

fn width(value: u64) -> usize {
    (64 - value.leading_zeros() as usize).div_ceil(8)
}

fn write_uint(bytes: &mut [u8], at: &mut usize, value: u64, width: usize) {
    bytes[*at..*at + width].copy_from_slice(&value.to_le_bytes()[..width]);
    *at += width;
}

fn read_uint(bytes: &[u8]) -> u64 {
    let mut wide = [0; 8];
    wide[..bytes.len()].copy_from_slice(bytes);
    u64::from_le_bytes(wide)
}

struct Node<'a> {
    encoded: &'a [u8],
    arcs: &'a [u8],
    final_output: Option<u64>,
    count: usize,
    height: usize,
    entries: u32,
    max_output: u64,
    output_width: usize,
    stride: usize,
}

impl<'a> Node<'a> {
    fn read(bytes: &'a [u8], at: usize) -> Option<Self> {
        let tail = bytes.get(at..)?;
        let flags = *tail.first()?;
        let targets = usize::from((flags >> 1) & 7);
        let output_width = usize::from(flags >> 4);
        let count = read_uint(tail.get(1..3)?) as usize;
        let height = read_uint(tail.get(3..5)?) as usize;
        let summaries = *tail.get(5)?;
        let count_width = usize::from(summaries & 7);
        let max_width = usize::from(summaries >> 3);
        if targets > 4 || output_width > 8 || count > ALPHABET || height > MAX_KEY_LEN
            || count_width > 4 || max_width > 8
        {
            return None;
        }
        let is_final = flags & 1 != 0;
        let max_start = NODE_HEADER + count_width;
        let final_start = max_start + max_width;
        let arc_start = final_start + if is_final { output_width } else { 0 };
        let stride = 1 + targets + output_width;
        let encoded = tail.get(..arc_start + count * stride)?;
        Some(Self {
            encoded,
            arcs: &encoded[arc_start..],
            final_output: is_final.then(|| read_uint(&encoded[final_start..arc_start])),
            count,
            height,
            entries: read_uint(&encoded[NODE_HEADER..max_start]) as u32,
            max_output: read_uint(&encoded[max_start..final_start]),
            output_width,
            stride,
        })
    }

    fn arc(&self, index: usize) -> Arc {
        let bytes = &self.arcs[index * self.stride..(index + 1) * self.stride];
        Arc {
            label: bytes[0],
            output: read_uint(&bytes[1..1 + self.output_width]),
            target: read_uint(&bytes[1 + self.output_width..]) as u32,
        }
    }

    fn find(&self, label: u8) -> Option<Arc> {
        let mut lo = 0;
        let mut hi = self.count;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            match self.arcs[mid * self.stride].cmp(&label) {
                Ordering::Less => lo = mid + 1,
                Ordering::Greater => hi = mid,
                Ordering::Equal => return Some(self.arc(mid)),
            }
        }
        None
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FstView<'a> {
    bytes: &'a [u8],
    nodes_end: usize,
    count: usize,
    states: usize,
    root: u32,
}

#[derive(Clone, Copy)]
pub(crate) struct FstLayout {
    nodes_end: usize,
    count: usize,
    states: usize,
    root: u32,
}

impl FstLayout {
    /// Borrows the same immutable bytes the layout was opened over.
    pub(crate) fn view(self, bytes: &[u8]) -> FstView<'_> {
        let Self { nodes_end, count, states, root } = self;
        FstView { bytes, nodes_end, count, states, root }
    }
}

impl<'a> FstView<'a> {
    pub(crate) const fn layout(&self) -> FstLayout {
        FstLayout {
            nodes_end: self.nodes_end,
            count: self.count,
            states: self.states,
            root: self.root,
        }
    }

    /// Opens an immutable buffer produced by the builder or previously verified.
    pub(crate) fn from_built_bytes(bytes: &'a [u8]) -> Result<Self, FstError> {
        if bytes.get(..4) != Some(MAGIC) || read_uint(bytes.get(4..8).ok_or(FstError::Malformed)?) != u64::from(VERSION) {
            return Err(FstError::Malformed);
        }
        let count = read_uint(bytes.get(8..12).ok_or(FstError::Malformed)?) as usize;
        let states = read_uint(bytes.get(12..16).ok_or(FstError::Malformed)?) as usize;
        let root = read_uint(bytes.get(16..20).ok_or(FstError::Malformed)?) as u32;
        let directory = states.checked_mul(4).ok_or(FstError::Malformed)?;
        let nodes_end = bytes.len().checked_sub(directory).ok_or(FstError::Malformed)?;
        if states == 0 || nodes_end <= HEADER || (root as usize) < HEADER || root as usize >= nodes_end {
            return Err(FstError::Malformed);
        }
        Ok(Self { bytes, nodes_end, count, states, root })
    }

    pub fn from_bytes(bytes: &'a [u8]) -> Result<Self, FstError> {
        let view = Self::from_built_bytes(bytes)?;
        let mut at = HEADER;
        for index in 0..view.states {
            if view.address(index) != at {
                return Err(FstError::Malformed);
            }
            let node = view.node(at as u32).ok_or(FstError::Malformed)?;
            let mut last = None;
            let mut height = 0;
            let mut entries = u32::from(node.final_output.is_some());
            let mut max_output = node.final_output.unwrap_or(0);
            for edge in 0..node.count {
                let arc = node.arc(edge);
                if last.is_some_and(|label| label >= arc.label)
                    || !view.has_address(index, arc.target as usize)
                {
                    return Err(FstError::Malformed);
                }
                last = Some(arc.label);
                let child = view.node(arc.target).ok_or(FstError::Malformed)?;
                height = height.max(child.height + 1);
                entries = entries.checked_add(child.entries).ok_or(FstError::Malformed)?;
                max_output = max_output.max(arc.output.checked_add(child.max_output).ok_or(FstError::Malformed)?);
            }
            if node.height != height || node.entries != entries || node.max_output != max_output
                || (entries == 0 && view.count != 0)
            {
                return Err(FstError::Malformed);
            }
            at += node.encoded.len();
        }
        if at != view.nodes_end || view.address(view.states - 1) != view.root as usize {
            return Err(FstError::Malformed);
        }
        let root = view.node(view.root).ok_or(FstError::Malformed)?;
        if root.entries as usize != view.count || (view.count == 0 && view.states != 1) {
            return Err(FstError::Malformed);
        }
        Ok(view)
    }

    fn address(&self, index: usize) -> usize {
        let at = self.nodes_end + 4 * index;
        read_uint(&self.bytes[at..at + 4]) as usize
    }

    fn has_address(&self, mut hi: usize, target: usize) -> bool {
        let mut lo = 0;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            match self.address(mid).cmp(&target) {
                Ordering::Less => lo = mid + 1,
                Ordering::Greater => hi = mid,
                Ordering::Equal => return true,
            }
        }
        false
    }

    fn node(&self, address: u32) -> Option<Node<'a>> {
        Node::read(&self.bytes[..self.nodes_end], address as usize)
    }

    fn walk(&self, key: &[u8]) -> Option<(u32, u64)> {
        let mut address = self.root;
        let mut output = 0u64;
        for &label in key {
            let arc = self.node(address)?.find(label)?;
            address = arc.target;
            output = output.checked_add(arc.output)?;
        }
        Some((address, output))
    }

    pub fn get(&self, key: &[u8]) -> Option<u64> {
        let (address, output) = self.walk(key)?;
        output.checked_add(self.node(address)?.final_output?)
    }

    pub fn prefix_iter(&self, prefix: &[u8]) -> FstPrefixIter<'a> {
        let mut iter = FstPrefixIter {
            view: *self,
            frames: [Frame::EMPTY; MAX_KEY_LEN + 1],
            key: [0; MAX_KEY_LEN],
            depth: 0,
            prefix_len: prefix.len(),
        };
        if prefix.len() <= MAX_KEY_LEN && let Some((address, output)) = self.walk(prefix) {
            iter.key[..prefix.len()].copy_from_slice(prefix);
            iter.frames[0] = Frame { address, output, next: 0 };
            iter.depth = 1;
        }
        iter
    }

    pub const fn len(&self) -> usize { self.count }
    pub const fn is_empty(&self) -> bool { self.count == 0 }
    pub const fn byte_len(&self) -> usize { self.bytes.len() }
    pub const fn state_count(&self) -> usize { self.states }
}

#[derive(Clone, Copy)]
struct Frame {
    address: u32,
    output: u64,
    next: u16,
}

impl Frame {
    const EMPTY: Self = Self { address: 0, output: 0, next: 0 };
}

pub struct FstPrefixIter<'a> {
    view: FstView<'a>,
    frames: [Frame; MAX_KEY_LEN + 1],
    key: [u8; MAX_KEY_LEN],
    depth: usize,
    prefix_len: usize,
}

impl FstPrefixIter<'_> {
    /// Advances in lexicographic order. The returned key borrows the iterator's stack
    /// buffer until the next advance.
    #[allow(clippy::should_implement_trait)]
    pub fn next(&mut self) -> Option<(&[u8], u64)> {
        while self.depth != 0 {
            let index = self.depth - 1;
            let key_len = self.prefix_len + index;
            let frame = &mut self.frames[index];
            let node = self.view.node(frame.address)?;
            let next = frame.next;
            let output = frame.output;
            if next == 0 {
                frame.next = 1;
                if let Some(value) = node.final_output.and_then(|value| output.checked_add(value)) {
                    return Some((&self.key[..key_len], value));
                }
            } else if usize::from(next) <= node.count {
                let arc = node.arc(usize::from(next) - 1);
                frame.next += 1;
                if let Some(output) = output.checked_add(arc.output) {
                    self.key[key_len] = arc.label;
                    self.frames[self.depth] = Frame { address: arc.target, output, next: 0 };
                    self.depth += 1;
                }
            } else {
                self.depth -= 1;
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_own::{BrandedAlloc, Erased, with_brand};

    #[test]
    fn fst_exact_prefix_and_output_pushing() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let branded = BrandedAlloc::new(&counting, brand);
            let erased = Erased::new(branded.alloc());
            let handle = erased.handle();
            let entries: [(&[u8], u64); 6] = [
                (b"", 42),
                (b"crates/a/src", u64::MAX),
                (b"crates/a/src/lib.rs", u64::MAX - 1),
                (b"crates/a/src/main.rs", 7),
                (b"crates/b/Cargo.toml", 0),
                (b"crates/b/src/lib.rs", u64::MAX),
            ];
            let bytes = LinearGuard::new(
                with alloc = handle { build_fst(entries) }.unwrap(),
                |v| v.drop_with(handle),
            );
            let before = counting.allocations();
            let view = FstView::from_bytes(bytes.as_slice()).unwrap();
            assert_eq!(view.len(), entries.len());
            for (key, value) in entries {
                assert_eq!(view.get(key), Some(value));
            }
            for key in [b"crates/a/sr".as_slice(), b"crates/a/src/lib.rsx", b"crates/a/src/lix.rs", b"z"] {
                assert_eq!(view.get(key), None);
            }
            assert_prefix(view, b"", &entries);
            assert_prefix(view, b"crates/a/", &entries[1..4]);
            assert_prefix(view, b"crates/a/src", &entries[1..4]);
            assert_prefix(view, b"crates/a/src/lib.rs", &entries[2..3]);
            assert_prefix(view, b"crates/c/", &[]);
            assert_eq!(counting.allocations(), before);
        });
        counting.assert_empty();
    }

    fn assert_prefix(view: FstView<'_>, prefix: &[u8], expected: &[(&[u8], u64)]) {
        let mut iter = view.prefix_iter(prefix);
        for &entry in expected {
            assert_eq!(iter.next(), Some(entry));
        }
        assert_eq!(iter.next(), None);
        assert_eq!(iter.next(), None);
    }

    const PACKAGES: usize = 128;
    const FILES: [&[u8]; 6] = [
        b"Cargo.toml", b"src/lib.rs", b"src/main.rs", b"src/model.rs", b"src/types.rs",
        b"tests/integration.rs",
    ];

    #[test]
    fn fst_workspace_paths_share_canonical_suffix_addresses() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let branded = BrandedAlloc::new(&counting, brand);
            let erased = Erased::new(branded.alloc());
            let handle = erased.handle();
            with alloc = handle {
                let mut builder = LinearGuard::new(FstBuilder::new().unwrap(), |v| v.drop_with(handle));
                let mut key = [0; 40];
                let mut previous = [0; 40];
                let mut previous_len = 0;
                let mut trie_nodes = 1;
                let mut raw_bytes = 0;
                for package in 0..PACKAGES {
                    for (file, suffix) in FILES.into_iter().enumerate() {
                        let len = workspace_path(&mut key, package, suffix);
                        let key = &key[..len];
                        let lcp = previous[..previous_len].iter().zip(key)
                            .take_while(|(a, b)| a == b).count();
                        trie_nodes += len - lcp;
                        raw_bytes += len;
                        previous[..len].copy_from_slice(key);
                        previous_len = len;
                        builder.push(key, (package * FILES.len() + file) as u64).unwrap();
                    }
                }
                let bytes = LinearGuard::new(LinearGuard::dismiss(builder).finish().unwrap(), |v| v.drop_with(handle));
                let view = FstView::from_bytes(bytes.as_slice()).unwrap();
                let (first, first_output) = view.walk(b"crates/pkg_000/").unwrap();
                let (last, last_output) = view.walk(b"crates/pkg_127/").unwrap();
                assert_eq!(first, last, "equivalent states must share the exact address");
                assert_eq!(last_output - first_output, 127 * FILES.len() as u64);
                assert_eq!(view.len(), PACKAGES * FILES.len());
                let states = view.state_count();
                let bytes = view.byte_len();
                let keys = view.len();
                assert_eq!((bytes, keys, raw_bytes), (1056, 768, 21120));
                assert_eq!((states, trie_nodes), (62, 8219));
                assert!(states * 20 < trie_nodes, "FST has {states} states for {trie_nodes} trie states");
                assert!(bytes < 10 * keys, "FST encodes {keys} keys in {bytes} bytes");
                assert!(bytes * 3 < raw_bytes, "FST encodes {raw_bytes} raw path bytes in {bytes} bytes");
                for package in 0..PACKAGES {
                    for (file, suffix) in FILES.into_iter().enumerate() {
                        let len = workspace_path(&mut key, package, suffix);
                        assert_eq!(view.get(&key[..len]), Some((package * FILES.len() + file) as u64));
                    }
                }
            }
        });
        counting.assert_empty();
    }

    fn workspace_path(key: &mut [u8; 40], package: usize, suffix: &[u8]) -> usize {
        key[..15].copy_from_slice(b"crates/pkg_000/");
        key[11] += (package / 100) as u8;
        key[12] += (package / 10 % 10) as u8;
        key[13] += (package % 10) as u8;
        let len = 15 + suffix.len();
        key[15..len].copy_from_slice(suffix);
        len
    }

    #[test]
    fn fst_matches_sorted_model_for_binary_keys_and_arbitrary_values() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let branded = BrandedAlloc::new(&counting, brand);
            let erased = Erased::new(branded.alloc());
            let handle = erased.handle();
            with alloc = handle {
                let mut random = 0x9e37_79b9_7f4a_7c15u64;
                for _ in 0..32 {
                    let mut keys = [[0u8; 3]; 128];
                    let mut lengths = [0; 128];
                    let mut values = [0; 128];
                    let mut used = 0;
                    let mut builder = LinearGuard::new(FstBuilder::new().unwrap(), |v| v.drop_with(handle));
                    for a in [0u8, 1, 128, 255] {
                        for b in 0..16 {
                            for len in [2, 3] {
                                random ^= random << 13;
                                random ^= random >> 7;
                                random ^= random << 17;
                                if random & 3 == 0 {
                                    continue;
                                }
                                keys[used] = [a, b, 255];
                                lengths[used] = len;
                                values[used] = random;
                                builder.push(&keys[used][..len], random).unwrap();
                                used += 1;
                            }
                        }
                    }
                    let bytes = LinearGuard::new(LinearGuard::dismiss(builder).finish().unwrap(), |v| v.drop_with(handle));
                    let view = FstView::from_bytes(bytes.as_slice()).unwrap();
                    assert_eq!(view.len(), used);
                    for prefix in [b"".as_slice(), b"\0", b"\x80", b"\xff", b"\x80\x05", b"\x02"] {
                        let mut iter = view.prefix_iter(prefix);
                        for idx in 0..used {
                            let key = &keys[idx][..lengths[idx]];
                            assert_eq!(view.get(key), Some(values[idx]));
                            assert_eq!(view.get(&[key[0], key[1], 254]), None);
                            assert_eq!(view.get(&[key[0], key[1], 255, 0]), None);
                            if key.starts_with(prefix) {
                                assert_eq!(iter.next(), Some((key, values[idx])));
                            }
                        }
                        assert_eq!(iter.next(), None);
                    }
                }
            }
        });
        counting.assert_empty();
    }

    #[test]
    fn fst_empty_order_limits_and_malformed_wire() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let branded = BrandedAlloc::new(&counting, brand);
            let erased = Erased::new(branded.alloc());
            let handle = erased.handle();
            with alloc = handle {
                let empty = LinearGuard::new(build_fst(core::iter::empty()).unwrap(), |v| v.drop_with(handle));
                let view = FstView::from_bytes(empty.as_slice()).unwrap();
                assert!(view.is_empty());
                assert_eq!(view.state_count(), 1);
                assert_eq!(view.get(b""), None);
                assert_prefix(view, b"", &[]);

                let mut builder = LinearGuard::new(FstBuilder::new().unwrap(), |v| v.drop_with(handle));
                builder.push(b"b", u64::MAX).unwrap();
                assert_eq!(builder.push(b"a", 0), Err(FstError::OutOfOrder));
                assert_eq!(builder.push(b"b", 0), Err(FstError::Duplicate));
                assert_eq!(builder.push(&[b'z'; MAX_KEY_LEN + 1], 0), Err(FstError::TooLarge));
                builder.push(b"c", 2).unwrap();
                let mut bytes = LinearGuard::new(LinearGuard::dismiss(builder).finish().unwrap(), |v| v.drop_with(handle));
                let view = FstView::from_bytes(bytes.as_slice()).unwrap();
                assert_prefix(view, b"", &[(b"b", u64::MAX), (b"c", 2)]);
                let len = bytes.len();
                let root = view.root as usize;
                let last = view.nodes_end;
                for end in 0..len {
                    assert_eq!(FstView::from_bytes(&bytes.as_slice()[..end]), Err(FstError::Malformed));
                }
                for (offset, value) in [(0, 0), (4, 0), (8, 0), (12, 0), (16, 0), (root + 3, 0), (last, 0)] {
                    let old = bytes[offset];
                    assert_ne!(old, value);
                    bytes[offset] = value;
                    assert_eq!(FstView::from_bytes(bytes.as_slice()), Err(FstError::Malformed));
                    bytes[offset] = old;
                }
                let key = [b'z'; MAX_KEY_LEN];
                let deep = LinearGuard::new(build_fst([(key.as_slice(), 5)]).unwrap(), |v| v.drop_with(handle));
                let view = FstView::from_bytes(deep.as_slice()).unwrap();
                assert_prefix(view, b"z", &[(key.as_slice(), 5)]);
            }
        });
        counting.assert_empty();
    }

    #[test]
    fn fst_snapshot_codec_indexes_modules_assets_and_origins() {
        use crate::format::{
            ModuleDigest, SnapshotAssetRow, SnapshotInput, SnapshotModuleRow, SnapshotOriginRow,
            VerifiedSnapshot, encode_snapshot_record,
        };
        use blaze_id::ContentId;
        use blaze_item_merkle::TreeDigest;

        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let module = |rel_path, id| SnapshotModuleRow {
                rel_path,
                module_digest: ModuleDigest([id; 32]),
                tree_digest: TreeDigest([id; 32]),
            };
            let lib = module("src/lib.rs", 1);
            let main = module("src/main.rs", 2);
            let proc_macro = module("macros/src/lib.rs", 3);
            let asset = SnapshotAssetRow {
                rel_path: "Cargo.toml",
                content_id: ContentId([4; 32]),
                byte_len: 17,
            };
            let origin = SnapshotOriginRow {
                rel_path: "src/lib.rs",
                original_bytes_id: ContentId([5; 32]),
            };
            let (digest, bytes) = encode_snapshot_record(
                &SnapshotInput {
                    parents: &[],
                    timestamp_ns: 7,
                    manifest_digest: asset.content_id,
                    attestation_digest: None,
                    crates: &[],
                    modules: &[main, proc_macro, lib],
                    assets: &[asset],
                    origin_map: &[origin],
                },
                &alloc,
            ).unwrap();
            let bytes = LinearGuard::new(bytes, |v| v.free(&alloc));
            let view = VerifiedSnapshot::open(bytes.as_slice()).unwrap();
            assert_eq!(view.snapshot_digest(), digest);
            assert_eq!(view.module_at_path(lib.rel_path), Some(lib));
            assert_eq!(view.asset_at_path(asset.rel_path), Some(asset));
            assert_eq!(view.origin_at_path(origin.rel_path), Some(origin));
            assert_eq!(view.module_at_path("src/"), None);
            assert_eq!(view.asset_at_path(lib.rel_path), None);
            assert_eq!(view.origin_at_path(main.rel_path), None);
            let mut modules = view.modules_with_prefix("src/");
            assert_eq!(modules.next(), Some(lib));
            assert_eq!(modules.next(), Some(main));
            assert_eq!(modules.next(), None);
        });
        counting.assert_empty();
    }
}
