//! A tree as stored bytes read in place (the front end's parse step's record,
//! `blaze_front_items::parse`): its columns one after another behind a head saying where each is,
//! so reading a tree back is checking the head and lending each column from the bytes as they
//! are mapped. Nothing is decoded: [`FlatTree::from_image`] copies only the kept hashes (written
//! as they are made, so not in read-only bytes), the lazy nodes' list and the parsed parts'
//! errors, and makes the lazy nodes' slots.
//!
//! A record, little-endian, from a multiple of 8, every offset from its start:
//!
//! - the head: [`FIXED`] `u32`s ([`MAGIC`], the record's length in bytes, the elements,
//!   whether it has lazy nodes, the expander's data, how many parsed parts follow, how many
//!   errors they have, 0), then an offset and a count for each [`Column`];
//! - the columns, each from a multiple of 8, as the tree's block holds them: a `(u32, u32)` is
//!   two `u32`s, a `(u32, u16)` a `u32`, a `u16` and two bytes of 0, a kept hash two `u64`s
//!   (low, high; 0 for not made);
//! - each parsed part's tree, a record of this layout without lazy nodes, its offset and length
//!   in a [`Column::Parts`] row `[lazy node's index, offset, length, first error, errors, 0]`,
//!   its errors rows `[start, end, message offset, message length]` of [`Column::Errors`] with
//!   the messages' bytes in [`Column::Messages`].
//!
//! Reading validates the layout and walks the packed preorder before exposing a tree.
//! The store still authenticates the contents, including cached hashes and language data.

use core::{mem::size_of, ops::Range};
use std::{boxed::Box, sync::OnceLock, vec::Vec};

use blaze_bytes::{le::get_u32 as u32_at, Bytes};
use blaze_ids::bits::words_for;

use super::{
    block::{bytes_of, Block, Col, Viewable},
    wide, Expand, FlatTree, Kept, Lazy, Part, Slot, FAR, FAR_KIND, HUGE, LAZY, LONG, MARK, NODE,
    NO_PARENT, TAG, TOKEN, UP, VALUE,
};
use crate::{Text, TextRange, TextSize};

/// What a record starts with; a new layout is a new value, as is [`IMAGE_LAYOUT`].
const MAGIC: u32 = u32::from_le_bytes(*b"bzt1");

/// The layout's version, for the store's schema: bumped with [`MAGIC`] on any change to what a
/// record holds or where.
pub const IMAGE_LAYOUT: u32 = 1;

/// The head's `u32`s before the columns' offsets and counts.
const FIXED: usize = 8;

/// The columns of a record, in the order they are written.
#[derive(Clone, Copy, Debug)]
enum Column {
    Nodes,
    KeptBits,
    KeptHashes,
    Words,
    Ranks,
    NodeParents,
    Far,
    Kinds,
    Big,
    Marks,
    KeptRanks,
    KeptElements,
    LazyNodes,
    Parts,
    Errors,
    Messages,
}

impl Column {
    const fn index(self) -> usize {
        match self {
            Self::Nodes => 0,
            Self::KeptBits => 1,
            Self::KeptHashes => 2,
            Self::Words => 3,
            Self::Ranks => 4,
            Self::NodeParents => 5,
            Self::Far => 6,
            Self::Kinds => 7,
            Self::Big => 8,
            Self::Marks => 9,
            Self::KeptRanks => 10,
            Self::KeptElements => 11,
            Self::LazyNodes => 12,
            Self::Parts => 13,
            Self::Errors => 14,
            Self::Messages => 15,
        }
    }
}

const COLUMNS: usize = Column::Messages.index() + 1;
/// The head's length in `u32`s.
const HEAD: usize = FIXED + 2 * COLUMNS;
/// A [`Column::Parts`] row's `u32`s.
const PART: usize = 6;
/// A [`Column::Errors`] row's `u32`s.
const ERROR: usize = 4;

/// Why a tree record could not be written or read, and the byte where it starts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImageError {
    pub at: usize,
    pub what: &'static str,
}

impl core::fmt::Display for ImageError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{} (the tree record at byte {})", self.what, self.at)
    }
}

impl core::error::Error for ImageError {}

impl FlatTree {
    /// Appends the tree, with the lazy parts parsed so far and their errors, to `out` as a
    /// record read in place by [`FlatTree::from_image`]: from the next multiple of 8 of
    /// `out`'s length, which is where in `out` it is.
    /// On error, leaves the original bytes intact, including any unaligned suffix.
    pub fn write_image(&self, out: &mut Vec<u8>) -> Result<Range<usize>, ImageError> {
        let before = out.len();
        let result = self.write_record(out);
        if result.is_err() {
            out.truncate(before);
        }
        result
    }

    fn write_record(&self, out: &mut Vec<u8>) -> Result<Range<usize>, ImageError> {
        if cfg!(target_endian = "big") {
            return Err(ImageError { at: out.len(), what: "a tree record requires little-endian storage" });
        }
        pad(out);
        let start = out.len();
        let word = |n| record_word(start, n);
        out.extend_from_slice(&[0; HEAD * 4]);
        let header_end = out.len();
        let mut head = [0u32; HEAD];
        let mut w = Writer { out: &mut *out, start, head: &mut head };
        let Kept { elements, bits, ranks: kept_ranks, hashes } = &self.kept;
        let nodes = &self.nodes;
        w.column(Column::Nodes, nodes.len(), |out| out.extend_from_slice(bytes_of(nodes)))?;
        w.column(Column::KeptBits, bits.len(), |out| out.extend_from_slice(bytes_of(bits)))?;
        w.column(Column::KeptHashes, hashes.len(), |out| {
            for slot in hashes.iter() {
                let hash = slot.value();
                out.extend_from_slice(&hash.to_le_bytes());
            }
        })?;
        for (column, values) in [
            (Column::Words, &self.words),
            (Column::Ranks, &self.ranks),
            (Column::NodeParents, &self.node_parents),
        ] {
            w.column(column, values.len(), |out| out.extend_from_slice(bytes_of(values)))?;
        }
        for (column, pairs) in [(Column::Far, &self.far), (Column::Big, &self.big)] {
            w.column(column, pairs.len(), |out| {
                for &(a, b) in pairs.iter() {
                    out.extend_from_slice(&a.to_le_bytes());
                    out.extend_from_slice(&b.to_le_bytes());
                }
            })?;
        }
        w.column(Column::Kinds, self.kinds.len(), |out| {
            for &(at, kind) in self.kinds.iter() {
                out.extend_from_slice(&at.to_le_bytes());
                out.extend_from_slice(&kind.to_le_bytes());
                out.extend_from_slice(&[0, 0]);
            }
        })?;
        for (column, values) in [
            (Column::Marks, &self.marks),
            (Column::KeptRanks, kept_ranks),
            (Column::KeptElements, elements),
        ] {
            w.column(column, values.len(), |out| out.extend_from_slice(bytes_of(values)))?;
        }
        if let Some(lazy) = &self.lazy {
            w.head[3] = 1;
            w.head[4] = lazy.data;
            w.column(Column::LazyNodes, lazy.nodes.len(), |out| {
                out.extend_from_slice(bytes_of(&lazy.nodes))
            })?;
            // alloc: the rows of the parsed parts and their errors, once per tree stored
            let (mut parts, mut errors, mut messages) = (Vec::new(), Vec::new(), Vec::new());
            for (index, part) in lazy.parts.iter().enumerate() {
                let Some(part) = part.get() else { continue };
                if part.tree.lazy.is_some() {
                    return Err(ImageError { at: start, what: "a part has lazy nodes" });
                }
                let tree = part.tree.write_record(w.out)?;
                let first = errors.len() / ERROR;
                for (range, message) in part.errors.iter() {
                    errors.extend([u32::from(range.start()), u32::from(range.end())]);
                    errors.extend([word(messages.len())?, word(message.len())?]);
                    messages.extend_from_slice(message.as_bytes());
                }
                let (at, len) = (word(tree.start - start)?, word(tree.len())?);
                parts.extend([word(index)?, at, len, word(first)?, word(part.errors.len())?, 0]);
            }
            w.head[5] = word(parts.len() / PART)?;
            w.head[6] = word(errors.len() / ERROR)?;
            let tables = [(Column::Parts, &parts, PART), (Column::Errors, &errors, ERROR)];
            for (column, rows, width) in tables {
                w.column(column, rows.len() / width, |out| out.extend_from_slice(bytes_of(rows)))?;
            }
            w.column(Column::Messages, messages.len(), |out| out.extend_from_slice(&messages))?;
        }
        pad(w.out);
        let end = w.out.len();
        head[0] = MAGIC;
        head[1] = word(end - start)?;
        head[2] = self.len();
        out[start..header_end].copy_from_slice(bytes_of(&head));
        Ok(start..end)
    }

    /// The tree of the record at byte `at` of `bytes` ([`FlatTree::write_image`]), over
    /// `source`, its columns read in place from `bytes`, which it holds; its unparsed lazy nodes
    /// are parsed by `expand`. An error says what about the bytes is not a tree.
    pub fn from_image(
        bytes: &Bytes,
        at: usize,
        source: Text,
        expand: Expand,
    ) -> Result<FlatTree, ImageError> {
        Self::read_record(bytes, at, source, expand, None)
    }

    fn read_record(
        bytes: &Bytes,
        at: usize,
        source: Text,
        expand: Expand,
        part_range: Option<TextRange>,
    ) -> Result<FlatTree, ImageError> {
        let wrong = |what| ImageError { at, what };
        if cfg!(target_endian = "big") {
            return Err(wrong("a big-endian target reads no stored tree"));
        }
        let header = bytes.get(at..).and_then(|tail| tail.get(..HEAD * 4))
            .ok_or(wrong("a record past the end of its bytes"))?;
        if at % 8 != 0 || header.as_ptr().align_offset(8) != 0 {
            return Err(wrong("a column not aligned for its values"));
        }
        let mut head = [0u32; HEAD];
        for (n, word) in head.iter_mut().enumerate() {
            *word = u32_at(header, 4 * n).ok_or(wrong("a record past the end of its bytes"))?;
        }
        if head[0] != MAGIC {
            return Err(wrong("not a tree record of this layout"));
        }
        let len = wide(head[1]);
        if len < HEAD * 4 || at.checked_add(len).map_or(true, |end| end > bytes.len()) {
            return Err(wrong("a record's length past the end of its bytes"));
        }
        let record = Record { at, len, head: &head };
        if part_range.is_some() && head[3] != 0 {
            return Err(wrong("a parsed part cannot have lazy nodes"));
        }
        let parts_start = record.layout(bytes)?;
        let elements = wide(head[2]);
        let kept = record.count(Column::KeptHashes);
        if kept > record.count(Column::NodeParents) || kept > elements
            || record.count(Column::KeptElements) != kept
        {
            return Err(wrong("invalid kept column lengths"));
        }
        let (hashes_at, _) = record.span(Column::KeptHashes, 16)?;
        let slots = core::alloc::Layout::array::<Slot>(kept)
            .map_err(|_| wrong("too many kept hash slots"))?;
        // clone: a handle on the mapped bytes, which the tree's borrowed columns keep alive
        let mut block = Block::holding(slots.size(), bytes.clone());
        let nodes: Col<u64> = record.view(&block, Column::Nodes)?;
        let bits: Col<u64> = record.view(&block, Column::KeptBits)?;
        let words: Col<u32> = record.view(&block, Column::Words)?;
        let ranks: Col<u32> = record.view(&block, Column::Ranks)?;
        let node_parents: Col<u32> = record.view(&block, Column::NodeParents)?;
        let far: Col<(u32, u32)> = record.view(&block, Column::Far)?;
        let kinds: Col<(u32, u16)> = record.view(&block, Column::Kinds)?;
        let big: Col<(u32, u32)> = record.view(&block, Column::Big)?;
        let marks: Col<u32> = record.view(&block, Column::Marks)?;
        let kept_ranks: Col<u32> = record.view(&block, Column::KeptRanks)?;
        let kept_elements: Col<u32> = record.view(&block, Column::KeptElements)?;
        let parents = node_parents.len();
        let kept_words = match kept {
            0 => 0,
            _ => words_for(parents),
        };
        let fits = elements > 0
            && words.len() == elements
            && nodes.len() == words_for(elements)
            && ranks.len() == nodes.len()
            && marks.len() == elements / wide(MARK) + 1
            && bits.len() == kept_words
            && kept_ranks.len() == kept_words;
        if !fits {
            return Err(wrong("columns of other lengths than the tree's elements make them"));
        }
        if let Some(range) = part_range {
            if marks[0] != u32::from(range.start()) {
                return Err(wrong("a part that is not its lazy node over its text"));
            }
        }
        let hashes = kept.checked_mul(16)
            .and_then(|len| bytes.get(hashes_at..)?.get(..len))
            .ok_or(wrong("truncated kept hashes"))?;
        // Block::fill visits exactly 0..kept, each with 16 bytes checked above.
        let hashes = block.fill(kept, |n| {
            let mut raw = [0; 16];
            raw.copy_from_slice(&hashes[n * 16..(n + 1) * 16]);
            Slot::new(u128::from_le_bytes(raw))
        });
        let lazy = match head[3] {
            0 if record.count(Column::LazyNodes) == 0 && head[5] == 0 => None,
            1 => Some(record.lazy(&block, head[4], expand, elements)?),
            _ => return Err(wrong("lazy nodes in a tree without an expander")),
        };
        let kept = Kept { elements: kept_elements, bits, ranks: kept_ranks, hashes };
        let tree = FlatTree {
            source,
            words,
            nodes,
            ranks,
            node_parents,
            far,
            kinds,
            big,
            marks,
            lazy,
            kept,
            block,
        };
        record.validate(&tree)?;
        if tree.lazy.is_some() {
            record.parts(bytes, &tree, expand, parts_start)?;
        }
        Ok(tree)
    }

    /// Whether its columns are read in place from stored bytes ([`FlatTree::from_image`]).
    pub fn is_read_in_place(&self) -> bool {
        self.block.is_held()
    }
}

/// A record being written: the head is written last, over the room left for it.
struct Writer<'a> {
    out: &'a mut Vec<u8>,
    start: usize,
    head: &'a mut [u32; HEAD],
}

impl Writer<'_> {
    /// Writes `column`, `count` values, from the next multiple of 8.
    fn column(
        &mut self,
        column: Column,
        count: usize,
        write: impl FnOnce(&mut Vec<u8>),
    ) -> Result<(), ImageError> {
        let count = record_word(self.start, count)?;
        pad(self.out);
        let at = record_word(self.start, self.out.len() - self.start)?;
        write(self.out);
        self.head[FIXED + 2 * column.index()] = at;
        self.head[FIXED + 2 * column.index() + 1] = count;
        Ok(())
    }
}

fn pad(out: &mut Vec<u8>) {
    // At most seven bytes, without rounding up an absolute offset.
    for _ in 0..(8 - out.len() % 8) % 8 {
        out.push(0);
    }
}

fn record_word(at: usize, n: usize) -> Result<u32, ImageError> {
    u32::try_from(n).map_err(|_| ImageError { at, what: "tree record exceeds the u32 limit" })
}

/// A record whose head was read: where it is in the bytes, and its head.
struct Record<'a> {
    at: usize,
    len: usize,
    head: &'a [u32; HEAD],
}

impl Record<'_> {
    fn wrong(&self, what: &'static str) -> ImageError {
        ImageError { at: self.at, what }
    }

    fn count(&self, column: Column) -> usize {
        wide(self.head[FIXED + 2 * column.index() + 1])
    }

    /// Reproduce the writer's placement before any allocation. Only the space
    /// between the lazy list and the parts table may hold nested records.
    fn layout(&self, bytes: &[u8]) -> Result<usize, ImageError> {
        let mut next = self.at + HEAD * 4;
        let mut parts_start = next;
        for (column, width) in [
            (Column::Nodes, 8), (Column::KeptBits, 8), (Column::KeptHashes, 16),
            (Column::Words, 4), (Column::Ranks, 4), (Column::NodeParents, 4),
            (Column::Far, 8), (Column::Big, 8), (Column::Kinds, 8),
            (Column::Marks, 4), (Column::KeptRanks, 4), (Column::KeptElements, 4),
            (Column::LazyNodes, 4), (Column::Parts, PART * 4),
            (Column::Errors, ERROR * 4), (Column::Messages, 1),
        ] {
            let (start, count) = self.span(column, width)?;
            if self.head[3] == 0 && column.index() >= Column::LazyNodes.index() {
                if start != self.at || count != 0 {
                    return Err(self.wrong("lazy columns without an expander"));
                }
                continue;
            }
            if matches!(column, Column::Parts) && start >= next && start % 8 == 0 {
                parts_start = next;
                next = start;
            }
            if start != next {
                return Err(self.wrong("a misplaced or overlapping tree column"));
            }
            // The span is inside a byte slice, whose size is at most isize::MAX.
            let end = start + count * width;
            next = end.checked_add(7).ok_or(self.wrong("tree alignment overflow"))? & !7;
            if next > self.at + self.len
                || bytes.get(end..next).map_or(true, |pad| pad.iter().any(|&b| b != 0))
            {
                return Err(self.wrong("invalid tree column padding"));
            }
            if matches!(column, Column::Kinds)
                && bytes[start..end].chunks_exact(width).any(|row| row[6] != 0 || row[7] != 0)
            {
                return Err(self.wrong("invalid extended kind padding"));
            }
        }
        if next != self.at + self.len || self.head[7] != 0
            || self.head[3] > 1 || (self.head[3] == 0 && self.head[4] != 0)
            || self.count(Column::Parts) != wide(self.head[5])
            || self.count(Column::Errors) != wide(self.head[6])
        {
            return Err(self.wrong("inconsistent tree header"));
        }
        Ok(parts_start)
    }

    fn validate(&self, tree: &FlatTree) -> Result<(), ImageError> {
        let kept = &tree.kept;
        for (bits, ranks, len, count) in [
            (&tree.nodes[..], &tree.ranks[..], tree.words.len(), tree.node_parents.len()),
            (&kept.bits[..], &kept.ranks[..], tree.node_parents.len(), kept.elements.len()),
        ] {
            let mut before = 0usize;
            for (i, &word) in bits.iter().enumerate() {
                let remaining = len - i * 64;
                if wide(ranks[i]) != before || (remaining < 64 && word >> remaining != 0) {
                    return Err(self.wrong("invalid bit column rank or padding"));
                }
                before += wide(word.count_ones());
            }
            if before != count {
                return Err(self.wrong("invalid bit column population"));
            }
        }

        // Consume the side tables in lockstep. Only after this pass may
        // random access use binary search or rank to decode a word.
        let mut kinds = tree.kinds.iter();
        let mut far = tree.far.iter();
        let mut big = tree.big.iter();
        let mut lazy = tree.lazy_nodes().iter();
        let mut saved = kept.elements.iter();
        let mut rank = 0usize;
        let mut offset = tree.marks[0];
        if !tree.source.is_char_boundary(wide(offset)) {
            return Err(self.wrong("tree starts outside a source character boundary"));
        }
        for (at, &word) in (0..tree.len()).zip(tree.words.iter()) {
            let i = wide(at);
            if at % MARK == 0 && tree.marks[i / wide(MARK)] != offset {
                return Err(self.wrong("incorrect tree text mark"));
            }
            let tag = word & TAG;
            let node = tree.nodes[i / 64] >> (i % 64) & 1 != 0;
            if node != (tag == NODE) || !matches!(tag, NODE | TOKEN | LAZY)
                || (at == 0 && tag == TOKEN)
            {
                return Err(self.wrong("invalid element tag or node bit"));
            }
            if word & FAR_KIND == FAR_KIND {
                let Some(&(key, kind)) = kinds.next() else {
                    return Err(self.wrong("missing extended kind"));
                };
                if key != at || u32::from(kind) < FAR_KIND {
                    return Err(self.wrong("invalid extended kind"));
                }
            }
            let limit = if node { HUGE } else { LONG };
            let mut value = (word >> VALUE) & limit;
            if value == limit {
                let Some(&(key, full)) = big.next() else {
                    return Err(self.wrong("missing extended size"));
                };
                if key != at || full < limit {
                    return Err(self.wrong("invalid extended size"));
                }
                value = full;
            }
            if node {
                if value == 0 || value > tree.len() - at {
                    return Err(self.wrong("invalid subtree extent"));
                }
                if !kept.bits.is_empty() && kept.bits[rank / 64] >> (rank % 64) & 1 != 0
                    && saved.next() != Some(&at)
                {
                    return Err(self.wrong("invalid kept node index"));
                }
                rank += 1;
            } else {
                if tag == LAZY && lazy.next() != Some(&at) {
                    return Err(self.wrong("invalid lazy node index"));
                }
                let up = word >> UP;
                if up == FAR {
                    let Some(&(key, parent)) = far.next() else {
                        return Err(self.wrong("missing extended parent"));
                    };
                    if key != at || at.checked_sub(parent).map_or(true, |d| d < FAR) {
                        return Err(self.wrong("invalid extended parent"));
                    }
                } else if up > at {
                    return Err(self.wrong("leaf parent before the tree"));
                }
                offset = offset.checked_add(value).ok_or(self.wrong("tree text overflow"))?;
                if !tree.source.is_char_boundary(wide(offset)) {
                    return Err(self.wrong("leaf ends outside a source character boundary"));
                }
            }
        }
        if kinds.len() != 0 || far.len() != 0 || big.len() != 0
            || lazy.len() != 0 || saved.len() != 0
            || (tree.len() % MARK == 0 && tree.marks.last() != Some(&offset))
        {
            return Err(self.wrong("extra tree entries or wrong final mark"));
        }

        // The validated prefix is its own stack. Every ascent follows an
        // already checked strict ancestor. Equal ends close together.
        let mut parent = NO_PARENT;
        let mut end = tree.len();
        for at in 0..tree.len() {
            while at == end && parent != NO_PARENT {
                parent = tree.parent(parent).unwrap_or(NO_PARENT);
                end = if parent == NO_PARENT { tree.len() } else { tree.end(parent) };
            }
            let child_end = tree.end(at);
            if (at != 0 && parent == NO_PARENT) || tree.parent(at).unwrap_or(NO_PARENT) != parent
                || child_end > end
            {
                return Err(self.wrong("inconsistent parent or crossing subtrees"));
            }
            if tree.words[wide(at)] & TAG == NODE {
                parent = at;
                end = child_end;
            }
        }
        Ok(())
    }

    /// Where `column`'s values of `size` bytes start in the bytes, and how many there are:
    /// inside the record, or an error.
    fn span(&self, column: Column, size: usize) -> Result<(usize, usize), ImageError> {
        let (offset, count) = (wide(self.head[FIXED + 2 * column.index()]), self.count(column));
        let end = count.checked_mul(size).and_then(|it| it.checked_add(offset));
        if end.map_or(true, |end| end > self.len) || (count != 0 && offset < HEAD * 4) {
            return Err(self.wrong("a column outside its record"));
        }
        Ok((self.at + offset, count))
    }

    /// `column`, borrowed from the bytes `block` holds.
    fn view<T: Viewable>(&self, block: &Block, column: Column) -> Result<Col<T>, ImageError> {
        let (at, count) = self.span(column, size_of::<T>())?;
        block.borrow(at, count).ok_or(self.wrong("a column not aligned for its values"))
    }

    /// The lazy nodes, with a slot for each part.
    fn lazy(
        &self,
        block: &Block,
        data: u32,
        expand: Expand,
        elements: usize,
    ) -> Result<Box<Lazy>, ImageError> {
        let nodes: Col<u32> = self.view(block, Column::LazyNodes)?;
        let ascending = nodes.windows(2).all(|it| it[0] < it[1]);
        if nodes.is_empty() || !ascending || nodes.last().map_or(false, |&it| wide(it) >= elements)
        {
            return Err(self.wrong("lazy nodes out of order or past the tree"));
        }
        core::alloc::Layout::array::<OnceLock<Part>>(nodes.len())
            .map_err(|_| self.wrong("too many lazy nodes"))?;
        // alloc: the lazy nodes and their parts' slots, once per tree read
        let parts = (0..nodes.len()).map(|_| OnceLock::new()).collect();
        // alloc: as above
        Ok(Box::new(Lazy { nodes: nodes.to_vec().into(), parts, expand, data }))
    }

    /// Reads the parsed parts into `tree`'s slots.
    fn parts(
        &self,
        bytes: &Bytes,
        tree: &FlatTree,
        expand: Expand,
        mut next: usize,
    ) -> Result<(), ImageError> {
        let lazy = tree.lazy.as_deref().ok_or(self.wrong("parts without lazy nodes"))?;
        let (rows, parts) = self.span(Column::Parts, PART * 4)?;
        let (errors_at, errors) = self.span(Column::Errors, ERROR * 4)?;
        let (messages_at, messages) = self.span(Column::Messages, 1)?;
        let messages = bytes.get(messages_at..).and_then(|tail| tail.get(..messages))
            .ok_or(self.wrong("messages outside their record"))?;
        let row = |at: usize, n: usize| {
            u32_at(bytes, at + 4 * n).ok_or(self.wrong("incomplete part or error row"))
        };
        let mut previous = None;
        let mut next_error = 0;
        let mut next_message = 0usize;
        for part in 0..parts {
            let at = rows + PART * 4 * part;
            let index = wide(row(at, 0)?);
            let offset = wide(row(at, 1)?);
            let length = row(at, 2)?;
            let len = wide(length);
            let first = wide(row(at, 3)?);
            let count = wide(row(at, 4)?);
            let Some(&node) = lazy.nodes.get(index) else {
                return Err(self.wrong("a part of no lazy node"));
            };
            if previous.map_or(false, |prior| prior >= index) || row(at, 5)? != 0 {
                return Err(self.wrong("invalid or unordered part rows"));
            }
            previous = Some(index);
            if offset != next - self.at || len < HEAD * 4
                || next.checked_add(len).map_or(true, |end| end > rows)
                || u32_at(bytes, next + 4) != Some(length)
                || first != next_error || first.checked_add(count).map_or(true, |end| end > errors)
            {
                return Err(self.wrong("a part outside its record"));
            }
            let (kind, range) = (tree.kind(node), tree.range(node));
            // clone: a handle on the file's text, which a part shares
            let part = FlatTree::read_record(bytes, next, tree.source.clone(), expand, Some(range))?;
            next += len;
            next_error = first + count;
            let matches = part.lazy.is_none()
                && !part.is_token(0)
                && part.kind(0) == kind
                && part.range(0) == range;
            if !matches {
                return Err(self.wrong("a part that is not its lazy node over its text"));
            }
            // alloc: the part's errors, as a parse makes them
            core::alloc::Layout::array::<(TextRange, Box<str>)>(count)
                .map_err(|_| self.wrong("too many errors in a part"))?;
            let mut read = Vec::with_capacity(count);
            for error in first..next_error {
                let at = errors_at + ERROR * 4 * error;
                let (start, end) = (row(at, 0)?, row(at, 1)?);
                if wide(row(at, 2)?) != next_message
                    || tree.source.as_str().get(wide(start)..wide(end)).is_none()
                {
                    return Err(self.wrong("an error of a part that is not one"));
                }
                let until = next_message.checked_add(wide(row(at, 3)?))
                    .ok_or(self.wrong("part message length overflow"))?;
                let message = messages.get(next_message..until)
                    .ok_or(self.wrong("part message outside its record"))?;
                let message = core::str::from_utf8(message)
                    .map_err(|_| self.wrong("invalid UTF-8 in a part's error"))?;
                next_message = until;
                let (start, end) = (TextSize::from(start), TextSize::from(end));
                let error = TextRange::new(start, end);
                if !range.contains_range(error) {
                    return Err(self.wrong("an error of a part outside it"));
                }
                read.push((error, Box::from(message)));
            }
            // alloc: a part's tree, shared as a parsed part's is, once per stored part read
            let part = Part { tree: std::sync::Arc::new(part), errors: read.into() };
            if lazy.parts[index].set(part).is_err() {
                return Err(self.wrong("a part stored twice"));
            }
        }
        if next != rows || next_error != errors || next_message != messages.len() {
            return Err(self.wrong("unused parts, errors or message bytes"));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use std::{sync::Arc, vec, vec::Vec};

    use blaze_bytes::Bytes;
    use blaze_ids::rng::SplitMix64;

    use super::{super::tests as flat, FlatTree, ImageError, HEAD, MAGIC};

    type Columns = (Vec<Vec<u32>>, Vec<Vec<u64>>, Vec<Vec<(u32, u32)>>, Vec<(u32, u16)>, Vec<u128>);

    #[test]
    #[cfg(target_pointer_width = "64")]
    fn oversized_column_is_refused_before_writing() {
        let mut out = vec![1, 2, 3];
        let mut head = [0; HEAD];
        let mut writer = super::Writer { out: &mut out, start: 0, head: &mut head };
        let result = writer.column(super::Column::Nodes, 1usize << 32, |out| out.push(4));
        assert_eq!(result, Err(ImageError { at: 0, what: "tree record exceeds the u32 limit" }));
        assert_eq!(out, [1, 2, 3]);
    }

    /// Every column of `tree`, copied out, with the kept hashes.
    fn columns(tree: &FlatTree) -> Columns {
        let kept = &tree.kept;
        let words = [&tree.words, &tree.ranks, &tree.node_parents, &tree.marks];
        (
            words.into_iter().chain([&kept.elements, &kept.ranks]).map(|it| it.to_vec()).collect(),
            vec![tree.nodes.to_vec(), kept.bits.to_vec()],
            vec![tree.far.to_vec(), tree.big.to_vec()],
            tree.kinds.to_vec(),
            kept.hashes.iter().map(|it| it.value()).collect(),
        )
    }

    /// `tree` written at byte `skew` (0 or 8) of fresh bytes.
    fn stored(tree: &FlatTree, skew: usize) -> (Bytes, usize) {
        let mut out = vec![0u8; skew];
        let at = match tree.write_image(&mut out) {
            Ok(record) => record.start,
            Err(error) => panic!("could not write tree image: {error}"),
        };
        (Bytes::from(Arc::<[u8]>::from(out)), at)
    }

    fn read(tree: &FlatTree, bytes: &Bytes, at: usize) -> Result<FlatTree, ImageError> {
        FlatTree::from_image(bytes, at, tree.source.clone(), flat::expand)
    }

    fn rejection(tree: &FlatTree, bytes: &Bytes, at: usize) -> &'static str {
        let Err(error) = read(tree, bytes, at) else {
            panic!("accepted a malformed tree record at byte {at}");
        };
        error.what
    }

    fn image_word(bytes: &[u8], at: usize) -> u32 {
        let Some(word) = super::u32_at(bytes, at) else {
            panic!("missing image word at byte {at}");
        };
        word
    }

    /// A tree read in place is the tree written: every column, the kept hashes made before it
    /// was written, every element's kind, range and parent, the same text.
    fn check_same(read: &FlatTree, tree: &FlatTree, seed: u64) {
        assert!(read.is_read_in_place(), "seed {seed}");
        flat::same_arrays(read, tree, seed);
        assert_eq!(columns(read), columns(tree), "seed {seed}");
        for at in 0..tree.len() {
            let what = (tree.kind(at), tree.range(at), tree.parent(at), tree.is_token(at));
            assert_eq!((read.kind(at), read.range(at), read.parent(at), read.is_token(at)), what);
        }
        assert!(read.source.ptr_eq(&tree.source), "seed {seed}: over the same source");
    }

    /// Trees of every shape the tests build, big ones past what a word holds included, with
    /// some hashes made: each is read back from its record as written, in place.
    #[test]
    fn a_tree_reads_back_from_its_record_as_written() {
        for seed in 0..504 {
            let shape = match seed >= 500 {
                true => flat::big_shape(seed),
                false => flat::random_shape(seed),
            };
            let tree = flat::build_flat(&shape, true);
            if seed % 2 == 0 {
                let _ = tree.subtree_hash(0);
            }
            for skew in [0, 8] {
                let (bytes, at) = stored(&tree, skew);
                let read = read(&tree, &bytes, at).unwrap_or_else(|it| panic!("seed {seed}: {it}"));
                check_same(&read, &tree, seed);
                assert_eq!(read.subtree_hash(0), tree.subtree_hash(0), "seed {seed}");
                let copy = read.clone();
                assert!(read.is_read_in_place());
                assert!(!copy.is_read_in_place(), "a copy is packed into a block of its own");
                flat::same_arrays(&copy, &tree, seed);
            }
        }
    }

    /// An outline with some parts parsed reads back with those parts parsed, the same trees
    /// and errors, and the rest unparsed until asked for, then parsed as the original's.
    #[test]
    fn an_outline_reads_back_with_the_parts_parsed_so_far() {
        for seed in 0..300 {
            let mut shape = flat::random_shape(seed);
            flat::make_lazy(&mut shape, &mut SplitMix64::new(seed ^ 0x1a2b));
            let tree = flat::build_outline(&shape, flat::expand);
            let lazies: Vec<u32> = tree.lazies().collect();
            if lazies.is_empty() {
                continue;
            }
            let mut rng = SplitMix64::new(seed);
            let parsed: Vec<u32> = lazies.iter().copied().filter(|_| rng.below(2) == 0).collect();
            for &at in &parsed {
                let _ = tree.part(at);
            }
            let (bytes, at) = stored(&tree, 0);
            let read = read(&tree, &bytes, at).unwrap_or_else(|it| panic!("seed {seed}: {it}"));
            check_same(&read, &tree, seed);
            for &at in &lazies {
                assert_eq!(read.is_parsed(at), parsed.contains(&at), "seed {seed}: {at}");
                let (part, original) = (read.part(at), tree.part(at));
                assert_eq!(part.is_read_in_place(), parsed.contains(&at), "seed {seed}: {at}");
                flat::same_arrays(part, original, seed);
                assert!(part.source.ptr_eq(&read.source), "seed {seed}: the part shares it");
                assert_eq!(read.part_errors(at), tree.part_errors(at), "seed {seed}: {at}");
            }
        }
    }

    /// Reading a tree allocates its slots, not a copy of its columns: the stored bytes'
    /// owner (and one `Kept` block, for the kept hashes), and for an outline its lazy nodes and slots,
    /// and per parsed part its tree's two, the part and its errors.
    #[test]
    fn a_tree_reads_in_place() {
        for seed in 500..504 {
            let tree = flat::build_flat(&flat::big_shape(seed), true);
            let (bytes, at) = stored(&tree, 0);
            let (read, used) = blaze_alloc_count::measure(|| read(&tree, &bytes, at));
            let read = match read {
                Ok(tree) => tree,
                Err(error) => panic!("failed to read seed {seed}: {error}"),
            };
            // The stored bytes' owner; the block (for the kept hashes) is `Kept`.
            assert_eq!(used.allocations, 1, "seed {seed}: {} bytes", used.bytes);
            let budget = 64 + read.kept.elements.len() * 16;
            assert!(usize::try_from(used.bytes).is_ok_and(|n| n < budget), "seed {seed}");
        }
    }

    /// A record cut short, of another layout, with a column of another length or past the
    /// record, or at an offset its columns are not aligned at, is refused with what is wrong.
    #[test]
    fn bytes_that_are_not_a_tree_are_refused() {
        let tree = flat::build_flat(&flat::random_shape(7), true);
        let mut out = Vec::new();
        let record = match tree.write_image(&mut out) {
            Ok(record) => record,
            Err(error) => panic!("could not write tree image: {error}"),
        };
        let refused = |bytes: Vec<u8>, at: usize| {
            let bytes = Bytes::from(Arc::<[u8]>::from(bytes));
            rejection(&tree, &bytes, at)
        };
        assert_eq!(refused(out[..HEAD * 4 - 1].to_vec(), 0), "a record past the end of its bytes");
        assert_eq!(refused(out.clone(), usize::MAX), "a record past the end of its bytes");
        let short = refused(out[..record.end - 8].to_vec(), 0);
        assert_eq!(short, "a record's length past the end of its bytes");
        let mut other = out.clone();
        other[..4].copy_from_slice(&(MAGIC + 1).to_le_bytes());
        assert_eq!(refused(other, 0), "not a tree record of this layout");
        let mut more = out.clone();
        more[8..12].copy_from_slice(&(tree.len() + 64).to_le_bytes());
        assert!(refused(more, 0).contains("lengths"));
        let mut past = out.clone();
        let words = 4 * (super::FIXED + 2 * super::Column::Words.index() + 1);
        past[words..words + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        assert_eq!(refused(past, 0), "a column outside its record");
        let mut skewed = vec![0u8; 4];
        skewed.extend_from_slice(&out);
        assert_eq!(refused(skewed, 4), "a column not aligned for its values");
        let whole = Bytes::from(Arc::<[u8]>::from(out));
        assert_eq!(read(&tree, &whole, 0).map(|it| it.len()), Ok(tree.len()));
    }

    #[test]
    fn stored_columns_and_extended_kinds_require_zero_padding() {
        use crate::{FlatTreeBuilder, SyntaxKind};

        let mut builder = FlatTreeBuilder::new();
        builder.start_node(SyntaxKind(u16::MAX));
        builder.finish_node();
        let tree = builder.finish();
        let (bytes, start) = stored(&tree, 8);
        for (column, padding, reason) in [
            (super::Column::Words, 4, "invalid tree column padding"),
            (super::Column::Kinds, 6, "invalid extended kind padding"),
        ] {
            let entry = start + 4 * (super::FIXED + 2 * column.index());
            let offset = super::wide(image_word(&bytes, entry));
            let mut damaged = bytes.to_vec();
            damaged[start + offset + padding] = 1;
            let damaged = Bytes::from(Arc::<[u8]>::from(damaged));
            assert_eq!(rejection(&tree, &damaged, start), reason);
        }
    }

    #[test]
    fn invalid_packed_elements_are_refused_before_traversal() {
        use crate::{FlatTreeBuilder, SyntaxKind};

        let mut builder = FlatTreeBuilder::new();
        builder.start_node(SyntaxKind(1));
        builder.start_node(SyntaxKind(2));
        builder.token(SyntaxKind(3), "é");
        builder.finish_node();
        builder.finish_node();
        let tree = builder.finish();
        let (bytes, start) = stored(&tree, 0);
        let column = |col: super::Column| {
            super::wide(image_word(&bytes, 4 * (super::FIXED + 2 * col.index())))
        };
        let refused = |at: usize, value: u32| {
            let mut out = bytes.to_vec();
            out[at..at + 4].copy_from_slice(&value.to_le_bytes());
            let damaged = Bytes::from(Arc::<[u8]>::from(out));
            rejection(&tree, &damaged, start)
        };
        // The second node points to itself instead of the root.
        assert_eq!(
            refused(column(super::Column::NodeParents) + 4, 1),
            "inconsistent parent or crossing subtrees"
        );
        assert_eq!(
            refused(column(super::Column::Ranks), 1),
            "invalid bit column rank or padding"
        );
        let token = column(super::Column::Words) + 8;
        let split = image_word(&bytes, token) - (1 << super::VALUE);
        assert_eq!(refused(token, split), "leaf ends outside a source character boundary");
    }

    /// A part must have no lazy nodes and must cover exactly its lazy node's text.
    #[test]
    fn a_part_that_is_not_its_lazy_node_is_refused() {
        for seed in 0..200 {
            let mut shape = flat::random_shape(seed);
            flat::make_lazy(&mut shape, &mut SplitMix64::new(seed ^ 0x1a2b));
            let tree = flat::build_outline(&shape, flat::expand);
            let Some(at) = tree.lazies().next() else { continue };
            let _ = tree.part(at);
            let (bytes, start) = stored(&tree, 0);
            let mut out = bytes.to_vec();
            let word = |out: &[u8], at: usize| super::wide(image_word(out, at));
            let rows = word(&out, 4 * (super::FIXED + 2 * super::Column::Parts.index()));
            let tree_at = word(&out, rows + 4);
            let mut nested = out.clone();
            nested[tree_at + 12..tree_at + 16].copy_from_slice(&1u32.to_le_bytes());
            let nested = Bytes::from(Arc::<[u8]>::from(nested));
            assert_eq!(
                rejection(&tree, &nested, start),
                "a parsed part cannot have lazy nodes"
            );
            // The part's root's first mark: its start, moved one byte on.
            let marks = tree_at + 4 * (super::FIXED + 2 * super::Column::Marks.index());
            let marks = tree_at + word(&out, marks);
            let mark = image_word(&out, marks);
            out[marks..marks + 4].copy_from_slice(&(mark + 1).to_le_bytes());
            let bytes = Bytes::from(Arc::<[u8]>::from(out));
            let what = rejection(&tree, &bytes, start);
            assert_eq!(what, "a part that is not its lazy node over its text", "seed {seed}");
            return;
        }
        panic!("a seed with a lazy node");
    }
}
