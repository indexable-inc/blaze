//! Zero-copy Git binary `commit-graph` (`CGPH` v1) parser.
//!
//! Reads `.git/objects/info/commit-graph` (and split `commit-graph-chain` layers) directly from
//! borrowed/mapped bytes with zero heap allocation per commit. Provides O(log N) lookup by OID
//! via the 256-entry fanout table (`OIDF` + `OIDL`), returning root tree OID, parent indices/OIDs
//! (`CDAT` + `EDGE`), and topological generation numbers (`generation >= 1`) so ahead/behind
//! divergence walks avoid decompressing a single commit object from packfiles.

#![blaze::sans_io]

use blaze_git_fetch::Oid;
use blaze_own::{Alloc, cap::Vec};

use crate::{
    ErrorKind, GitError, GitFile,
    guarded::{Guarded, Scratch, guard},
};

const PARENT_NONE: u32 = 0x7000_0000;
const EDGE_MASK: u32 = 0x8000_0000;
pub(crate) const MAX_GRAPH_BYTES: usize = 512 << 20;
const MAX_LAYERS: usize = 256; // One tip plus a u8 count of base layers.
pub(crate) const MAX_PARENTS: usize = 65_536;

/// One parsed `CGPH` v1 commit-graph layer, zero-copy over its mapped bytes.
#[derive(Clone, Copy)]
pub struct CommitGraphLayer<'b> {
    bytes: &'b [u8],
    layout: LayerLayout,
}

#[derive(Clone, Copy)]
struct LayerLayout {
    oidf_off: usize,
    oidl_off: usize,
    cdat_off: usize,
    edge_off: Option<(usize, usize)>,
    base_hashes: (usize, usize),
    needs_cycle_walk: bool,
    count: u32,
    /// Cumulative commit count of base layers beneath this layer in a split chain.
    base_offset: u32,
}

/// Information for one commit stored in the commit-graph.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct GraphCommit {
    pub graph_pos: u32,
    pub tree: Oid,
    /// Topological generation number (`0` = not computed in file; `>= 1` valid).
    pub generation: u32,
    pub commit_time: u64,
    parent1: u32,
    parent2: u32,
}

#[inline]
fn field<const N: usize>(bytes: &[u8], at: usize) -> Result<[u8; N], GitError> {
    bytes.get(at..).and_then(crate::read_array).ok_or_else(|| err(at, ErrorKind::Malformed))
}

#[inline]
fn be32(bytes: &[u8], at: usize) -> Result<u32, GitError> {
    field(bytes, at).map(u32::from_be_bytes)
}

#[inline]
fn be64(bytes: &[u8], at: usize) -> Result<u64, GitError> {
    field(bytes, at).map(u64::from_be_bytes)
}

#[inline]
fn err(at: usize, kind: ErrorKind) -> GitError {
    GitError { file: GitFile::CommitGraph, at: crate::offset(at), kind }
}

impl<'b> CommitGraphLayer<'b> {
    /// Parse a single `CGPH` v1 file. `base_offset` is 0 for a monolithic graph or the sum of
    /// counts of lower layers in a split chain.
    pub fn parse(bytes: &'b [u8], base_offset: u32) -> Result<CommitGraphLayer<'b>, GitError> {
        if bytes.len() > MAX_GRAPH_BYTES {
            return Err(err(0, ErrorKind::BudgetExceeded));
        }
        // 8-byte header + at least 1 sentinel chunk entry (12B) + 20-byte trailer.
        if bytes.len() < 8 + 12 + 20 || !bytes.starts_with(b"CGPH") {
            return Err(err(0, ErrorKind::Malformed));
        }
        let [version, hash_version, chunks, bases] = field::<4>(bytes, 4)?;
        if version != 1 {
            return Err(err(4, ErrorKind::UnsupportedVersion(u32::from(version))));
        }
        if hash_version != 1 {
            return Err(err(5, ErrorKind::UnsupportedVersion(u32::from(hash_version))));
        }
        let num_chunks = usize::from(chunks);
        let table_end = 8 + (num_chunks + 1) * 12;
        if table_end + 20 > bytes.len() {
            return Err(err(8, ErrorKind::Malformed));
        }
        let end = bytes.len() - 20;
        let sentinel = table_end - 12;
        if be32(bytes, sentinel)? != 0 || be64(bytes, sentinel + 4)? != crate::offset(end)
            || be64(bytes, 12)? != crate::offset(table_end)
        {
            return Err(err(sentinel, ErrorKind::Malformed));
        }
        let body = bytes.get(..end).ok_or_else(|| err(end, ErrorKind::Malformed))?;
        if blaze_sha1::digest(body) != field::<20>(bytes, end)? {
            return Err(err(end, ErrorKind::ChecksumMismatch));
        }

        let mut oidf: Option<(usize, usize)> = None;
        let mut oidl: Option<(usize, usize)> = None;
        let mut cdat: Option<(usize, usize)> = None;
        let mut edge: Option<(usize, usize)> = None;
        let mut base_hashes = (0, 0);
        let mut ids = [0u32; 255];

        let ids = ids.get_mut(..num_chunks).ok_or_else(|| err(6, ErrorKind::Malformed))?;
        for (i, slot) in ids.iter_mut().enumerate() {
            let entry = 8 + i * 12;
            let id = field::<4>(bytes, entry)?;
            *slot = u32::from_be_bytes(id);
            let start = be64(bytes, entry + 4)?;
            let next = be64(bytes, entry + 16)?;
            if *slot == 0 || start > next || next > crate::offset(end) {
                return Err(err(entry, ErrorKind::Malformed));
            }
            // Both offsets are now bounded by the borrowed slice, even on 32-bit hosts.
            let off = crate::narrow::<_, usize>(start, err(entry, ErrorKind::Malformed))?;
            let len = crate::narrow::<_, usize>(next - start, err(entry, ErrorKind::Malformed))?;
            match &id {
                b"OIDF" => oidf = Some((off, len)),
                b"OIDL" => oidl = Some((off, len)),
                b"CDAT" => cdat = Some((off, len)),
                b"EDGE" => edge = Some((off, len)),
                b"BASE" => base_hashes = (off, len),
                _ => {}
            }
        }
        ids.sort_unstable();
        if ids.windows(2).any(|pair| pair.first() == pair.last())
            || base_hashes.1 != usize::from(bases) * 20
        {
            return Err(err(7, ErrorKind::Malformed));
        }

        let (oidf_off, oidf_len) = oidf.ok_or_else(|| err(8, ErrorKind::Malformed))?;
        let (oidl_off, oidl_len) = oidl.ok_or_else(|| err(8, ErrorKind::Malformed))?;
        let (cdat_off, cdat_len) = cdat.ok_or_else(|| err(8, ErrorKind::Malformed))?;

        if oidf_len != 256 * 4 {
            return Err(err(oidf_off, ErrorKind::Malformed));
        }
        let mut last = 0u32;
        for b in 0..256usize {
            let c = be32(bytes, oidf_off + b * 4)?;
            if c < last {
                return Err(err(oidf_off + b * 4, ErrorKind::Malformed));
            }
            last = c;
        }
        let count = last;
        if u64::from(count) * 20 != crate::offset(oidl_len) || u64::from(count) * 36 != crate::offset(cdat_len)
            || base_offset > PARENT_NONE || count > PARENT_NONE - base_offset
        {
            return Err(err(cdat_off, ErrorKind::Malformed));
        }
        let (edge_start, edge_len) = edge.unwrap_or((end, 0));
        let mut edge_cursor = 0usize;
        let mut needs_cycle_walk = false;
        for local in 0..count {
            let oid = oidl_off + crate::index32(local) * 20;
            let [prefix] = field::<1>(bytes, oid)?;
            let bucket = oidf_off + usize::from(prefix) * 4;
            if local >= be32(bytes, bucket)?
                || (bucket > oidf_off && local < be32(bytes, bucket - 4)?)
                || (local > 0 && field::<20>(bytes, oid - 20)? >= field::<20>(bytes, oid)?)
            {
                return Err(err(oid, ErrorKind::Malformed));
            }

            let row = cdat_off + crate::index32(local) * 36;
            let first = be32(bytes, row + 20)?;
            let second = be32(bytes, row + 24)?;
            let generation = be32(bytes, row + 28)? >> 2;
            if first != PARENT_NONE && (generation == 0 || generation == 0x3fff_ffff) {
                needs_cycle_walk = true;
            }
            let valid_parent = |pos: u32| -> Result<bool, GitError> {
                if pos >= base_offset + count || pos == base_offset + local {
                    return Ok(false);
                }
                if pos < base_offset || generation == 0 || generation == 0x3fff_ffff {
                    return Ok(true);
                }
                let parent = cdat_off + crate::index32(pos - base_offset) * 36;
                Ok((be32(bytes, parent + 28)? >> 2) < generation)
            };
            if first == PARENT_NONE {
                if second != PARENT_NONE {
                    return Err(err(row + 24, ErrorKind::Malformed));
                }
            } else if !valid_parent(first)? {
                return Err(err(row + 20, ErrorKind::Malformed));
            } else if second & EDGE_MASK != 0 {
                // EDGE lists follow CDAT order. Consume each once, including its final word.
                if crate::index32(second & !EDGE_MASK) != edge_cursor / 4 {
                    return Err(err(row + 24, ErrorKind::Malformed));
                }
                let list_start = edge_cursor;
                loop {
                    // The first parent lives in CDAT, all others in EDGE.
                    if edge_cursor - list_start >= (MAX_PARENTS - 1) * 4 {
                        return Err(err(edge_start + edge_cursor, ErrorKind::BudgetExceeded));
                    }
                    if edge_len - edge_cursor < 4 {
                        return Err(err(edge_start + edge_cursor, ErrorKind::Malformed));
                    }
                    let raw = be32(bytes, edge_start + edge_cursor)?;
                    if !valid_parent(raw & !EDGE_MASK)? {
                        return Err(err(edge_start + edge_cursor, ErrorKind::Malformed));
                    }
                    edge_cursor += 4;
                    if raw & EDGE_MASK != 0 {
                        break;
                    }
                }
                if edge_cursor - list_start < 8 {
                    return Err(err(edge_start + list_start, ErrorKind::Malformed));
                }
            } else if second != PARENT_NONE && !valid_parent(second)? {
                return Err(err(row + 24, ErrorKind::Malformed));
            }
        }
        if edge_cursor != edge_len {
            return Err(err(edge_start + edge_cursor, ErrorKind::Malformed));
        }

        Ok(CommitGraphLayer {
            bytes,
            layout: LayerLayout {
                oidf_off, oidl_off, cdat_off, edge_off: edge, base_hashes,
                needs_cycle_walk, count, base_offset,
            },
        })
    }

    // Strictly decreasing generations already prove acyclicity in the common case.
    // For unknown or saturated generations, peel tips until every local edge is gone.
    // Base layers cannot point back into this layer.
    fn validate_ancestry(&self) -> Result<(), GitError> using alloc: Alloc<'_> {
        if !self.layout.needs_cycle_walk {
            return Ok(());
        }
        // The validated CDAT and OIDL chunks require 56 bytes per commit.
        let mut children = Scratch::with_capacity(crate::index32(self.layout.count).min(self.bytes.len() / 56));
        let malformed = || err(self.layout.cdat_off, ErrorKind::Malformed);
        for _ in 0..self.layout.count {
            children.push(0usize);
        }
        let mut status = Ok(());
        for local in 0..self.layout.count {
            self.visit_parents(&self.read_commit(local)?, |pos| {
                if pos >= self.layout.base_offset {
                    if let Some(count) = children.get_mut(crate::index32(pos - self.layout.base_offset)) {
                        *count += 1;
                    } else {
                        status = Err(malformed());
                    }
                }
            });
        }
        status?;
        let mut tips = Scratch::new();
        for local in 0..self.layout.count {
            if *children.get(crate::index32(local)).ok_or_else(malformed)? == 0 {
                tips.push(local);
            }
        }
        let mut remaining = self.layout.count;
        while let Some(local) = tips.pop() {
            remaining = remaining.checked_sub(1).ok_or_else(malformed)?;
            let mut status = Ok(());
            self.visit_parents(&self.read_commit(local)?, |pos| {
                if pos >= self.layout.base_offset {
                    let parent = pos - self.layout.base_offset;
                    let Some(count) = children.get_mut(crate::index32(parent)).filter(|c| **c != 0) else {
                        status = Err(malformed());
                        return;
                    };
                    *count -= 1;
                    if *count == 0 {
                        tips.push_in(parent);
                    }
                }
            });
            status?;
        }
        if remaining != 0 {
            return Err(err(self.layout.cdat_off, ErrorKind::Malformed));
        }
        Ok(())
    }

    #[inline]
    pub fn len(&self) -> u32 {
        self.layout.count
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.layout.count == 0
    }

    /// Returns the zero OID for a position outside this layer.
    #[inline]
    pub fn oid_at_local(&self, local_idx: u32) -> Oid {
        if local_idx >= self.layout.count {
            return crate::storage::ZERO_OID;
        }
        // parse validated exactly count * 20 bytes in OIDL.
        let start = self.layout.oidl_off + crate::index32(local_idx) * 20;
        field(self.bytes, start).map(Oid).unwrap_or(crate::storage::ZERO_OID)
    }

    /// Binary search for `oid` within this layer via `OIDF` + `OIDL`.
    pub fn find_local(&self, oid: &Oid) -> Option<u32> {
        let first = usize::from(*oid.0.first()?);
        let bucket = self.layout.oidf_off + first * 4;
        let mut lo = if first == 0 { 0 } else {
            let Ok(value) = be32(self.bytes, bucket - 4) else { return None };
            value
        };
        let Ok(mut hi) = be32(self.bytes, bucket) else { return None };
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let start = self.layout.oidl_off + crate::index32(mid) * 20;
            match self.bytes.get(start..start + 20)?.cmp(oid.0.as_slice()) {
                core::cmp::Ordering::Less => lo = mid + 1,
                core::cmp::Ordering::Greater => hi = mid,
                core::cmp::Ordering::Equal => return Some(mid),
            }
        }
        None
    }

    /// Read commit metadata at `local_idx`. Out-of-layer positions return a
    /// parentless sentinel with `graph_pos == u32::MAX`, outside the graph domain.
    pub fn commit_at_local(&self, local_idx: u32) -> GraphCommit {
        self.read_commit(local_idx).unwrap_or(GraphCommit {
            graph_pos: u32::MAX,
            tree: crate::storage::ZERO_OID,
            generation: 0,
            commit_time: 0,
            parent1: PARENT_NONE,
            parent2: PARENT_NONE,
        })
    }

    fn read_commit(&self, local_idx: u32) -> Result<GraphCommit, GitError> {
        if local_idx >= self.layout.count {
            return Err(err(self.layout.cdat_off, ErrorKind::Malformed));
        }
        // parse validated exactly count * 36 bytes in CDAT.
        let base = self.layout.cdat_off + crate::index32(local_idx) * 36;
        let tree = Oid(field(self.bytes, base)?);
        let parent1 = be32(self.bytes, base + 20)?;
        let parent2 = be32(self.bytes, base + 24)?;
        let gen_date = be64(self.bytes, base + 28)?;
        let generation = crate::narrow::<_, u32>(gen_date >> 34, err(base + 28, ErrorKind::Malformed))?;
        let commit_time = gen_date & 0x0000_0003_ffff_ffff;
        Ok(GraphCommit {
            graph_pos: self.layout.base_offset + local_idx,
            tree,
            generation,
            commit_time,
            parent1,
            parent2,
        })
    }

    /// Visit global parent positions in graph order, including octopus edges.
    pub fn visit_parents(&self, commit: &GraphCommit, mut visit: impl FnMut(u32)) {
        if commit.parent1 == PARENT_NONE {
            return;
        }
        visit(commit.parent1);
        if commit.parent2 == PARENT_NONE {
            return;
        }
        if commit.parent2 & EDGE_MASK == 0 {
            visit(commit.parent2);
        } else if let Some((edge_off, edge_len)) = self.layout.edge_off {
            let mut idx = crate::index32(commit.parent2 & !EDGE_MASK);
            let max_entries = edge_len / 4;
            while idx < max_entries {
                let Ok(raw) = be32(self.bytes, edge_off + idx * 4) else { return };
                let is_last = raw & EDGE_MASK != 0;
                visit(raw & !EDGE_MASK);
                if is_last {
                    break;
                }
                idx += 1;
            }
        }
    }
}

/// Keep each validated layout and its immutable backing together across status replies.
pub(crate) struct OwnedCommitGraph<'a> {
    raw: Scratch<'a, Scratch<'a, u8>>,
    layouts: Scratch<'a, LayerLayout>,
    total: u32,
}

impl<'a> OwnedCommitGraph<'a> {
    pub(crate) fn parse(raw: Scratch<'a, Scratch<'a, u8>>) -> Result<Self, GitError>
    using alloc: Alloc<'a> {
        if raw.len() > MAX_LAYERS {
            return Err(err(7, ErrorKind::Malformed));
        }
        let mut layouts = Scratch::with_capacity(raw.len());
        let total = {
            let mut slices = Scratch::with_capacity(raw.len());
            for bytes in raw.iter() {
                slices.push(bytes.as_slice());
            }
            let graph = CommitGraph::from_layers(&slices, alloc)?;
            for layer in graph.layers.0.iter() {
                layouts.push(layer.layout);
            }
            graph.total
        };
        Ok(Self { raw, layouts, total })
    }

    pub(crate) fn view(&self) -> CommitGraph<'_, 'a> {
        let alloc = self.raw.alloc();
        with alloc = alloc {
            let mut layers = guard(Vec::with_capacity(self.raw.len()), alloc);
            for (bytes, &layout) in self.raw.iter().zip(self.layouts.iter()) {
                layers.0.push(CommitGraphLayer { bytes: bytes.as_slice(), layout });
            }
            CommitGraph { layers, total: self.total }
        }
    }
}

/// A monolithic or split commit-graph chain.
pub struct CommitGraph<'b, 'a> {
    layers: Guarded<'a, Vec<CommitGraphLayer<'b>>>,
    total: u32,
}

impl<'b, 'a> CommitGraph<'b, 'a> {
    /// Build from one or more ordered layers (oldest base layer first, newest tip layer last).
    pub fn from_layers(raw_layers: &[&'b [u8]], alloc: Alloc<'a>) -> Result<CommitGraph<'b, 'a>, GitError> {
        with alloc = alloc {
            if raw_layers.len() > MAX_LAYERS {
                return Err(err(7, ErrorKind::Malformed));
            }
            let mut layers = guard(Vec::<CommitGraphLayer<'b>>::with_capacity(raw_layers.len()), alloc);
            let mut total = 0u32;
            let mut remaining = MAX_GRAPH_BYTES;
            for (i, &raw) in raw_layers.iter().enumerate() {
                remaining = remaining.checked_sub(raw.len()).ok_or_else(|| err(0, ErrorKind::BudgetExceeded))?;
                let layer = CommitGraphLayer::parse(raw, total)?;
                let (start, len) = layer.layout.base_hashes;
                if len != i * 20 {
                    return Err(err(7, ErrorKind::Malformed));
                }
                let hashes = raw.get(start..start + len).ok_or_else(|| err(start, ErrorKind::Malformed))?;
                for (hash, base) in hashes.chunks_exact(20).zip(raw_layers.iter()) {
                    if !base.ends_with(hash) {
                        return Err(err(7, ErrorKind::ChecksumMismatch));
                    }
                }
                if i != 0 {
                    for local in 0..layer.len() {
                        let oid = layer.oid_at_local(local);
                        if layers.0.iter().any(|base| base.find_local(&oid).is_some()) {
                            return Err(err(layer.layout.oidl_off + crate::index32(local) * 20, ErrorKind::Malformed));
                        }
                    }
                }
                layer.validate_ancestry()?;
                total = total
                    .checked_add(layer.len())
                    .ok_or_else(|| err(0, ErrorKind::Malformed))?;
                layers.0.push(layer);
            }
            Ok(CommitGraph { layers, total })
        }
    }

    #[inline]
    pub fn total_commits(&self) -> u32 {
        self.total
    }

    /// Look up `oid` across layers (newest layer first, where recent commits live).
    pub fn lookup(&self, oid: &Oid) -> Option<GraphCommit> {
        for layer in self.layers.0.iter().rev() {
            if let Some(local) = layer.find_local(oid) {
                return Some(layer.commit_at_local(local));
            }
        }
        None
    }

    /// Fetch commit by global graph position.
    pub fn get(&self, graph_pos: u32) -> Option<(usize, GraphCommit)> {
        let (idx, layer, local) = self.locate(graph_pos)?;
        Some((idx, layer.commit_at_local(local)))
    }

    /// Fetch OID by global graph position.
    pub fn oid_of(&self, graph_pos: u32) -> Option<Oid> {
        let (_, layer, local) = self.locate(graph_pos)?;
        Some(layer.oid_at_local(local))
    }

    pub(crate) fn locate(&self, graph_pos: u32) -> Option<(usize, &CommitGraphLayer<'b>, u32)> {
        if graph_pos >= self.total {
            return None;
        }
        for (idx, layer) in self.layers.0.iter().enumerate() {
            if graph_pos >= layer.layout.base_offset && graph_pos < layer.layout.base_offset + layer.len() {
                return Some((idx, layer, graph_pos - layer.layout.base_offset));
            }
        }
        None
    }

    /// Append parent global graph positions for commit at `(layer_idx, commit)` into `out`.
    pub fn parents_into(&self, layer_idx: usize, commit: &GraphCommit, out: &mut Vec<u32>)
        -> Result<(), GitError> using alloc: Alloc<'_>
    {
        let layer = self.layers.0.get(layer_idx).ok_or_else(|| err(layer_idx, ErrorKind::Malformed))?;
        let start = out.len();
        let mut result = Ok(());
        layer.visit_parents(commit, |pos| {
            if result.is_ok() {
                result = with alloc = alloc { out.try_push(pos) }
                    .map_err(|failure| GitError::allocation(GitFile::CommitGraph, out.len(), failure.why));
            }
        });
        if result.is_err() {
            out.truncate(start);
        }
        result
    }
}

/// Parse `.git/objects/info/commit-graphs/commit-graph-chain` into ordered layer hashes.
pub fn parse_graph_chain<'a>(bytes: &[u8]) -> Result<Guarded<'a, Vec<Oid>>, GitError>
    using alloc: Alloc<'a>
{
    if bytes.is_empty() || bytes.len() > MAX_LAYERS * 42 {
        return Err(err(0, ErrorKind::Malformed));
    }
    let mut out = guard(Vec::<Oid>::new(), alloc);
    let text = core::str::from_utf8(bytes).map_err(|e| err(e.valid_up_to(), ErrorKind::Malformed))?;
    for line in text.lines() {
        if line.len() != 40 || out.0.len() >= MAX_LAYERS {
            return Err(err(0, ErrorKind::Malformed));
        }
        let oid = Oid::parse_hex(line.as_bytes()).ok_or_else(|| err(0, ErrorKind::Malformed))?;
        if out.0.contains(&oid) {
            return Err(err(0, ErrorKind::Malformed));
        }
        out.0.push(oid);
    }
    Ok(out)
}
