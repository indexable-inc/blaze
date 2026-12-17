//! The index: shards of sorted fixed-width entries under a signed root.
//!
//! An entry, 128 bytes: key 32, value digest 32 ([`crate::segment::value_digest`]), segment
//! digest 32, segment length u64, segment index offset u64, record offset u64, record length
//! u32, segment record count u32. It tells a reader the segment to fetch, and a pusher the
//! value to compare.
//!
//! A shard object: a head, then blocks. The head is 32 bytes (`BLRS`, format u32, namespace
//! u64, entries u32, blocks u32, generation u64) and then per block its first key (32) and
//! digest (32). Each block is 256 entries (32 KiB), the last one shorter. A shard's digest is
//! that of its head. The head holds every block's digest, so one digest commits the whole shard,
//! and one block can be fetched by range and checked alone.
//!
//! A root: an 80-byte header (`BLRR`, format u32, namespace u64, generation u64, key list
//! serial u64, issued u64, runs u32, zero u32, previous root's digest 32), then per run 16
//! bytes (generation u64, shards u32, zero u32) and that run's shard references of 72 bytes
//! (first key 32, digest 32, entries u32, zero u32), newest run first. Last come the signer's
//! key (32) and signature (64). Within a run, shards are disjoint and sorted: shard i holds
//! the keys from its first key up to the next shard's.
//!
//! Everything owned is in the allocator `'a` its caller names; every check is noted in the
//! caller's [`Ledger`].

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use blaze_cas::plain::Namespace;
use blaze_ids::ContentId;
use blaze_own::{Alloc, BTreeMap, DropWith, LinearGuard, Vec, cap, replace_linear};

use crate::{
    segment::{SegmentId, SegmentRef},
    trust::{About, Check, Ledger, PublicKey, Refusal, Why, verify_sig},
    wire::{Bounded, id_at, key_at, sig_at, u32_at, u64_at},
};
#[cfg(feature = "sign")]
use crate::trust::Signer;

pub const ENTRY: usize = 128;
pub const BLOCK_ENTRIES: usize = 256;
pub const BLOCK: usize = ENTRY * BLOCK_ENTRIES;
pub const BLOCKS_MOST: usize = 256;
/// The most entries a shard holds: 65,536 (8 MiB of blocks).
pub const SHARD_MOST: usize = BLOCK_ENTRIES * BLOCKS_MOST;
const HEAD: usize = 32;
const HEAD_BLOCK: usize = 64;
/// The most runs a root may hold.
pub const RUNS_MOST: usize = 64;
/// The most shards a run may hold: 1,820 shards of up to [`SHARD_MOST`] entries, 119 million
/// keys a run.
pub const SHARDS_MOST: usize = 1820;
/// The most bytes a root may be: what [`RUNS_MOST`] runs of [`SHARDS_MOST`] shards encode to
/// (8,387,760 bytes, under 8 MiB), so every root that can be built can be read.
pub const ROOT_MOST: u64 = crate::wide(80 + RUNS_MOST * (16 + SHARDS_MOST * 72) + 96);
/// Runs kept before the newest two are merged whatever their sizes.
pub const RUNS_KEPT: usize = 8;

const SHARD_DOMAIN: &str = "blaze-remote shard head 1";
const BLOCK_DOMAIN: &str = "blaze-remote shard block 1";
const ROOT_DOMAIN: &str = "blaze-remote root 1";

/// One index entry: a record's key, its value's digest, the segment holding it and where in
/// that segment its payload is. Made only by [`Entry::new`], which checks the payload lies
/// inside the segment's payloads, so every entry that exists encodes to one a reader takes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Entry {
    pub key: [u8; 32],
    pub value: ContentId,
    segment: SegmentRef,
    at: u64,
    len: u32,
}

impl Entry {
    /// The entry, or [`Why::OutsideSegment`] when `at..at + len` is not inside `segment`'s
    /// payloads (from its header to its index).
    pub fn new(key: [u8; 32], value: ContentId, segment: SegmentRef, at: u64, len: u32) -> Result<Entry, Why> {
        let fits = at >= crate::wide(blaze_cas::plain::HEADER) && at.checked_add(u64::from(len)).is_some_and(|end| end <= segment.index_at());
        if !fits {
            return Err(Why::OutsideSegment);
        }
        Ok(Entry { key, value, segment, at, len })
    }

    pub fn segment(&self) -> &SegmentRef {
        &self.segment
    }

    /// Where its payload starts in its segment.
    pub fn at(&self) -> u64 {
        self.at
    }

    /// Its payload's length.
    pub fn payload_len(&self) -> u32 {
        self.len
    }

    fn encode(&self, out: &mut cap::Vec<u8>) using alloc: Alloc<'_> {
        out.extend_from_slice(&self.key);
        out.extend_from_slice(&self.value.0);
        out.extend_from_slice(&self.segment.digest().0.0);
        out.extend_from_slice(&self.segment.size().to_le_bytes());
        out.extend_from_slice(&self.segment.index_at().to_le_bytes());
        out.extend_from_slice(&self.at.to_le_bytes());
        out.extend_from_slice(&self.len.to_le_bytes());
        out.extend_from_slice(&self.segment.count().to_le_bytes());
    }

    fn decode(bytes: &[u8]) -> Result<Entry, Why> {
        let truncated = || Why::Malformed("truncated shard entry");
        let segment = SegmentRef::new(
            SegmentId(id_at(bytes, 64).ok_or_else(truncated)?),
            u64_at(bytes, 96).ok_or_else(truncated)?,
            u64_at(bytes, 104).ok_or_else(truncated)?,
            u32_at(bytes, 124).ok_or_else(truncated)?,
        ).map_err(Why::Wire)?;
        Entry::new(
            key_at(bytes, 0).ok_or_else(truncated)?,
            id_at(bytes, 32).ok_or_else(truncated)?,
            segment,
            u64_at(bytes, 112).ok_or_else(truncated)?,
            u32_at(bytes, 120).ok_or_else(truncated)?,
        )
    }
}

/// A shard's head length for `count` entries.
pub fn head_len(count: u32) -> usize {
    HEAD + blocks_of(crate::index(count)) * HEAD_BLOCK
}

fn blocks_of(count: usize) -> usize {
    count / BLOCK_ENTRIES + usize::from(count % BLOCK_ENTRIES != 0)
}

/// A shard's whole length for `count` entries.
pub fn shard_len(count: u32) -> usize {
    let entries = crate::index(count);
    head_len(count).saturating_add(entries.saturating_mul(ENTRY))
}

/// A shard of `entries` (sorted, distinct, 1 to [`SHARD_MOST`]): its digest and its bytes, in
/// `alloc`. Release the bytes with `drop_with(alloc)`.
pub fn encode(namespace: Namespace, generation: u64, entries: &[Entry], alloc: Alloc<'_>) -> Result<(ContentId, cap::Vec<u8>), Why> {
    if entries.is_empty() || entries.len() > SHARD_MOST {
        return Err(Why::Malformed("a shard of no entries or too many"));
    }
    if entries.windows(2).any(|pair| matches!(pair, [a, b] if a.key >= b.key)) {
        return Err(Why::Malformed("shard keys are not strictly sorted"));
    }
    let blocks = blocks_of(entries.len());
    let Ok(entry_count) = u32::try_from(entries.len()) else {
        return Err(Why::TooMany { count: crate::wide(entries.len()), most: u64::from(u32::MAX) });
    };
    let Ok(block_count) = u32::try_from(blocks) else {
        return Err(Why::TooMany { count: crate::wide(blocks), most: u64::from(u32::MAX) });
    };
    let head_len = HEAD + blocks * HEAD_BLOCK;
    let mut out = LinearGuard::new(cap::Vec::<u8>::new(), |v| v.drop_with(alloc));
    with alloc = alloc {
        out.try_reserve_exact(head_len + entries.len() * ENTRY).map_err(Why::Allocation)?;
        out.extend_from_slice(b"BLRS");
        out.extend_from_slice(&1u32.to_le_bytes());
        out.extend_from_slice(&namespace.0.to_le_bytes());
        out.extend_from_slice(&entry_count.to_le_bytes());
        out.extend_from_slice(&block_count.to_le_bytes());
        out.extend_from_slice(&generation.to_le_bytes());
        out.resize(head_len, 0);
        for entry in entries {
            entry.encode(&mut out);
        }
    }
    if out.len() < head_len {
        return Err(Why::Malformed("truncated shard during encoding"));
    }
    let (head, body) = out.as_mut_slice().split_at_mut(head_len);
    let directory = head.get_mut(HEAD..).ok_or(Why::Malformed("truncated shard header"))?;
    for ((slot, first), block) in directory.chunks_exact_mut(HEAD_BLOCK).zip(entries.iter().step_by(BLOCK_ENTRIES)).zip(body.chunks(BLOCK)) {
        // chunks_exact_mut yields a full 64-byte directory row.
        let (key, digest) = slot.split_at_mut(32);
        key.copy_from_slice(&first.key);
        digest.copy_from_slice(&ContentId::of(BLOCK_DOMAIN, block).0);
    }
    let digest = ContentId::of(SHARD_DOMAIN, head);
    Ok((digest, LinearGuard::dismiss(out)))
}

/// A shard's head, checked against the digest the root names.
#[derive(Debug)]
pub struct Head<'a> {
    pub count: u32,
    alloc: Alloc<'a>,
    blocks: cap::Vec<([u8; 32], ContentId)>,
}

impl Drop for Head<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.blocks, cap::Vec::new()).drop_with(self.alloc);
    }
}

impl<'a> Head<'a> {
    /// Per block: its first key and its digest.
    pub fn blocks(&self) -> &[([u8; 32], ContentId)] {
        self.blocks.as_slice()
    }

    pub fn decode(object: &str, bytes: &[u8], shard: &ShardRef, namespace: Namespace, alloc: Alloc<'a>, ledger: &Ledger<'_>) -> Result<Head<'a>, Refusal> {
        Self::decode_for(object, bytes, shard, namespace, None, alloc, ledger).map(|(head, _)| head)
    }

    pub(crate) fn decode_for(
        object: &str,
        bytes: &[u8],
        shard: &ShardRef,
        namespace: Namespace,
        expected_generation: Option<u64>,
        alloc: Alloc<'a>,
        ledger: &Ledger<'_>,
    ) -> Result<(Head<'a>, u64), Refusal> {
        let refuse = |why| Refusal::new(object, None, why);
        let truncated = || refuse(Why::Malformed("truncated shard head"));
        let n = blocks_of(shard.validate().map_err(refuse)?);
        let want = head_len(shard.count);
        if bytes.len() != want {
            return Err(refuse(Why::Length { len: crate::wide(bytes.len()), wanted: crate::wide(want) }));
        }
        ledger.note(Check::Digest, shard.digest.0);
        if ContentId::of(SHARD_DOMAIN, bytes) != shard.digest {
            return Err(refuse(Why::Digest));
        }
        if !bytes.starts_with(b"BLRS")
            || u32_at(bytes, 4).ok_or_else(truncated)? != 1
            || u32_at(bytes, 16).ok_or_else(truncated)? != shard.count
            || crate::index(u32_at(bytes, 20).ok_or_else(truncated)?) != n
        {
            return Err(refuse(Why::Malformed("a shard head that does not say what its root says")));
        }
        let found = u64_at(bytes, 8).ok_or_else(truncated)?;
        if found != namespace.0 && !crate::planted(crate::Plant::SkipNamespace) {
            return Err(refuse(Why::Namespace { found, wanted: namespace.0 }));
        }
        let generation = u64_at(bytes, 24).ok_or_else(truncated)?;
        if expected_generation.is_some_and(|expected| expected != generation) {
            return Err(refuse(Why::Malformed("shard generation differs from its run")));
        }
        let mut blocks = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(alloc));
        with alloc = alloc {
            blocks.try_reserve_exact(n).map_err(|error| refuse(Why::Allocation(error)))?;
        }
        for i in 0..n {
            let at = HEAD + i * HEAD_BLOCK;
            let block = (key_at(bytes, at).ok_or_else(truncated)?, id_at(bytes, at + 32).ok_or_else(truncated)?);
            with alloc = alloc { blocks.push(block); }
        }
        if blocks.first().map(|block| block.0) != Some(shard.first) || blocks.windows(2).any(|pair| matches!(pair, [a, b] if a.0 >= b.0)) {
            return Err(refuse(Why::Malformed("shard block keys disagree with the root or are not strictly sorted")));
        }
        Ok((Head { count: shard.count, alloc, blocks: LinearGuard::dismiss(blocks) }, generation))
    }

    /// Entries in block `i`, zero past the end.
    pub fn block_entries(&self, i: usize) -> usize {
        let count = crate::index(self.count);
        count.saturating_sub(i.saturating_mul(BLOCK_ENTRIES)).min(BLOCK_ENTRIES)
    }

    /// The block that would hold `key`, if any.
    pub fn block_of(&self, key: &[u8; 32]) -> Option<usize> {
        self.blocks.partition_point(|(first, _)| first <= key).checked_sub(1)
    }

    /// The byte range of block `i`, or an empty range at the end of the shard.
    pub fn block_range(&self, i: usize) -> (u64, u64) {
        let entries = self.block_entries(i);
        let before = if entries == 0 { u64::from(self.count) } else { crate::wide(i * BLOCK_ENTRIES) };
        (crate::wide(head_len(self.count)) + before * crate::wide(ENTRY), crate::wide(entries * ENTRY))
    }
}

/// Cache blocks and merge shards both use the owning map's allocation grant.
pub(crate) type EntryMap<'a, K> = BTreeMap<K, cap::Vec<Entry>, Alloc<'a>>;

pub(crate) fn keep_entries<K: Ord>(map: &mut EntryMap<'_, K>, key: K, #[blaze::consumes] entries: cap::Vec<Entry>) -> Result<(), blaze_own::AllocFailure> {
    let alloc = *map.allocator();
    match map.try_insert(key, entries) {
        Ok(Some(old)) => old.drop_with(alloc),
        Ok(None) => {}
        Err(error) => {
            error.value.1.drop_with(alloc);
            return Err(error.why);
        }
    }
    Ok(())
}

pub(crate) fn clear_entries<K: Ord>(map: &mut EntryMap<'_, K>) {
    let alloc = *map.allocator();
    while let Some((_, entries)) = map.pop_first() {
        entries.drop_with(alloc);
    }
}

/// The checked entries of block `i`. Release the result with `drop_with(alloc)`.
pub fn decode_block(object: &str, head: &Head<'_>, i: usize, bytes: &[u8], alloc: Alloc<'_>, ledger: &Ledger<'_>) -> Result<cap::Vec<Entry>, Refusal> {
    let refuse = |why| Refusal::new(object, None, why);
    let count = crate::index(head.count);
    if count > SHARD_MOST || i >= blocks_of(count) || head.blocks.len() != blocks_of(count) {
        return Err(refuse(Why::Malformed("block outside the shard head")));
    }
    let want = head.block_entries(i) * ENTRY;
    if bytes.len() != want {
        return Err(refuse(Why::Length { len: crate::wide(bytes.len()), wanted: crate::wide(want) }));
    }
    let &(first, digest) = head.blocks.get(i).ok_or_else(|| refuse(Why::Malformed("missing shard block")))?;
    ledger.note(Check::Digest, digest.0);
    if ContentId::of(BLOCK_DOMAIN, bytes) != digest {
        return Err(refuse(Why::Digest));
    }
    let mut out = LinearGuard::new(cap::Vec::<Entry>::new(), |v| v.drop_with(alloc));
    with alloc = alloc {
        out.try_reserve_exact(head.block_entries(i)).map_err(|error| refuse(Why::Allocation(error)))?;
    }
    for chunk in bytes.chunks(ENTRY) {
        let entry = Entry::decode(chunk).map_err(refuse)?;
        if out.last().is_some_and(|it| it.key >= entry.key) {
            return Err(refuse(Why::Malformed("a shard block that is not sorted")));
        }
        with alloc = alloc { out.push(entry); }
    }
    if out.first().map(|it| it.key) != Some(first) {
        return Err(refuse(Why::Malformed("a shard block whose first key is not its head's")));
    }
    if let Some((next, _)) = head.blocks.get(i + 1) {
        if out.last().is_some_and(|entry| entry.key >= *next) {
            return Err(refuse(Why::Malformed("overlapping shard blocks")));
        }
    }
    Ok(LinearGuard::dismiss(out))
}

/// Release the result with `drop_with(alloc)`.
/// Every entry of a whole shard object, checked; a head or block already checked by this
/// client (`known`) is taken as it was and not checked again.
/// The head and every block checked here are kept in `known` (blocks up to its bound), so this
/// client does not check them again (decision 18): a push whose root lost re-merges from what
/// it already holds.
pub fn decode_whole<'a>(
    object: &str,
    bytes: &[u8],
    shard: &ShardRef,
    namespace: Namespace,
    known: &mut crate::find::Cache<'a>,
    alloc: Alloc<'a>,
    ledger: &Ledger<'_>,
) -> Result<cap::Vec<Entry>, Refusal> {
    decode_whole_for(object, bytes, shard, namespace, None, known, alloc, ledger)
}

pub(crate) fn decode_whole_for<'a>(
    object: &str,
    bytes: &[u8],
    shard: &ShardRef,
    namespace: Namespace,
    expected_generation: Option<u64>,
    known: &mut crate::find::Cache<'a>,
    alloc: Alloc<'a>,
    ledger: &Ledger<'_>,
) -> Result<cap::Vec<Entry>, Refusal> {
    let count = shard.validate().map_err(|why| Refusal::new(object, None, why))?;
    let len = shard_len(shard.count);
    if bytes.len() != len {
        return Err(Refusal::new(object, None, Why::Length { len: crate::wide(bytes.len()), wanted: crate::wide(len) }));
    }
    let hl = head_len(shard.count);
    let truncated = || Refusal::new(object, None, Why::Malformed("a shard cut short"));
    let header = bytes.get(..hl).ok_or_else(truncated)?;
    let body = bytes.get(hl..).ok_or_else(truncated)?;
    if known.head(shard, namespace, expected_generation).is_none() {
        let (head, generation) = Head::decode_for(object, header, shard, namespace, expected_generation, alloc, ledger)?;
        known.keep_head(shard.digest, namespace, generation, head)
            .map_err(|error| Refusal::new(object, None, Why::Allocation(error)))?;
    }
    let mut out = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(alloc));
    with alloc = alloc {
        out.try_reserve_exact(count).map_err(|error| Refusal::new(object, None, Why::Allocation(error)))?;
    }
    for (i, block) in body.chunks(BLOCK).enumerate() {
        if let Some(entries) = known.block(&shard.digest, i) {
            with alloc = alloc { out.extend_from_slice(entries); }
            continue;
        }
        let grant = known.block_alloc();
        let head = known.head(shard, namespace, expected_generation)
            .ok_or_else(|| Refusal::new(object, None, Why::Malformed("missing checked shard head")))?;
        let entries = LinearGuard::new(decode_block(object, head, i, block, grant, ledger)?, |v| v.drop_with(grant));
        with alloc = alloc { out.extend_from_slice(entries.as_slice()); }
        known.keep_merged_block(shard.digest, i, LinearGuard::dismiss(entries))
            .map_err(|error| Refusal::new(object, None, Why::Allocation(error)))?;
    }
    if out.first().map(|it| it.key) != Some(shard.first) {
        return Err(Refusal::new(object, None, Why::Malformed("a shard whose first key is not its root's")));
    }
    Ok(LinearGuard::dismiss(out))
}

/// A root's reference to a shard.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ShardRef {
    pub first: [u8; 32],
    pub digest: ContentId,
    pub count: u32,
}

impl ShardRef {
    fn validate(&self) -> Result<usize, Why> {
        let count = crate::index(self.count);
        if count == 0 || count > SHARD_MOST {
            return Err(Why::Malformed("a shard of no entries or too many"));
        }
        Ok(count)
    }
}

/// One run: shards disjoint and sorted by first key. Construction and root decoding
/// share the same validation, so every run that exists can be read back.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Run<'a> {
    pub generation: u64,
    shards: Bounded<ShardRef, SHARDS_MOST, Alloc<'a>>,
}

impl<'a> Run<'a> {
    /// The run, or why not: no shards or more than [`SHARDS_MOST`], a shard of no entries or of
    /// more than [`SHARD_MOST`], or shards not sorted by their first keys.
    pub fn new(generation: u64, shards: &[ShardRef], alloc: Alloc<'a>) -> Result<Run<'a>, Why> {
        if shards.len() > SHARDS_MOST {
            return Err(Why::TooMany { count: crate::wide(shards.len()), most: crate::wide(SHARDS_MOST) });
        }
        let mut owned = Vec::new_in(alloc);
        owned.try_extend_from_slice(shards).map_err(Why::Allocation)?;
        Self::from_bounded(generation, Bounded::new(owned)?)
    }

    pub(crate) fn from_bounded(generation: u64, shards: Bounded<ShardRef, SHARDS_MOST, Alloc<'a>>) -> Result<Run<'a>, Why> {
        if shards.is_empty() {
            return Err(Why::Malformed("a run of no shards"));
        }
        for shard in &shards {
            shard.validate()?;
        }
        if shards.windows(2).any(|pair| matches!(pair, [a, b] if a.first >= b.first)) {
            return Err(Why::Malformed("a run whose shards are not sorted"));
        }
        Ok(Run { generation, shards })
    }

    pub fn shards(&self) -> &[ShardRef] {
        &self.shards
    }

    pub fn entries(&self) -> u64 {
        self.shards.iter().map(|it| u64::from(it.count)).sum()
    }

    /// The shard that would hold `key`, if any.
    pub fn shard_of(&self, key: &[u8; 32]) -> Option<usize> {
        self.shards.partition_point(|it| it.first <= *key).checked_sub(1)
    }

    /// The keys shard `i` covers: from its first key to the next shard's (exclusive), or to
    /// the end. A missing shard covers an empty interval.
    pub fn covers(&self, i: usize) -> ([u8; 32], Option<[u8; 32]>) {
        match self.shards.get(i) {
            Some(shard) => (shard.first, self.shards.get(i + 1).map(|it| it.first)),
            None => ([0; 32], Some([0; 32])),
        }
    }
}

/// A namespace's root for one toolchain.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Root<'a> {
    pub namespace: Namespace,
    pub generation: u64,
    pub keys_serial: u64,
    pub issued: u64,
    pub previous: ContentId,
    /// Newest first. At most [`RUNS_MOST`] runs of at most [`SHARDS_MOST`] shards: within
    /// [`ROOT_MOST`] by construction.
    pub runs: Bounded<Run<'a>, RUNS_MOST, Alloc<'a>>,
}

impl<'a> Root<'a> {
    #[cfg(feature = "sign")]
    /// Release the signed bytes with `drop_with(alloc)`.
    pub fn encode(&self, signer: &Signer, alloc: Alloc<'_>) -> Result<cap::Vec<u8>, Why> {
        let len = 80 + self.runs.iter().map(|it| 16 + it.shards.len() * 72).sum::<usize>() + 96;
        let mut out = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(alloc));
        with alloc = alloc {
            out.try_reserve_exact(len).map_err(Why::Allocation)?;
            out.extend_from_slice(b"BLRR");
            out.extend_from_slice(&1u32.to_le_bytes());
            out.extend_from_slice(&self.namespace.0.to_le_bytes());
            out.extend_from_slice(&self.generation.to_le_bytes());
            out.extend_from_slice(&self.keys_serial.to_le_bytes());
            out.extend_from_slice(&self.issued.to_le_bytes());
            // Each bounded count fits the low u32, leaving the reserved high word zero.
            out.extend_from_slice(&crate::wide(self.runs.len()).to_le_bytes());
            out.extend_from_slice(&self.previous.0);
            for run in &self.runs {
                out.extend_from_slice(&run.generation.to_le_bytes());
                out.extend_from_slice(&crate::wide(run.shards.len()).to_le_bytes());
                for shard in run.shards() {
                    out.extend_from_slice(&shard.first);
                    out.extend_from_slice(&shard.digest.0);
                    out.extend_from_slice(&shard.count.to_le_bytes());
                    out.extend_from_slice(&0u32.to_le_bytes());
                }
            }
            out.extend_from_slice(&signer.public().0);
            let signature = signer.sign(ROOT_DOMAIN, &out, alloc);
            out.extend_from_slice(&signature);
        }
        Ok(LinearGuard::dismiss(out))
    }

    /// The root in `bytes` and the key that signed it, its signature checked under that key
    /// (whether the key is trusted is the caller's, from the key list the root names).
    pub fn decode(object: &str, bytes: &[u8], namespace: Namespace, alloc: Alloc<'a>, ledger: &Ledger<'_>) -> Result<(Root<'a>, PublicKey), Refusal> {
        let refuse = |why| Refusal::new(object, None, why);
        let truncated = || refuse(Why::Malformed("a root cut short"));
        if crate::wide(bytes.len()) > ROOT_MOST {
            return Err(refuse(Why::TooLarge { len: crate::wide(bytes.len()), most: ROOT_MOST }));
        }
        if bytes.len() < 80 + 96 || !bytes.starts_with(b"BLRR") || u32_at(bytes, 4).ok_or_else(truncated)? != 1 {
            return Err(refuse(Why::Malformed("not a root of format 1")));
        }
        let body = bytes.len() - 64;
        let signer = PublicKey(key_at(bytes, body - 32).ok_or_else(truncated)?);
        let signed = bytes.get(..body).ok_or_else(truncated)?;
        if let Err(why) = verify_sig(&signer, ROOT_DOMAIN, signed, &sig_at(bytes, body).ok_or_else(truncated)?, ledger) {
            return Err(Refusal::new(object, Some(About::Signer(signer)), Why::Signature(why)));
        }
        let found = u64_at(bytes, 8).ok_or_else(truncated)?;
        if found != namespace.0 && !crate::planted(crate::Plant::SkipNamespace) {
            return Err(refuse(Why::Namespace { found, wanted: namespace.0 }));
        }
        let runs_n = crate::index(u32_at(bytes, 40).ok_or_else(truncated)?);
        if u32_at(bytes, 44).ok_or_else(truncated)? != 0 {
            return Err(refuse(Why::Malformed("nonzero reserved root field")));
        }
        let end = body - 32;
        // Each run has a 16-byte header and at least one 72-byte reference.
        if runs_n > RUNS_MOST || runs_n > (end - 80) / (16 + 72) {
            return Err(refuse(Why::Malformed("a root of more runs than a reader takes")));
        }
        let mut at = 80;
        let mut runs = Vec::try_with_capacity_in(runs_n, alloc).map_err(|error| refuse(Why::Allocation(error)))?;
        for _ in 0..runs_n {
            if at + 16 > end {
                return Err(refuse(Why::Malformed("a root cut short")));
            }
            let generation = u64_at(bytes, at).ok_or_else(truncated)?;
            let n = crate::index(u32_at(bytes, at + 8).ok_or_else(truncated)?);
            at += 16;
            if u32_at(bytes, at - 4).ok_or_else(truncated)? != 0 || n > SHARDS_MOST {
                return Err(refuse(Why::Malformed("invalid run header")));
            }
            if n > (end - at) / 72 {
                return Err(refuse(Why::Malformed("a run of more shards than the root holds")));
            }
            let mut shards: Vec<ShardRef, Alloc<'a>> = Vec::try_with_capacity_in(n, alloc).map_err(|error| refuse(Why::Allocation(error)))?;
            for _ in 0..n {
                if u32_at(bytes, at + 68).ok_or_else(truncated)? != 0 {
                    return Err(refuse(Why::Malformed("a shard reference whose last four bytes are not zero")));
                }
                shards.push(ShardRef {
                    first: key_at(bytes, at).ok_or_else(truncated)?,
                    digest: id_at(bytes, at + 32).ok_or_else(truncated)?,
                    count: u32_at(bytes, at + 64).ok_or_else(truncated)?,
                });
                at += 72;
            }
            runs.push(Run::from_bounded(generation, Bounded::new(shards).map_err(refuse)?).map_err(refuse)?);
        }
        if at != end {
            return Err(refuse(Why::Length { len: crate::wide(bytes.len()), wanted: crate::wide(at + 96) }));
        }
        let runs = Bounded::new(runs).map_err(refuse)?;
        let root = Root {
            namespace,
            generation: u64_at(bytes, 16).ok_or_else(truncated)?,
            keys_serial: u64_at(bytes, 24).ok_or_else(truncated)?,
            issued: u64_at(bytes, 32).ok_or_else(truncated)?,
            previous: id_at(bytes, 48).ok_or_else(truncated)?,
            runs,
        };
        Ok((root, signer))
    }
}

/// The digest a root's successor names as its previous.
pub fn root_digest(bytes: &[u8]) -> ContentId {
    ContentId::of(ROOT_DOMAIN, bytes)
}

/// Whether the newest two runs are merged: while the newest is at least a quarter of the next
/// (so a run is merged O(log n) times), or while there are more than [`RUNS_KEPT`].
pub fn merge_next(runs: &[Run<'_>]) -> bool {
    matches!(runs, [newer, older, ..] if newer.entries() * 4 >= older.entries() || runs.len() > RUNS_KEPT)
}

/// `entries` (sorted, distinct) cut into shards: each shard's entries.
pub fn cut(entries: &[Entry]) -> impl Iterator<Item = &[Entry]> {
    entries.chunks(SHARD_MOST)
}
