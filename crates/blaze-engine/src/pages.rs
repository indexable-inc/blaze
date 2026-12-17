//! The stored answer (end-state.md D157, the incremental half): the engine's [`Answer`] and why each
//! of its rows was last entered ([`Kept`]), as content-keyed pages under a root. Pages target
//! [`PAGE_BYTES`] on average and use the subject's leading bits to place a name ([`page_of`]).
//!
//! # The form
//!
//! Every field little-endian and fixed-width; a name is its kind byte and its 32-byte subject.
//!
//! ```text
//! root = "BER9" | serial u64 | bits u8 (>= 1) | bytes u64 | flags u8 | live_pages u32 | outlines u32
//!        | task_chunks u32 | task_chunks x key [32]
//!        flags: bit 0 = radix (1), bit 1 = compact TaskTable SoA (2)
//!        if (flags & 1) == 0 (flat, bits <= RADIX_FLAT_MAX_BITS):
//!          | pages u32 (= 1 << bits) | pages x key [32]
//!          | files | places | units | findings | owed tasks | owed cells
//!        if (flags & 1) == 1 (2-level radix, bits > RADIX_FLAT_MAX_BITS):
//!          | shards u32 (= 1 << (bits - RADIX_LEAF_BITS)) | shards x key [32]
//!          | 16 x file_shard_key [32] | places_key [32] | summary_key [32]
//!          | owed tasks | owed cells
//!        page index space (`0 .. (1 << bits)`):
//!          - lower half `0 .. (1 << (bits - 1))`: content (`ROWS`, `CELLS`, `OWED_CELLS`,
//!            `OWED_TASKS`, `FILES`, `CAUSES`, `RECORDS`) via [`content_page_of`]
//!          - upper half `(1 << (bits - 1)) .. (1 << bits)`: `READERS` only via [`readers_page_of`]
//! task chunk   = "BEXT" | chunk_idx u32 | count u16 (<= 4096) | live u16 | tombstones [512] | count x Name
//! radix shard  = "BEX1" | bits u8 | shard u32 | 256 x key [32]  (all-zero shard = zero key)
//! file shard   = "BEF1" | shard u8 | count u32 | count x (file | has u8 | [digest [32]])
//! places rec   = "BEPL" | count u32 | count x (file | unit | edition u8 | flags u8)
//! summary rec  = "BES1" | units u32 | units x Name | findings u32 | findings x (Name | u32)
//! file places = count u32 | count x (file | unit | edition u8 | flags u8), by file, strictly
//!        ([`FilePlace`]: one a source file the driver planned, each file of the plan digests)
//! page = "BEP9" | bits u8 | index u32 | page_flags u8 | names u32 | cells u32 | ids u32 | 8 x count u32
//!        | (n + 1) x start u32 | sorted unique dictionaries (names [empty in compact], cells, ids)
//!        | the eight sections (compact TaskTable SoA or self-contained):
//!   rows        name_or_tid | key_idx | stage u8 | wave u16 | file_or_tid | source_idx | out_idx
//!               | serial u64 | findings u32 | flags u8 (1 inline, 2 failed, 4 indexed, 8 has_blooms)
//!               | defines u32 | reads u32 | defines x (cell_idx, digest_idx)
//!               | reads x (cell_idx [4 B gen-checked] | (cell_idx, digest_idx) [8 B self-contained])
//!               | if indexed: reads x u32 | if has_blooms: count u16 | count x (read_idx u16, bloom u128)
//!   cells       cell_idx | (digest_prefix [16] | digest_idx u32) | gen u64
//!   owed cells  cell_idx | gen u64
//!   owed tasks  name_or_tid | stage u8 | wave u16 | source_idx | file_or_tid
//!   files       file_or_tid | members u32 | members x (name_or_tid | standing u8 | key_idx | phase | source_idx)
//!   causes      name_or_tid | gen u64 | tag u8 | [if ReadMoved: cell_idx | was_idx | now_idx]
//!   records     name_or_tid | key_idx
//!   readers     cell_idx | count u32 | rflags u8 (1 has_blooms) | pad [3]
//!               | count x reader_id u32 | if has_blooms: count x bloom u128
//! cell id = name (its task) | cell [16]
//! ```
//!
//! Each section sorted by its first field, strictly; an entry is on the page of its first
//! field's name (a cell's: its task's), but for a readers entry, which is on its cell's own
//! page ([`readers_slot`]). So everything about one task but who reads its cells is on one page,
//! and an edit rewrites the pages of the tasks it entered and of the cells whose readers it
//! moved, and nothing else ([`encode`] puts only pages whose key is not the last root's).
//! [`encode_changes`] merges the request's overlay into only the affected pages and carries
//! every other key forward. The reverse index is keyed by cell so the engine finds a moved
//! cell's readers directly after a restart, one page a cell, and a reader added to one list of
//! a task that many read rewrites that list's page, not the page of every list the task has.
//!
//! # Checked once (rule 74)
//!
//! The threat is a write torn by a crash or a disk's error, not an attacker. Every record the
//! pages read comes as a [`Sealed`]: its bytes with how they are known to be the ones put under
//! their key. [`Sealed::by_store`] takes the store's proof ([`StoreProof`]: blaze-cli
//! plain_place.rs `Checked`), which the store earns once a boot for a whole segment (blaze-cas
//! plain verified.rs: written or checked whole in this boot, sealed by a barrier before the flip
//! that named it, or checked whole at its first read after a reboot, BLAKE3 over every byte),
//! so a page read through it hashes nothing. [`Sealed::hashed`] hashes every byte against the
//! key: for bytes with no store behind them (the simulations, a `--verify` read), and a
//! mismatch is [`PagesError::Digest`]. A fetched record keeps its own check at its fetch.
//!
//! The structure is covered by the same proof: the writer puts each entry's start in the page's
//! head. [`VerifiedPage::open`] checks the head, entry spans, dictionaries and columns used
//! by infallible iterators. [`VerifiedPage::open_whole`] walks
//! every entry (each count, kind byte, order, page membership, and each start against the walk)
//! for an explicit verify and for [`decode`]'s exhaustive read. A refusal names the page and the
//! section (rule 19); the caller reports it and answers fresh (rule 3: a stated path, never a
//! quiet one).
//!
//! # Durable order (rule 43; simulated in pages_sim.rs)
//!
//! [`Encoded::puts`] lists the records to put, every new page before the root; [`Encoded::pins`]
//! the keys the checkout's root names, the root first then every page, pinned after the puts and
//! made visible by the store's one commit (its generation flip, blaze-cas plain). A crash before
//! that commit leaves the last root naming the last pages; after it, the new root naming the new.

use core::fmt;

use blaze_drive::cells::Cell;
use blaze_drive::key::{Key, Kind, Name, content_key};
use blaze_id::ContentId;
use blaze_own::{Alloc, BTreeMap, DropWith, Erased, LinearGuard, SharedAlloc, Vec, cap::Vec as CapVec};
use crate::last::{guard_column, guarded_column};

use crate::engine::{Answer, Cause, CellId, Entered, Gen, Phase, Planned, Readers, Row, SMap, SVec, Stage};
use crate::overlay::ModBloom;
use crate::task_table::TaskTable;

pub(crate) mod bep7;
mod view;
mod changes;
mod headers;
pub use bep7::{
    PAGE_FLAG_CELL_PREFIX16, PAGE_FLAG_COMPACT, PAGE_FLAG_GEN_READS, PAGE_FLAG_GLOBAL_CELLS_DELTA,
    PAGE_FLAG_TASK_TABLE, digest_prefix16,
};
pub use headers::{Header, HeaderPages, HeaderShardBuilt, HeaderShardJob, Headers, HeadersPlant, IndexedHeaders, Writer};
pub use changes::{PageBuilt, PageJob, encode_changes, encode_changes_compact, encode_changes_radix, plan_digest};
pub use view::{
    StoredBloomRuns, StoredBlooms, StoredDefines, StoredGenReads, StoredNames, StoredReads, StoredRow, StoredTaskIds, VerifiedPage,
};

/// The bytes a page aims to hold; the root's bit count is the fewest that keep every page at or
/// under it on average. Sized by bytes, not rows: a command reads whole pages to reach the few
/// rows it needs, and a row's lists (its reads and the reverse index) vary from none to
/// thousands. At 512 rows a page, tempo's table was 128 pages of about 20 MB each (2.6 GB in
/// all), and a one-statement edit read all 128: 2.7 GB of footprint and about 3.7 ms of step a
/// page (check-g044908-body, 2026-11-17). At 16 KiB a page, incremental edits rewrite only
/// ~20–40 KiB per touched page instead of hundreds of KiB while preserving >=3x BEP6 dictionary sharing.
pub const PAGE_BYTES: u64 = 32 << 10;
/// The most bits a root pages by: 65,536 pages (a 2 MiB flat root), 1 GiB at [`PAGE_BYTES`].
pub const MOST_BITS: u8 = 16;

/// Which page of a root of `bits` holds `name`: its subject's leading bits.
pub fn page_of(name: Name, bits: u8) -> u32 {
    let [hi, lo, ..] = name.subject.0;
    let lead = u32::from(u16::from_be_bytes([hi, lo]));
    match bits {
        0 => 0,
        bits => lead >> (16 - u32::from(bits.min(MOST_BITS))),
    }
}

/// The bit count for a table of `bytes` of pages.
pub fn bits_for(bytes: u64) -> u8 {
    let mut bits = 0;
    while bits < MOST_BITS && bytes > PAGE_BYTES << bits {
        bits += 1;
    }
    bits
}

/// The bits a table of about `bytes` is paged by, given the bits it was paged by: kept while
/// they are within two of what its size asks (each page between a quarter of and
/// [`PAGE_BYTES`] on average), so a table near a boundary is not paged again whole each command.
pub fn bits_kept(bytes: u64, old: Option<u8>) -> u8 {
    let need = bits_for(bytes);
    match old {
        Some(old) if old >= need && old <= need.saturating_add(2).min(MOST_BITS) => old,
        Some(_) | None => need,
    }
}

/// A page's form. A page of another form is never read: it is a [`PagesError::Magic`].
/// `BEP9` gives every page a fresh content key because the immutable CAS index beside
/// the page now includes indirect fact records. The wire layout follows `BEP8`, which
/// adds global chunked [`TaskTable`] `TaskId(u32)` + `CellNo(u32)` (`BEX2`, eliminating 100% of
/// per-page `names_dict` AND `cells_dict` duplication), inline 20-byte `ROWS.defines`, LEB128
/// delta-varint `ROWS.reads` (`~1.2 B/read`), 16-byte `CELLS` prefixes, and LEB128 delta-varint
/// SoA `READERS` (`~1.1 B/edge`) with automatic sparse/dense `ModBloom` columns. `BEP8` and older
/// are refused cleanly by magic (Rule 3, Rule 24, Rule 26).
pub const PAGE_MAGIC: &[u8; 4] = b"BEP9";

/// The name whose page holds `id`'s readers entry: a placement key, never a task's name. Its
/// subject is the task's with its first eight bytes replaced by a mix of the task's first word,
/// its kind and the cell's two words (splitmix64's finalizer over a fold, part of the form: two
/// builders place one cell on one page, rule 25), so the cells of one task are spread over the
/// upper-half readers pages ([`readers_page_of`]) like the tasks are over the lower-half content
/// pages ([`content_page_of`]), and a change to one cell's readers rewrites only that readers
/// page and never any content page.
pub fn readers_slot(id: &CellId) -> Name {
    let mut subject = id.of.subject.0;
    let [_, _, _, _, _, _, _, _, high @ ..] = id.cell.0;
    let mut h = blaze_hash::digest_word(&subject) ^ u64::from(id.of.kind.wire_byte()).wrapping_mul(0xD6E8_FEB8_6659_FD93);
    h ^= blaze_hash::digest_word(&id.cell.0).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    h ^= u64::from_le_bytes(high).wrapping_mul(0xC2B2_AE3D_27D4_EB4F);
    h ^= h >> 30;
    h = h.wrapping_mul(0xBF58_476D_1CE4_E5B9);
    h ^= h >> 27;
    h = h.wrapping_mul(0x94D0_49BB_1331_11EB);
    h ^= h >> 31;
    for (byte, replacement) in subject.iter_mut().zip(h.to_be_bytes()) {
        *byte = replacement;
    }
    Name::new(id.of.kind, ContentId(subject))
}

/// Number of pages in each half of a `BER6` root (`1 << (bits - 1)` for `bits >= 1`).
#[inline]
pub const fn half_pages(bits: u8) -> u32 {
    if bits == 0 {
        1
    } else if bits > MOST_BITS {
        1u32 << (MOST_BITS - 1)
    } else {
        1u32 << (bits - 1)
    }
}

/// Which page of a `BER6` root of `bits` (`>= 1`) holds a content entry (`ROWS`, `CELLS`,
/// `OWED_CELLS`, `OWED_TASKS`, `FILES`, `CAUSES`, `RECORDS`) for `name`: always in the lower
/// half `0 .. (1 << (bits - 1))`.
#[inline]
pub fn content_page_of(name: Name, bits: u8) -> u32 {
    page_of(name, bits.min(MOST_BITS).saturating_sub(1))
}

/// Which page of a `BER6` root of `bits` (`>= 1`) holds a `READERS` entry for `slot` (computed
/// via [`readers_slot`]): always in the upper half `(1 << (bits - 1)) .. (1 << bits)`.
#[inline]
pub fn readers_slot_page_of(slot: Name, bits: u8) -> u32 {
    let half_bits = bits.saturating_sub(1).min(MOST_BITS - 1);
    (1u32 << half_bits) + page_of(slot, half_bits)
}

/// Which page of a `BER6` root of `bits` (`>= 1`) holds `id`'s `READERS` entry: always in the
/// upper half `(1 << (bits - 1)) .. (1 << bits)`.
#[inline]
pub fn readers_page_of(id: &CellId, bits: u8) -> u32 {
    readers_slot_page_of(readers_slot(id), bits)
}

/// Which page of a `BER6` root of `bits` (`>= 1`) answers `ask` for `name`:
/// - [`Ask::Readers`](crate::Ask::Readers): upper half via [`readers_slot_page_of`] (`name` is
///   `readers_slot(&id)`);
/// - [`Ask::Witness`](crate::Ask::Witness): full `0 .. (1 << bits)` space via [`page_of`]
///   (`name` is a synthetic page witness);
/// - every other ask: lower half via [`content_page_of`].
#[inline]
pub fn page_for_ask(name: Name, ask: crate::Ask, bits: u8) -> u32 {
    match ask {
        crate::Ask::Readers => readers_slot_page_of(name, bits),
        crate::Ask::Witness => page_of(name, bits),
        crate::Ask::Row | crate::Ask::Cell(_) | crate::Ask::Header | crate::Ask::File
        | crate::Ask::PlannedKey | crate::Ask::Unsaid => content_page_of(name, bits),
    }
}

/// Partitioned `BER6` bit count for `total` estimated `BEP6` bytes (always in `1..=MOST_BITS`):
/// keeps `old` while its per-half bit count stays in `bits_kept`'s hysteresis band, giving
/// content `1 << (bits - 1)` pages and `READERS` `1 << (bits - 1)` pages.
#[inline]
pub fn bits_kept_partitioned(total: u64, old: Option<u8>) -> u8 {
    let old_half = old.map(|b| b.saturating_sub(1));
    let half = bits_kept(total, old_half).min(MOST_BITS - 1);
    half + 1
}

/// Target page size for compact `BEP9` roots (128 KiB per half: Rule 60 Goldilocks 64–128 KiB
/// pages give 8x–16x fewer CAS puts on cold builds while keeping 1-file incremental edits ~150–300 KiB).
pub const COMPACT_PAGE_BYTES: u64 = 128 << 10;

/// Partitioned `BER9` bit count for compact `BEP9` roots sized by the larger of the two halves
/// (`content_bytes.max(readers_bytes)`) against [`COMPACT_PAGE_BYTES`].
#[inline]
pub fn bits_kept_compact(content_bytes: u64, readers_bytes: u64, old: Option<u8>) -> u8 {
    let half_bytes = content_bytes.max(readers_bytes);
    let max_half = MOST_BITS - 1;
    let mut need = 0u8;
    while need < max_half && half_bytes > COMPACT_PAGE_BYTES << need {
        need += 1;
    }
    let half = match old.map(|b| b.saturating_sub(1)) {
        Some(prev) if prev >= need && prev <= need.saturating_add(2) => prev.min(max_half),
        Some(_) | None => need,
    };
    half + 1
}

/// `BER9` requires `BEP9` pages. A pinned JIT certificate can open a root by key,
/// bypassing the checkout pointer. Reject `BER8` here before a lazy reader can
/// carry forward a page with incomplete reach without opening it.
pub const ROOT_MAGIC: &[u8; 4] = b"BER9";
/// Leaf-shard form of a 2-level radix answer root: 256 page keys (8,192 bytes + 9-byte header).
pub const RADIX_SHARD_MAGIC: &[u8; 4] = b"BEX1";
/// File-directory shard form of a radix answer root (16 shards by subject's leading nibble).
pub const FILE_SHARD_MAGIC: &[u8; 4] = b"BEF1";
/// File-places sub-record form of a radix answer root.
pub const PLACES_MAGIC: &[u8; 4] = b"BEPL";
/// Units-and-findings summary sub-record form of a radix answer root.
pub const SUMMARY_MAGIC: &[u8; 4] = b"BES1";

/// Bits addressed inside one radix leaf shard (`1 << 8 = 256` page keys = 8 KiB).
pub const RADIX_LEAF_BITS: u8 = 8;
/// Number of page slots per radix leaf shard (`256`).
pub const RADIX_LEAF_PAGES: usize = 1 << RADIX_LEAF_BITS;
/// Maximum `bits` kept inline as a flat root (`<= 512` pages = `<= 16 KiB`); above this
/// (`bits >= 10`, `1,024..=65,536` pages), the root uses the 2-level 256-way radix tree.
pub const RADIX_FLAT_MAX_BITS: u8 = 9;
/// Number of file-directory shards in a radix root (`file.subject.0[0] >> 4`).
pub const FILE_SHARDS: usize = 16;

pub(super) const ROOT_FLAG_FLAT: u8 = 0;
pub(super) const ROOT_FLAG_RADIX: u8 = 1;
pub(super) const ROOT_FLAG_COMPACT: u8 = 2;
const RADIX_SHARD_HEAD: usize = 4 + 1 + 4;
const RADIX_SHARD_BYTES: usize = RADIX_SHARD_HEAD + RADIX_LEAF_PAGES * ID;

/// Where the driver found a source file of its plan, kept beside the file's plan digest in the
/// root ([`Root::places`]) so an edit of the file re-plans it alone (D187): the file's own walk
/// from its crate's root, which the driver made to reach it, is not made again. The engine keeps
/// it and never reads it: its fields are the driver's (blaze-cli engine_check.rs `plan`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FilePlace {
    /// The root file of the crate target whose module tree reached it first.
    pub unit: Name,
    /// The edition byte its crate's part gave it.
    pub edition: u8,
    /// The driver's own flags of it.
    pub flags: u8,
}

const FILE_PLACE: usize = NAME + NAME + 2;

const NAME: usize = 1 + 32;
const ID: usize = 32;
const CELL: usize = 16;
const CELL_ID: usize = NAME + CELL;
const SECTIONS: usize = 8;
const ROWS: usize = 0;
const CELLS: usize = 1;
const OWED_CELLS: usize = 2;
const OWED_TASKS: usize = 3;
const FILES: usize = 4;
const CAUSES: usize = 5;
const RECORDS: usize = 6;
const READERS: usize = 7;
const SECTION_NAMES: [&str; SECTIONS] = ["rows", "cells", "owed cells", "owed tasks", "files", "causes", "records", "readers"];
const ROW_FIXED: usize = NAME + ID + 1 + 2 + NAME + ID + ID + 8 + 4 + 1 + 4 + 4;
const DEFINE: usize = CELL + ID;
const READ: usize = CELL_ID + ID;
const OWED_CELL: usize = CELL_ID + 8;
const OWED_TASK: usize = NAME + 1 + 2 + ID + NAME;
const FILE_MEMBER: usize = NAME + 1 + ID + 3 + ID;
const ROOT_HEAD: usize = 4 + 8 + 1 + 8 + 1 + 4 + 4;
/// The page index a root's own errors name.
pub const ROOT_PAGE: u32 = u32::MAX;

const INLINE: u8 = 1;
const FAILED: u8 = 2;
const INDEXED: u8 = 4;

/// What a store's read returns beside a record's bytes as its proof that they are the bytes put
/// under the key asked, whole (rule 74, rule 76): earned once a boot for the segment holding
/// them, never per read (the module docs, "Checked once"). Implemented by the one store proof a
/// driver holds (blaze-cli plain_place.rs `Checked`, made only there) and by the simulations'.
/// Its meaning is the implementor's promise: nothing here can check it, so nothing else
/// implements it.
pub trait StoreProof: Copy {}

/// How a [`Sealed`] record's bytes are known to be its key's.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Check {
    /// The store's proof ([`Sealed::by_store`]): no byte read.
    Store,
    /// Every byte hashed here ([`Sealed::hashed`]).
    Hashed,
}

/// A record's bytes that are the ones put under `key`, and how that is known: the one input of
/// [`decode_root`], [`VerifiedPage::open`] and [`IndexedHeaders::open`]. Made only by
/// [`Sealed::by_store`] (a store's proof) or [`Sealed::hashed`] (a hash of every byte).
#[derive(Clone, Copy, Debug)]
pub struct Sealed<'b> {
    key: Key,
    bytes: &'b [u8],
    check: Check,
}

/// Bytes that are not their key's: a write a crash cut short or a disk's flipped bit, found by
/// [`Sealed::hashed`]. [`Torn::at`] names the page.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Torn {
    pub want: Key,
    pub got: Key,
}

impl Torn {
    /// The refusal of page `page` ([`ROOT_PAGE`] for the root).
    pub fn at(self, page: u32) -> PagesError {
        PagesError::Digest { page, want: self.want, got: self.got }
    }
}

impl<'b> Sealed<'b> {
    /// `bytes` as a store's read returned them for `key`, with its proof: nothing is hashed.
    pub fn by_store<P: StoreProof>(key: Key, bytes: &'b [u8], _proof: P) -> Sealed<'b> {
        Sealed { key, bytes, check: Check::Store }
    }

    /// `bytes` hashed whole against `key` (BLAKE3, the key's own form): for bytes no store
    /// proves, and for an explicit verify.
    pub fn hashed(key: Key, bytes: &'b [u8]) -> Result<Sealed<'b>, Torn> {
        let got = content_key(bytes);
        if got != key {
            return Err(Torn { want: key, got });
        }
        Ok(Sealed { key, bytes, check: Check::Hashed })
    }

    pub fn key(&self) -> Key {
        self.key
    }

    pub fn bytes(&self) -> &'b [u8] {
        self.bytes
    }

    pub fn check(&self) -> Check {
        self.check
    }

    /// The bytes this record's making hashed: all of them for [`Sealed::hashed`], none for the
    /// store's proof (the profile's `pages: N read, M bytes, K hashed`).
    pub fn hashed_bytes(&self) -> usize {
        match self.check {
            Check::Store => 0,
            Check::Hashed => self.bytes.len(),
        }
    }
}

/// What a request keeps: the engine's answer, and why each row's task was last entered and in
/// which request (`blaze why` walks these back to the edit).
pub struct Kept<'a> {
    pub answer: Answer<'a>,
    pub causes: SMap<'a, Name, (Gen, Cause)>,
    /// Each row's record in the store, by the key the driver put it under (one a row that
    /// stands is read by); the engine never reads it. One whose row went is not stored.
    pub records: SMap<'a, Name, Key>,
    /// The places of the source files this request planned ([`FilePlace`]): every one the
    /// phase path walked, or only the edited ones on the ready path. A file not here keeps the
    /// last root's place ([`encode_changes`]); a file the root no longer plans keeps none.
    pub places: SMap<'a, Name, FilePlace>,
}

impl<'a> Kept<'a> {
    fn validate_audit(&self) -> Result<(), PagesError> {
        if let Some(Err(error)) = &self.answer.read_audit {
            if let crate::LastError::Pages(error) = error {
                return Err(*error);
            }
            return Err(PagesError::Base { serial: self.answer.serial });
        }
        Ok(())
    }

    fn whole_answer(&self) -> Result<&Answer<'a>, PagesError> {
        self.validate_audit()?;
        if self.answer.work().is_some() || self.answer.stored().is_some() {
            return Err(PagesError::Base { serial: self.answer.serial });
        }
        // Compact inspection may leave padded digest prefixes. Observe the
        // decoder's sticky refusal before workers can persist them as full IDs.
        if self.answer.invalid_page.load(core::sync::atomic::Ordering::Acquire) {
            return Err(PagesError::Total { page: ROOT_PAGE, field: "cell definition digest" });
        }
        Ok(&self.answer)
    }

    pub fn new_in(alloc: SharedAlloc<'a>) -> Kept<'a> {
        Kept { answer: Answer::new_in(alloc), causes: BTreeMap::new_in(alloc), records: BTreeMap::new_in(alloc), places: BTreeMap::new_in(alloc) }
    }

    /// The request's answer kept with its causes over the last ones: each entered task's cause
    /// at the answer's serial. A cause whose row went is not stored ([`encode`] skips it).
    pub fn after(mut causes: SMap<'a, Name, (Gen, Cause)>, answer: Answer<'a>, entered: &[Entered], records: SMap<'a, Name, Key>) -> Kept<'a> {
        for one in entered.iter() {
            causes.insert(one.name, (answer.serial, one.cause));
        }
        let places = BTreeMap::new_in(*causes.allocator());
        Kept { answer, causes, records, places }
    }
}

/// Why stored pages are not an answer of this form. Each names the page (its index;
/// [`ROOT_PAGE`] for the root) and what in it (rule 19); nothing past a refusal is read (rule 3).
/// Parallel encoders use variant order, then field order, to select one reproducible refusal.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum PagesError {
    /// The store has no record of the key the root names.
    Missing { page: u32, key: Key },
    /// The page key selected a CAS pointer instead of a record.
    PageRecord { page: u32, key: Key },
    Base { serial: Gen },
    Reach { owner: Key, index: Key, what: &'static str },
    /// The bytes are not the key's: a flipped bit, or a write a crash cut short.
    Digest { page: u32, want: Key, got: Key },
    /// Another form's magic, or a page another root's (its bits or index not the root's).
    Magic { page: u32 },
    /// Fewer bytes than its counts need.
    Short { page: u32, at: u32 },
    /// Bytes past its last section.
    Trailing { page: u32, at: u32 },
    /// A kind, stage, flag or cause byte no value has.
    Tag { page: u32, at: u32, byte: u8 },
    /// A section not strictly sorted by its first field.
    Unsorted { page: u32, section: &'static str, at: u32 },
    /// An entry on a page its name's bits do not choose.
    Misplaced { page: u32, section: &'static str, name: Name },
    /// A count, dictionary index or table reference outside its permitted range.
    Count { page: u32, count: u32 },
    /// A row's observations exceed the engine's supported limit.
    Reads { page: u32, at: u32, count: u32 },
    /// An inconsistent or unrepresentable field in a page or answer directory.
    Total { page: u32, field: &'static str },
    /// A page's start table does not delimit its entries: entry `entry`'s start is not where
    /// the one before it ends (or the table does not begin after itself or end at the page's
    /// length).
    Starts { page: u32, entry: u32 },
    /// Producer header shard `page` was asked of an answer whose index is
    /// [`Headers::Absent`] (headers.rs): a lookup that should have read the row's page.
    HeadersAbsent { page: u32, since: Gen },
    Overflow { page: u32, field: &'static str, value: usize },
    BatchExhausted { last: u64 },
    Capacity { page: u32, field: &'static str, what: &'static str, len: usize, additional: usize },
    Refused { page: u32, field: &'static str, what: &'static str, size: usize, align: usize },
}

impl PagesError {
    // Preserve layout details while retaining deterministic ordering across workers.
    pub(crate) fn allocation(page: u32, field: &'static str, why: blaze_own::AllocFailure) -> Self {
        match why {
            blaze_own::AllocFailure::CapacityOverflow { what, len, additional } =>
                Self::Capacity { page, field, what, len, additional },
            blaze_own::AllocFailure::Refused { what, layout } =>
                Self::Refused { page, field, what, size: layout.size(), align: layout.align() },
        }
    }

    fn wire_index(page: u32, count: u32) -> Result<usize, Self> {
        let Ok(index) = usize::try_from(count) else {
            return Err(Self::Count { page, count });
        };
        Ok(index)
    }

    fn wire_value<T: TryFrom<usize>>(page: u32, field: &'static str, value: usize) -> Result<T, Self> {
        let Ok(wire) = T::try_from(value) else {
            return Err(Self::Overflow { page, field, value });
        };
        Ok(wire)
    }

    pub(crate) fn wire_u32(page: u32, field: &'static str, value: usize) -> Result<u32, Self> {
        Self::wire_value(page, field, value)
    }
}

impl fmt::Display for PagesError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let page = |f: &mut fmt::Formatter<'_>, page: u32| match page {
            ROOT_PAGE => write!(f, "the stored answer's root"),
            page => write!(f, "the stored answer's page {page}"),
        };
        match self {
            PagesError::Overflow { page: p, field, value } => {
                page(f, *p)?;
                write!(f, " has out-of-range {field} ({value})")
            }
            PagesError::BatchExhausted { last } => write!(f, "page batch ID exhausted at {last}"),
            PagesError::Capacity { page: p, field, what, len, additional } => {
                page(f, *p)?;
                write!(f, " {field} capacity overflow for {len} + {additional} elements of {what}")
            }
            PagesError::Refused { page: p, field, what, size, align } => {
                page(f, *p)?;
                write!(f, " {field} allocation refused for {what} ({size} bytes aligned to {align})")
            }
            PagesError::Base { serial } => write!(f, "answer {:?} needs its stored base and request changes for incremental publication", serial),
            PagesError::Reach { owner, index, what } => write!(f, "answer record {owner:?}, reach index {index:?}: {what}"),
            PagesError::PageRecord { page: p, key } => {
                page(f, *p)?;
                write!(f, " ({key:?}) names a store pointer where a page record is required")
            }
            PagesError::Missing { page: p, key } => {
                page(f, *p)?;
                write!(f, " ({key:?}) is not in the store (blaze-engine pages.rs `decode`)")
            }
            PagesError::Digest { page: p, want, got } => {
                page(f, *p)?;
                write!(f, " is not the bytes its key names: want {want:?}, got {got:?}: a flipped bit or a cut write (pages.rs `decode`)")
            }
            PagesError::Magic { page: p } => {
                page(f, *p)?;
                write!(f, " is of another form or another root (pages.rs `decode`)")
            }
            PagesError::Short { page: p, at } => {
                page(f, *p)?;
                write!(f, " ends at byte {at} before its counts do (pages.rs `decode`)")
            }
            PagesError::Trailing { page: p, at } => {
                page(f, *p)?;
                write!(f, " has bytes past its last section, from {at} (pages.rs `decode`)")
            }
            PagesError::Tag { page: p, at, byte } => {
                page(f, *p)?;
                write!(f, ": byte {at} is {byte}, which no value has (pages.rs `decode`)")
            }
            PagesError::Unsorted { page: p, section, at } => {
                page(f, *p)?;
                write!(f, ": its {section} are not sorted at byte {at} (pages.rs `decode`)")
            }
            PagesError::Misplaced { page: p, section, name } => {
                page(f, *p)?;
                write!(f, ": {name:?} in its {section} belongs on another page (pages.rs `decode`)")
            }
            PagesError::Count { page: p, count } => {
                page(f, *p)?;
                write!(f, " has an invalid count or index {count}")
            }
            PagesError::Reads { page: p, at, count } => {
                page(f, *p)?;
                write!(f, " has a row at {at} with {count} reads, past the limit {}", crate::READS_CAP)
            }
            PagesError::Total { page: p, field } => {
                page(f, *p)?;
                write!(f, " has invalid or inconsistent {field}")
            }
            PagesError::Starts { page: p, entry } => {
                page(f, *p)?;
                write!(f, ": its start table does not delimit entry {entry} (pages.rs `VerifiedPage::open`)")
            }
            PagesError::HeadersAbsent { page, since } => {
                write!(f, "producer header shard {page} was asked, and the answer has no current shards since request {} (headers.rs `Headers::Absent`): the row's page answers it", since.0)
            }
        }
    }
}

/// One page slot whose key moved between the previous root and this commit (used by reach-shard
/// publication without scanning all `1 << bits` slots).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PageDelta {
    pub index: u32,
    pub old: Key,
    pub new: Key,
}

/// One decoded 256-page leaf shard of a 2-level radix answer root (`BEX1`).
pub struct RadixShard<'a> {
    pub keys: blaze_own::Box<[Key; RADIX_LEAF_PAGES], SharedAlloc<'a>>,
}

/// A [`Kept`] as records: what to put, in order, and what the checkout's root names.
pub struct Encoded<'a> {
    pub serial: Gen,
    pub bits: u8,
    /// The pages' bytes in all.
    pub bytes: u64,
    pub root: Key,
    /// Flat page keys when `bits <= RADIX_FLAT_MAX_BITS` (`1 << bits` entries); empty in radix mode.
    pub pages: SVec<'a, Key>,
    /// Leaf-shard keys when `bits > RADIX_FLAT_MAX_BITS` (`1 << (bits - RADIX_LEAF_BITS)` entries); empty in flat mode.
    pub page_shards: SVec<'a, Key>,
    /// Global chunked [`TaskTable`] (`BEXT`) chunk keys when encoded in compact `BEP7` mode; empty
    /// in self-contained mode.
    pub task_chunks: SVec<'a, Key>,
    /// Number of non-zero task pages in this answer.
    pub live_pages: u32,
    /// The records not under the last root, ordered durably: task pages first (`puts[..task_puts]`),
    /// then radix leaf shards and directory sub-records, then the top root last.
    pub puts: SVec<'a, (Key, SVec<'a, u8>)>,
    /// Prefix length of [`Encoded::puts`] that are new task pages (excluding radix shards, directory
    /// sub-records, and the top root).
    pub task_puts: u32,
    /// Non-zero auxiliary records owned by the root (radix page leaf shards, file directory shards,
    /// places record, and summary record) that GC reachability MUST pin alongside [`Encoded::root`].
    pub tree_keys: SVec<'a, Key>,
    /// On an incremental commit without repaging: the exact `(index, old, new)` page transitions.
    /// `None` on a cold encode or repage.
    pub page_deltas: Option<SVec<'a, PageDelta>>,
    pub files: u32,
    pub findings: u32,
    pub owed: u32,
    /// Of a commit folded into the last directory ([`encode_changes`]): the entries its delta
    /// wrote (rows, records, causes, cells, readers, obligations and file plans, each one key
    /// of one section), and the pages they fell on, each read once as its witness
    /// (`Ask::Witness`). The pages touched are at most the entries: as the directory grows by
    /// the world (`bits_kept`), the same entries spread over more pages, never past their
    /// count, so the witness reads are bounded by the edit's own writes. 0 for a whole encode.
    pub changed_entries: u32,
    pub changed_pages: u32,
    records: RecordIndex<'a>,
    plant: PagesPlant,
}

// Worker allocations travel with the page, even when a callback uses a
// different shared allocator from the one that owns the directory.
struct PageMetadata<'a> {
    alloc: SharedAlloc<'a>,
    rows: CapVec<(Name, Key)>,
    files: CapVec<(Name, Option<ContentId>)>,
}

impl<'a> PageMetadata<'a> {
    fn empty(alloc: SharedAlloc<'a>) -> Self {
        Self { alloc, rows: CapVec::new(), files: CapVec::new() }
    }
}

impl Drop for PageMetadata<'_> {
    fn drop(&mut self) {
        with alloc = self.alloc.local() {
            self.rows.clear_and_free();
            self.files.clear_and_free();
        }
    }
}

// The public Encoded stays partially movable. Its private index owns the
// transferred row columns, each paired with the worker's original grant.
struct RecordIndex<'a> {
    alloc: SharedAlloc<'a>,
    pages: CapVec<(Key, SharedAlloc<'a>, CapVec<(Name, Key)>)>,
}

impl<'a> RecordIndex<'a> {
    fn new_in(capacity: usize, alloc: SharedAlloc<'a>) -> Self {
        Self { alloc, pages: with alloc = alloc.local() { CapVec::with_capacity(capacity) } }
    }

    fn push(&mut self, key: Key, mut metadata: PageMetadata<'a>) {
        with alloc = self.alloc.local() {
            self.pages.reserve(1);
            let rows = blaze_own::brand::replace_linear(&mut metadata.rows, CapVec::new());
            self.pages.push((key, metadata.alloc, rows));
        }
    }
}

impl Drop for RecordIndex<'_> {
    fn drop(&mut self) {
        while let Some((_, worker, rows)) = self.pages.pop() {
            rows.drop_with(worker.local());
        }
        with alloc = self.alloc.local() { self.pages.clear_and_free() };
    }
}

impl<'a> Encoded<'a> {
    /// Whether this answer root uses the 2-level 256-way radix tree (`bits > RADIX_FLAT_MAX_BITS`).
    pub fn is_radix(&self) -> bool {
        self.bits > RADIX_FLAT_MAX_BITS
    }

    /// Total page slots (`1 << bits`).
    pub fn page_count(&self) -> usize {
        1usize << self.bits.min(MOST_BITS)
    }

    /// The complete payload index of each newly written page, for CAS reach.
    pub fn page_records(&self) -> impl Iterator<Item = (Key, &[(Name, Key)])> {
        self.records.pages.iter().map(|(key, _, rows)| (*key, rows.as_slice()))
    }

    /// All non-zero auxiliary sub-records referenced by the root (leaf shards, file shards,
    /// places, summary), to be pinned in `{name}.answer` alongside [`Encoded::root`].
    pub fn tree_keys(&self) -> &[Key] {
        &self.tree_keys
    }

    /// The keys the checkout's root names after the puts: the root, then its auxiliary tree
    /// records and (for flat roots) every non-zero page, so compaction keeps the whole answer.
    pub fn pins(&self) -> impl Iterator<Item = Key> + '_ {
        let auxiliary = self.tree_keys.iter().copied()
            .chain(self.pages.iter().copied().filter(|key| *key != Key::default()));
        let limit = if self.plant == PagesPlant::PagesNotPinned { 0 } else { usize::MAX };
        core::iter::once(self.root).chain(auxiliary.take(limit))
    }
}

/// The root as stored: its serial, its paging, and either inline page keys (flat, `bits <= 9`) or
/// 256-way radix leaf-shard keys (`bits > 9`).
pub struct Root<'a> {
    pub serial: Gen,
    pub bits: u8,
    pub bytes: u64,
    /// Flat page keys when `bits <= RADIX_FLAT_MAX_BITS`; empty in radix mode (`bits > RADIX_FLAT_MAX_BITS`).
    pub pages: SVec<'a, Key>,
    /// Leaf-shard keys when `bits > RADIX_FLAT_MAX_BITS` (`1 << (bits - RADIX_LEAF_BITS)` entries); empty in flat mode.
    pub page_shards: SVec<'a, Key>,
    /// Exact count of non-zero pages across this root.
    pub live_pages: u32,
    /// File membership and the digest of its standing plan, when every member has a row.
    pub files: SMap<'a, Name, Option<ContentId>>,
    /// The place of each source file of `files` the driver planned ([`FilePlace`]).
    pub places: SMap<'a, Name, FilePlace>,
    pub units: SVec<'a, Name>,
    pub findings: SMap<'a, Name, u32>,
    pub owed_tasks: SMap<'a, Name, Planned>,
    pub owed_cells: SMap<'a, CellId, Gen>,
    pub outlines: u32,
    /// Global chunked [`TaskTable`] (`BEXT`) chunk keys when [`Root::compact`] is true.
    pub task_chunks: SVec<'a, Key>,
    /// Whether this root's pages use compact `TaskTable` SoA `BEP7` encoding (`PAGE_FLAG_COMPACT`).
    pub compact: bool,
    /// Cached radix directory sub-record keys so incremental edits skip serializing unchanged sub-records.
    pub(crate) file_shards: [Key; FILE_SHARDS],
    pub(crate) places_key: Key,
    pub(crate) summary_key: Key,
}

impl Root<'_> {
    fn validate_geometry(&self) -> Result<(), PagesError> {
        if self.bits == 0 || self.bits > MOST_BITS {
            return Err(PagesError::Count { page: ROOT_PAGE, count: u32::from(self.bits) });
        }
        let slots = if self.is_radix() { self.page_shards.len() } else { self.pages.len() };
        let expected = if self.is_radix() { self.page_count() / RADIX_LEAF_PAGES } else { self.page_count() };
        if slots != expected {
            return Err(PagesError::Count { page: ROOT_PAGE, count: bep7::sat_u32(slots) });
        }
        Ok(())
    }

    /// Whether this root uses the 2-level 256-way radix tree (`bits > RADIX_FLAT_MAX_BITS`).
    pub fn is_radix(&self) -> bool {
        self.bits > RADIX_FLAT_MAX_BITS
    }

    /// Whether this root uses compact `TaskTable` SoA `BEP7` pages (`PAGE_FLAG_COMPACT`).
    pub fn is_compact(&self) -> bool {
        self.compact
    }

    /// Total page slots (`1 << bits`).
    pub fn page_count(&self) -> usize {
        1usize << self.bits.min(MOST_BITS)
    }

    /// The `(shard_index, slot_in_shard)` pair for page index `index` in radix mode.
    pub fn shard_of(index: usize) -> (usize, usize) {
        (index >> RADIX_LEAF_BITS, index & (RADIX_LEAF_PAGES - 1))
    }
}

fn put_id(out: &mut SVec<'_, u8>, id: &ContentId) {
    out.extend_from_slice(&id.0);
}

fn put_name(out: &mut SVec<'_, u8>, name: Name) {
    out.push(name.kind.wire_byte());
    put_id(out, &name.subject);
}

fn put_cell_id(out: &mut SVec<'_, u8>, id: &CellId) {
    put_name(out, id.of);
    out.extend_from_slice(&id.cell.0);
}

fn put_phase(out: &mut SVec<'_, u8>, phase: Phase) {
    out.push(phase.stage.wire_byte());
    out.extend_from_slice(&phase.wave.to_le_bytes());
}

fn row_is_indexed(row: &Row<'_>) -> bool {
    row.by_cell.iter().enumerate().any(|(i, &at)| i != usize::try_from(at).unwrap_or(usize::MAX))
}

fn put_flat_name(out: &mut CapVec<u8>, name: Name) using alloc: Alloc<'_> {
    out.push(name.kind.wire_byte());
    out.extend_from_slice(&name.subject.0);
}

fn put_row(out: &mut CapVec<u8>, name: Name, row: &Row<'_>, header: &Header) using alloc: Alloc<'_> {
    let indexed = row_is_indexed(row);
    put_flat_name(out, name);
    out.extend_from_slice(&row.key.0.0);
    out.push(row.phase.stage.wire_byte());
    out.extend_from_slice(&row.phase.wave.to_le_bytes());
    put_flat_name(out, row.file);
    out.extend_from_slice(&row.source.0);
    out.extend_from_slice(&row.out.0);
    out.extend_from_slice(&row.serial.0.to_le_bytes());
    out.extend_from_slice(&row.findings.to_le_bytes());
    // Preserve observation order. Canonically sorted reads are their own index.
    out.push(u8::from(row.inline) * INLINE | u8::from(row.failed) * FAILED | u8::from(indexed) * INDEXED);
    out.extend_from_slice(&header.defines.to_le_bytes());
    out.extend_from_slice(&header.reads.to_le_bytes());
    for (cell, digest) in row.defines.iter() {
        out.extend_from_slice(&cell.0);
        out.extend_from_slice(&digest.0);
    }
    for (id, digest) in row.reads.iter() {
        put_flat_name(out, id.of);
        out.extend_from_slice(&id.cell.0);
        out.extend_from_slice(&digest.0);
    }
    if indexed {
        for at in &row.by_cell { out.extend_from_slice(&at.to_le_bytes()); }
    }
}

/// A page being written during re-paging: zero-copy borrowed [`bep7::EntrySource`] entries plus
/// merged reader slices. Finished via [`PageBuf::finish_in`] into canonical `BEP7` bytes.
struct PageBuf<'p, 'm, 'a> {
    alloc: SharedAlloc<'a>,
    entries: [CapVec<bep7::EntrySource<'p, 'm>>; SECTIONS],
    merged_readers: CapVec<(CellId, &'p [Name], Option<&'p [ModBloom]>)>,
}

impl Drop for PageBuf<'_, '_, '_> {
    fn drop(&mut self) {
        let local = self.alloc.local();
        with alloc = local {
            for section in &mut self.entries {
                section.clear_and_free();
            }
            self.merged_readers.clear_and_free();
        }
    }
}

impl<'p, 'm, 'a> PageBuf<'p, 'm, 'a> {
    fn new_in(alloc: SharedAlloc<'a>) -> PageBuf<'p, 'm, 'a> {
        PageBuf {
            alloc,
            entries: core::array::from_fn(|_| CapVec::new()),
            merged_readers: CapVec::new(),
        }
    }

    /// Append a borrowed entry source into `section`.
    fn push_source(&mut self, section: usize, src: bep7::EntrySource<'p, 'm>) {
        let local = self.alloc.local();
        with alloc = local {
            if let Some(sec) = self.entries.get_mut(section) {
                sec.push(src);
            }
        };
    }

    /// Append a freshly merged reader list (sorted ascending by `CellId` across calls).
    fn push_merged_reader(&mut self, id: CellId, names: &'p [Name], blooms: Option<&'p [ModBloom]>) {
        with alloc = self.alloc.local() { self.merged_readers.push((id, names, blooms)) };
    }

    /// The page in its `BEP7` form: its head, start table, sorted dictionaries, and sections.
    /// `None` when it holds nothing (a root names no page there).
    fn finish_in<'out>(
        &self,
        bits: u8,
        index: u32,
        out_alloc: SharedAlloc<'out>,
    ) -> Result<Option<(SVec<'out, u8>, PageMetadata<'out>)>, PagesError> using alloc: Alloc<'_> {
        if self.merged_readers.is_empty() && self.entries.iter().all(|section| section.is_empty()) {
            return Ok(None);
        }
        let mut combined_readers = guarded_column(0, alloc);
        let [rows, cells, owed_cells, owed_tasks, files, causes, records, readers] = &self.entries;
        let base_readers = readers.as_slice();
        let readers_slice: &[bep7::EntrySource<'_, '_>] = if self.merged_readers.is_empty() {
            base_readers
        } else {
            combined_readers.reserve(base_readers.len().checked_add(self.merged_readers.len())
                .ok_or(PagesError::Total { page: index, field: "reader section" })?);
            let mut old_iter = base_readers.iter().copied().peekable();
            let mut new_iter = self.merged_readers.iter().copied().peekable();
            let old_key = |src: bep7::EntrySource<'_, '_>| -> Result<CellId, PagesError> {
                match src {
                    bep7::EntrySource::Existing { dicts, bytes, .. } => {
                        let mut reader = Rd { bytes, page: index, at: 0 };
                        dicts.cell_id(reader.u32()?).ok_or(PagesError::Total { page: index, field: "reader cell ID" })
                    }
                    bep7::EntrySource::ReadersNames { id, .. } | bep7::EntrySource::ReadersIds { id, .. } => Ok(id),
                    bep7::EntrySource::RowRef { .. } | bep7::EntrySource::CellVal { .. }
                    | bep7::EntrySource::OwedCellVal { .. } | bep7::EntrySource::OwedTaskVal { .. }
                    | bep7::EntrySource::FileFlat(_) | bep7::EntrySource::CauseVal { .. }
                    | bep7::EntrySource::RecordVal { .. } => Err(PagesError::Total { page: index, field: "reader section" }),
                }
            };
            loop {
                match (old_iter.peek().copied(), new_iter.peek().copied()) {
                    (None, None) => break,
                    (Some(old), None) => {
                        old_iter.next();
                        combined_readers.push(old);
                    }
                    (None, Some((id, names, blooms))) => {
                        new_iter.next();
                        combined_readers.push(bep7::EntrySource::ReadersNames { id, names, blooms });
                    }
                    (Some(old), Some((id, names, blooms))) => {
                        if old_key(old)? < id {
                            old_iter.next();
                            combined_readers.push(old);
                        } else {
                            new_iter.next();
                            combined_readers.push(bep7::EntrySource::ReadersNames { id, names, blooms });
                        }
                    }
                }
            }
            combined_readers.as_slice()
        };
        let slices: [&[bep7::EntrySource<'_, '_>]; SECTIONS] =
            [rows, cells, owed_cells, owed_tasks, files, causes, records, readers_slice];
        let (page, records) = bep7::encode_page_from_sources(bits, index, 0, None, slices, out_alloc)?;
        Ok(Some((page, records)))
    }
}

/// A bug the simulations plant to show their oracles catch it. Always `None` outside the tests.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PagesPlant {
    None,
    /// Each file's planned tasks are not stored: a task an edit removes from its file keeps its
    /// row after a restore.
    FilesDropped,
    /// The checkout's root names the answer's root and not its pages: compaction takes them.
    PagesNotPinned,
}

/// Executor results own their bytes and can outlive the jobs. A slot index alone
/// cannot distinguish a result retained from another encode. Never persist this ID.
pub(super) fn next_batch() -> Result<u64, PagesError> {
    use core::sync::atomic::{AtomicU64, Ordering};
    static NEXT: AtomicU64 = AtomicU64::new(0);
    NEXT.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(1))
        .map_err(|last| PagesError::BatchExhausted { last })
}

/// One independent encode unit of a whole-answer encode ([`encode_par`], [`encode_compact_par`]):
/// either one non-empty `BEP9` page (borrowing slices into its eight already-sorted sections) or
/// one `BEX2` [`crate::task_table::TaskChunk`] so page serialization, per-file plan digests,
/// `BEX2` chunk serialization, and BLAKE3 hashing all run in parallel across workers in one fan-out
/// with zero intermediate `PageBuf` copies (Rule 100).
pub struct WholePageJob<'k, 'm, 't> {
    batch: u64,
    kind: WholeJobKind<'k, 'm, 't>,
}

enum WholeJobKind<'k, 'm, 't> {
    Page(PageEncodeJob<'k, 'm, 't>),
    TaskChunk {
        chunk_idx: usize,
        old_key: Key,
        chunk: &'k crate::task_table::TaskChunk<'t>,
    },
}

struct PageEncodeJob<'k, 'm, 't> {
    index: u32,
    bits: u8,
    page_flags: u8,
    tasks: Option<&'k TaskTable<'t>>,
    /// True when `TaskTable` was freshly populated in strictly ascending `Name` and `CellId` order,
    /// so every already-sorted section is already in exact ascending `TaskId` / `CellNo` order.
    tasks_monotonic: bool,
    last_flat_key: Option<Key>,
    answer: &'k Answer<'m>,
    row_blooms_by_reader: &'k [(Name, CellId, ModBloom)],
    rows: &'k [(&'k Name, &'k Row<'m>)],
    cells: &'k [(&'k CellId, &'k (ContentId, Gen))],
    owed_cells: &'k [(&'k CellId, &'k Gen)],
    owed_tasks: &'k [(&'k Name, &'k Planned)],
    files: &'k [(&'k Name, &'k SVec<'m, Name>)],
    causes: &'k [(&'k Name, &'k (Gen, Cause))],
    records: &'k [(&'k Name, &'k Key)],
    readers: &'k [(&'k CellId, &'k [Name])],
}

/// The serialized and content-hashed result of one [`WholePageJob`].
pub struct WholePageBuilt<'a> {
    batch: u64,
    kind: WholeBuiltKind<'a>,
}

enum WholeBuiltKind<'a> {
    Page(Result<PageBuiltOut<'a>, PagesError>),
    TaskChunk {
        chunk_idx: usize,
        key: Key,
        bytes: SVec<'a, u8>,
        changed: bool,
    },
}

struct PageBuiltOut<'a> {
    index: u32,
    byte_len: u64,
    key: Key,
    bytes: SVec<'a, u8>,
    crc: Option<u32>,
    records: PageMetadata<'a>,
    changed: bool,
}

impl WholePageJob<'_, '_, '_> {
    /// Directly serialize this page or `BEX2` task chunk into one exact-sized buffer,
    /// compute per-file plan digests for any `FILES` entries on a page, and BLAKE3-hash it.
    pub fn run<'a>(&self, alloc: SharedAlloc<'a>) -> WholePageBuilt<'a> {
        self.run_in_with_crc(alloc, alloc, None::<fn(&[u8; 32], &[u8]) -> u32>)
    }

    /// [`WholePageJob::run`] with a separate reusable `scratch` allocator (such as a per-worker
    /// bump `Frame` reset between pages) so temporary dictionary tables never contend on the
    /// shared output allocator.
    pub fn run_in<'a, A: core::alloc::Allocator + Copy>(&self, alloc: SharedAlloc<'a>, scratch: A) -> WholePageBuilt<'a> {
        self.run_in_with_crc(alloc, scratch, None::<fn(&[u8; 32], &[u8]) -> u32>)
    }

    /// [`WholePageJob::run_in`] with an optional caller-supplied record checksum function
    /// `crc_fn(&key_bytes, &page_bytes)` run on the worker thread while `page` bytes are hot in
    /// L1/L2 cache (adding zero crate dependencies to `blaze-engine`).
    pub fn run_in_with_crc<'a, A: core::alloc::Allocator + Copy, C: Fn(&[u8; 32], &[u8]) -> u32>(
        &self,
        alloc: SharedAlloc<'a>,
        scratch: A,
        crc_fn: Option<C>,
    ) -> WholePageBuilt<'a> {
        match &self.kind {
            WholeJobKind::TaskChunk { chunk_idx, old_key, chunk } => {
                let (key, bytes) = match chunk.current_key() {
                    Some(key) if key == *old_key => (key, Vec::new_in(alloc)),
                    Some(_) | None => match chunk.encode(alloc) {
                        Ok(encoded) => encoded,
                        Err(error) => return WholePageBuilt { batch: self.batch, kind: WholeBuiltKind::Page(Err(error)) },
                    },
                };
                let changed = key != *old_key;
                let out_bytes = if changed { bytes } else { Vec::new_in(alloc) };
                WholePageBuilt {
                    batch: self.batch,
                    kind: WholeBuiltKind::TaskChunk {
                        chunk_idx: *chunk_idx,
                        key,
                        bytes: out_bytes,
                        changed,
                    },
                }
            }
            WholeJobKind::Page(page) => WholePageBuilt {
                batch: self.batch,
                kind: WholeBuiltKind::Page({
                    let local = Erased::new(scratch);
                    let out_alloc = alloc;
                    with alloc = local.handle() { page.run_in_with_crc(out_alloc, crc_fn) }
                }),
            },
        }
    }
}

// A read of an absent cell still needs a wakeup if the cell appears later.
fn validate_readers(answer: &Answer<'_>, name: Name, row: &Row<'_>, bits: u8) -> Result<(), PagesError> {
    for (id, _) in row.reads.iter() {
        if !answer.readers.get(id).is_some_and(|names| names.binary_search(&name).is_ok()) {
            return Err(PagesError::Total { page: readers_page_of(id, bits), field: "missing reverse edge" });
        }
    }
    Ok(())
}

// Whole encodes and exhaustive restores derive the standing plan from
// exactly the same row facts, in Name order even on compact pages.
fn append_file_plan(
    answer: &Answer<'_>,
    file: Name,
    names: &[Name],
    page: u32,
    bytes: &mut CapVec<u8>,
) -> Result<Option<ContentId>, PagesError> using alloc: Alloc<'_> {
    let count = PagesError::wire_u32(page, "file members", names.len())?;
    let size = PagesError::Total { page, field: "file members" };
    let additional = names.len().checked_mul(FILE_MEMBER).and_then(|n| n.checked_add(NAME + 4)).ok_or(size)?;
    bytes.try_reserve(additional).map_err(|why| PagesError::allocation(page, "file plan", why))?;
    let start = bytes.len();
    put_flat_name(bytes, file);
    bytes.extend_from_slice(&count.to_le_bytes());
    let mut standing = true;
    for &name in names {
        let claim = answer.rows.get(&name).and_then(|row| changes::claim(row, file, answer.owed_tasks.contains_key(&name)));
        standing &= claim.is_some();
        changes::put_member(bytes, name, claim);
    }
    let flat = bytes.get(start..).ok_or(size)?;
    Ok(standing.then(|| changes::file_digest(flat)))
}

impl PageEncodeJob<'_, '_, '_> {
    fn run_in_with_crc<'a, C: Fn(&[u8; 32], &[u8]) -> u32>(
        &self,
        out_alloc: SharedAlloc<'a>,
        crc_fn: Option<C>,
    ) -> Result<PageBuiltOut<'a>, PagesError> using alloc: Alloc<'_> {
        let is_compact = (self.page_flags & bep7::PAGE_FLAG_TASK_TABLE) != 0;
        let serial = self.answer.serial;
        if self.rows.iter().any(|&(_, row)| row.serial > serial)
            || self.cells.iter().any(|&(_, &(_, moved))| moved > serial)
            || self.owed_cells.iter().any(|&(_, &moved)| moved > serial)
            || self.causes.iter().any(|&(_, &(at, _))| at > serial)
        {
            return Err(PagesError::Total { page: self.index, field: "future generation" });
        }
        if self.owed_tasks.iter().any(|&(&name, plan)| name != plan.name) {
            return Err(PagesError::Total { page: self.index, field: "owed task name" });
        }
        for &(&name, row) in self.rows {
            validate_readers(self.answer, name, row, self.bits)?;
            // Compact rows discard observed digests. Never replace a stale
            // observation with a generation that would certify it on reopen.
            if is_compact && !self.answer.owed_tasks.contains_key(&name) {
                for (id, seen) in row.reads.iter() {
                    let (value, at) = self.answer.cells.get(id).copied().unwrap_or((blaze_drive::key::ABSENT, Gen(0)));
                    if *seen != value && at <= row.serial && !self.answer.owed_cells.contains_key(id) {
                        return Err(PagesError::Total { page: self.index, field: "stale compact observation" });
                    }
                }
            }
            for &(cell, digest) in row.defines.iter() {
                let id = CellId { of: name, cell };
                match self.answer.cells.get(&id) {
                    Some(&(value, _)) if value != digest => {
                        return Err(PagesError::Total { page: self.index, field: "cell definition digest" });
                    }
                    None if digest != blaze_drive::key::ABSENT && self.answer.readers.get(&id).is_some() => {
                        return Err(PagesError::Total { page: self.index, field: "missing cell generation" });
                    }
                    Some(_) | None => {}
                }
            }
        }
        let row_blooms = if self.row_blooms_by_reader.is_empty() {
            bep7::RowBlooms::None
        } else {
            bep7::RowBlooms::ByReader(self.row_blooms_by_reader)
        };

        // 1. Stage `FILES` flat slices into one contiguous scratch arena and compute per-file plan digests.
        let too_large = PagesError::Total { page: self.index, field: "file members" };
        let mut total_file_members = 0usize;
        for &(_, names) in self.files {
            total_file_members = total_file_members.checked_add(names.len()).ok_or(too_large)?;
        }
        // Reject unrepresentable pages before expanding each member into its flat staging form.
        let wire_members = total_file_members.checked_mul(bep7::FILE_MEMBER_V7).ok_or(too_large)?;
        let wire_len = self.files.len().checked_mul(bep7::IDX + 4)
            .and_then(|head| head.checked_add(wire_members)).ok_or(too_large)?;
        PagesError::wire_u32(self.index, "file bytes", wire_len)?;
        let staging_len = self.files.len().checked_mul(NAME + 4)
            .and_then(|head| head.checked_add(total_file_members.checked_mul(FILE_MEMBER)?))
            .filter(|&n| isize::try_from(n).is_ok()).ok_or(too_large)?;
        let mut file_digests = guarded_column(self.files.len(), out_alloc.local());
        let mut files_arena = crate::last::try_guarded_column(staging_len, alloc)
            .map_err(|why| PagesError::allocation(self.index, "file plan", why))?;
        let mut file_ranges = guarded_column(self.files.len(), alloc);
        for &(&file, names) in self.files {
            let start = files_arena.len();
            let digest = append_file_plan(self.answer, file, names, self.index, &mut files_arena)?;
            let end = files_arena.len();
            with alloc = out_alloc.local() { file_digests.push((file, digest)) };
            file_ranges.push((file, start, end));
        }

        // 2. Stage optional per-cell `ModBloom` columns into one contiguous scratch arena ONLY for
        // cells that actually have Bloom readers (zero bytes allocated/written otherwise).
        // Uses ONE `BTreeMap::range` probe per cell instead of `O(|edges| log |blooms|)` point probes!
        let mut blooms_arena = guarded_column(0, alloc);
        let mut reader_bloom_ranges = guarded_column(self.readers.len(), alloc);
        if self.answer.reader_blooms.is_empty() {
            for _ in 0..self.readers.len() {
                reader_bloom_ranges.push(None);
            }
        } else {
            let min_name = Name::new(Kind::Units, ContentId([0u8; 32]));
            for &(id, names) in self.readers {
                let mut cell_blooms = self.answer
                    .reader_blooms
                    .range((*id, min_name)..)
                    .take_while(|&(&(cid, _), _)| cid == *id)
                    .peekable();
                if cell_blooms.peek().is_some() {
                    let start = blooms_arena.len();
                    for &r in names.iter() {
                        while cell_blooms.peek().map_or(false, |&(&(_, bn), _)| bn < r) {
                            cell_blooms.next();
                        }
                        let bloom = if cell_blooms.peek().map_or(false, |&(&(_, bn), _)| bn == r) {
                            cell_blooms.next().map_or(ModBloom::ALL, |(_, &b)| b)
                        } else {
                            ModBloom::ALL
                        };
                        blooms_arena.push(bloom);
                    }
                    reader_bloom_ranges.push(Some((start, blooms_arena.len())));
                } else {
                    reader_bloom_ranges.push(None);
                }
            }
        }

        // 3. Assemble borrowed `EntrySource` slices (sorting by `(TaskId, Cell)` in compact mode).
        let mut sections = [
            guarded_column(self.rows.len(), alloc),
            guarded_column(self.cells.len(), alloc),
            guarded_column(self.owed_cells.len(), alloc),
            guarded_column(self.owed_tasks.len(), alloc),
            guarded_column(self.files.len(), alloc),
            guarded_column(self.causes.len(), alloc),
            guarded_column(self.records.len(), alloc),
            guarded_column(self.readers.len(), alloc),
        ];

        let invalid_order = PagesError::Total { page: self.index, field: "section order" };
        let blooms_at = |i: usize| {
            let range = *reader_bloom_ranges.get(i).ok_or(invalid_order)?;
            range.map(|(s, e)| blooms_arena.get(s..e).ok_or(invalid_order)).transpose()
        };
        let [rows, cells, owed_cells, owed_tasks, files, causes, records, readers] = &mut sections;
        if !is_compact || self.tasks_monotonic {
            for &(&name, row) in self.rows {
                rows.push(bep7::EntrySource::RowRef { name, row, blooms: row_blooms });
            }
            for &(id, &(digest, moved)) in self.cells {
                cells.push(bep7::EntrySource::CellVal { id: *id, digest, moved });
            }
            for &(id, &moved) in self.owed_cells {
                owed_cells.push(bep7::EntrySource::OwedCellVal { id: *id, moved });
            }
            for &(_, &planned) in self.owed_tasks {
                owed_tasks.push(bep7::EntrySource::OwedTaskVal { planned });
            }
            for &(_, start, end) in file_ranges.iter() {
                let flat = files_arena.get(start..end).ok_or(too_large)?;
                files.push(bep7::EntrySource::FileFlat(flat));
            }
            for &(&name, &(serial, cause)) in self.causes {
                causes.push(bep7::EntrySource::CauseVal { name, serial, cause });
            }
            for &(&name, &key) in self.records {
                records.push(bep7::EntrySource::RecordVal { name, key });
            }
            for (i, &(id, names)) in self.readers.iter().enumerate() {
                let blooms = blooms_at(i)?;
                readers.push(bep7::EntrySource::ReadersNames { id: *id, names, blooms });
            }
        } else {
            let missing_task = PagesError::Total { page: self.index, field: "task table" };
            let missing_cell = PagesError::Total { page: self.index, field: "cell table" };
            let t = self.tasks.ok_or(missing_task)?;
            let tid = |n: Name| t.id_of(n).map(|id| id.0).ok_or(missing_task);
            let cno = |c: &CellId| t.cell_no_of(c).map(|id| id.0).ok_or(missing_cell);
            let mut order_id = guarded_column(0, alloc);

            for (i, &(&name, _)) in self.rows.iter().enumerate() {
                order_id.push((tid(name)?, i));
            }
            order_id.sort_unstable_by_key(|&(k, _)| k);
            for &(_, i) in order_id.iter() {
                let &(&name, row) = self.rows.get(i).ok_or(invalid_order)?;
                rows.push(bep7::EntrySource::RowRef { name, row, blooms: row_blooms });
            }

            order_id.clear();
            for (i, &(id, _)) in self.cells.iter().enumerate() {
                order_id.push((cno(id)?, i));
            }
            order_id.sort_unstable_by_key(|&(k, _)| k);
            for &(_, i) in order_id.iter() {
                let &(id, &(digest, moved)) = self.cells.get(i).ok_or(invalid_order)?;
                cells.push(bep7::EntrySource::CellVal { id: *id, digest, moved });
            }

            order_id.clear();
            for (i, &(id, _)) in self.owed_cells.iter().enumerate() {
                order_id.push((cno(id)?, i));
            }
            order_id.sort_unstable_by_key(|&(k, _)| k);
            for &(_, i) in order_id.iter() {
                let &(id, &moved) = self.owed_cells.get(i).ok_or(invalid_order)?;
                owed_cells.push(bep7::EntrySource::OwedCellVal { id: *id, moved });
            }

            order_id.clear();
            for (i, &(&name, _)) in self.owed_tasks.iter().enumerate() {
                order_id.push((tid(name)?, i));
            }
            order_id.sort_unstable_by_key(|&(k, _)| k);
            for &(_, i) in order_id.iter() {
                let &(_, &planned) = self.owed_tasks.get(i).ok_or(invalid_order)?;
                owed_tasks.push(bep7::EntrySource::OwedTaskVal { planned });
            }

            order_id.clear();
            for (i, &(file, _, _)) in file_ranges.iter().enumerate() {
                order_id.push((tid(file)?, i));
            }
            order_id.sort_unstable_by_key(|&(k, _)| k);
            for &(_, i) in order_id.iter() {
                let &(_, start, end) = file_ranges.get(i).ok_or(too_large)?;
                let flat = files_arena.get(start..end).ok_or(too_large)?;
                files.push(bep7::EntrySource::FileFlat(flat));
            }

            order_id.clear();
            for (i, &(&name, _)) in self.causes.iter().enumerate() {
                order_id.push((tid(name)?, i));
            }
            order_id.sort_unstable_by_key(|&(k, _)| k);
            for &(_, i) in order_id.iter() {
                let &(&name, &(serial, cause)) = self.causes.get(i).ok_or(invalid_order)?;
                causes.push(bep7::EntrySource::CauseVal { name, serial, cause });
            }

            order_id.clear();
            for (i, &(&name, _)) in self.records.iter().enumerate() {
                order_id.push((tid(name)?, i));
            }
            order_id.sort_unstable_by_key(|&(k, _)| k);
            for &(_, i) in order_id.iter() {
                let &(&name, &key) = self.records.get(i).ok_or(invalid_order)?;
                records.push(bep7::EntrySource::RecordVal { name, key });
            }

            order_id.clear();
            for (i, &(id, _)) in self.readers.iter().enumerate() {
                order_id.push((cno(id)?, i));
            }
            order_id.sort_unstable_by_key(|&(k, _)| k);
            for &(_, i) in order_id.iter() {
                let &(id, names) = self.readers.get(i).ok_or(invalid_order)?;
                let blooms = blooms_at(i)?;
                readers.push(bep7::EntrySource::ReadersNames { id: *id, names, blooms });
            }
        }

        let [rows, cells, owed_cells, owed_tasks, files, causes, records, readers] = &sections;
        let slices: [&[bep7::EntrySource<'_, '_>]; SECTIONS] =
            [rows, cells, owed_cells, owed_tasks, files, causes, records, readers];
        let (page, built_records) =
            bep7::encode_page_from_sources(self.bits, self.index, self.page_flags, self.tasks, slices, out_alloc)?;

        let key = content_key(&page);
        let byte_len = PagesError::wire_value::<u64>(self.index, "page bytes", page.len())?;
        let changed = self.last_flat_key != Some(key);
        let crc = if changed { crc_fn.map(|f| f(&key.0.0, &page)) } else { None };
        let (bytes, mut records) = if changed {
            (page, built_records)
        } else {
            (Vec::new_in(out_alloc), PageMetadata::empty(out_alloc))
        };
        let empty = blaze_own::brand::replace_linear(&mut records.files, LinearGuard::dismiss(file_digests));
        empty.drop_with(out_alloc.local());
        Ok(PageBuiltOut { index: self.index, byte_len, key, bytes, crc, records, changed })
    }
}

/// Linear `O(|map| + |rows|)` sorted-key intersection between two strictly ascending `BTreeMap`
/// streams (`causes`/`records` joined against `answer.rows`), replacing `O(|map| log |rows|)`
/// B-tree point probes.
struct SortedJoinNames<'a, V, MIter, RIter> {
    map: MIter,
    rows: RIter,
    cur_row: Option<&'a Name>,
    started: bool,
    _marker: core::marker::PhantomData<&'a V>,
}

impl<'a, V: 'a, MIter, RIter> Iterator for SortedJoinNames<'a, V, MIter, RIter>
where
    MIter: Iterator<Item = (&'a Name, &'a V)>,
    RIter: Iterator<Item = &'a Name>,
{
    type Item = (&'a Name, &'a V);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        for (name, val) in self.map.by_ref() {
            if !self.started {
                self.started = true;
                self.cur_row = self.rows.next();
            }
            while let Some(row_name) = self.cur_row {
                match row_name.cmp(name) {
                    core::cmp::Ordering::Less => {
                        self.cur_row = self.rows.next();
                    }
                    core::cmp::Ordering::Equal => {
                        self.cur_row = self.rows.next();
                        return Some((name, val));
                    }
                    core::cmp::Ordering::Greater => break,
                }
            }
            if self.cur_row.is_none() {
                return None;
            }
        }
        None
    }
}

#[inline]
fn sorted_join_names<'a, V: 'a>(
    map: impl Iterator<Item = (&'a Name, &'a V)>,
    rows: impl Iterator<Item = &'a Name>,
) -> impl Iterator<Item = (&'a Name, &'a V)> {
    SortedJoinNames { map, rows, cur_row: None, started: false, _marker: core::marker::PhantomData }
}

/// Stable CSR partition of an already-sorted stream into `count` page buckets, preserving exact
/// ascending key order within every page while allocating only one flat `items` buffer plus
/// `count + 1` offsets (zero intermediate `tagged` buffer; zero allocations for empty sections).
struct Partitioned<'a, T> {
    alloc: SharedAlloc<'a>,
    items: CapVec<T>,
    offsets: CapVec<usize>,
}

impl<T> Drop for Partitioned<'_, T> {
    fn drop(&mut self) {
        with alloc = self.alloc.local() {
            self.items.clear_and_free();
            self.offsets.clear_and_free();
        }
    }
}

impl<'a, T> Partitioned<'a, T> {
    fn empty(alloc: SharedAlloc<'a>) -> Self {
        Self { alloc, items: CapVec::new(), offsets: CapVec::new() }
    }

    fn slice(&self, page: usize) -> &[T] {
        let start = self.offsets.get(page).copied().unwrap_or(0);
        let end = self.offsets.get(page + 1).copied().unwrap_or(start);
        self.items.get(start..end).unwrap_or(&[])
    }
}

/// Single-pass CSR partitioner: collects `(page, item)` once into a pre-sized temporary buffer
/// (avoiding redundant B-tree / `Readers` traversals and duplicate `readers_page_of` splitmix64
/// hashing), counts per-page bucket sizes in the same pass, and scatters sequentially into
/// exact-sized `items`.
fn partition_by_page<'a, T: Copy>(
    count: usize,
    iter: impl Iterator<Item = (u32, T)>,
    alloc: SharedAlloc<'a>,
) -> Partitioned<'a, T> {
    let mut result = Partitioned::empty(alloc);
    with alloc = alloc.local() { result.offsets.resize(count + 1, 0usize) };
    let counts = &mut result.offsets;
    let mut tagged = guarded_column(iter.size_hint().0, alloc.local());
    for (page, item) in iter {
        let p = usize::try_from(page).unwrap_or(0);
        if let Some(slot) = counts.get_mut(p + 1) {
            *slot += 1;
        }
        with alloc = alloc.local() { tagged.push((page, item)) };
    }
    let Some(&(_, init)) = tagged.first() else {
        return Partitioned::empty(alloc);
    };
    let mut sum = 0usize;
    for slot in counts.iter_mut() {
        sum += *slot;
        *slot = sum;
    }
    let mut cursors = guard_column(
        with alloc = alloc.local() { CapVec::from_slice(counts.get(..count).unwrap_or(&[])) },
        alloc.local(),
    );
    with alloc = alloc.local() { result.items.resize(tagged.len(), init) };
    let items = &mut result.items;
    for &(page, item) in tagged.iter() {
        let p = usize::try_from(page).unwrap_or(0);
        if let Some(cursor) = cursors.get_mut(p) {
            let at = *cursor;
            *cursor = at + 1;
            if let Some(dst) = items.get_mut(at) {
                *dst = item;
            }
        }
    }
    result
}

/// Two-pass CSR partitioner for cheap-to-iterate large sections (`CELLS`) whose page placement is
/// a 2-instruction bitshift: eliminates the intermediate `tagged` buffer (~84 MB on 3.5M cells).
fn partition_by_page_two_pass<'a, T: Copy, I>(
    count: usize,
    make_iter: impl Fn() -> I,
    alloc: SharedAlloc<'a>,
) -> Partitioned<'a, T>
where
    I: Iterator<Item = (u32, T)>,
{
    let mut result = Partitioned::empty(alloc);
    with alloc = alloc.local() { result.offsets.resize(count + 1, 0usize) };
    let counts = &mut result.offsets;
    let mut total = 0usize;
    let mut first: Option<T> = None;
    for (page, item) in make_iter() {
        if first.is_none() {
            first = Some(item);
        }
        let p = bep7::sat_usize(page);
        if let Some(slot) = counts.get_mut(p + 1) {
            *slot += 1;
        }
        total = total.saturating_add(1);
    }
    let Some(init) = first else {
        return Partitioned::empty(alloc);
    };
    let mut sum = 0usize;
    for slot in counts.iter_mut() {
        sum += *slot;
        *slot = sum;
    }
    let mut cursors = guard_column(
        with alloc = alloc.local() { CapVec::from_slice(counts.get(..count).unwrap_or(&[])) },
        alloc.local(),
    );
    with alloc = alloc.local() { result.items.resize(total, init) };
    let items = &mut result.items;
    for (page, item) in make_iter() {
        let p = bep7::sat_usize(page);
        if let Some(cursor) = cursors.get_mut(p) {
            let at = *cursor;
            *cursor = at + 1;
            if let Some(dst) = items.get_mut(at) {
                *dst = item;
            }
        }
    }
    result
}

/// Minimum edge count before parallel sharded scanning activates for `row.reads` or `readers`.
const SCAN_PAR_MIN: usize = 16_384;
/// Target edges per parallel scan shard (caps shard count at [`MAX_SCAN_SHARDS`]).
const SCAN_TARGET_EDGES: usize = 131_072;
/// Maximum parallel scan shards for `row.reads` or `readers`.
const MAX_SCAN_SHARDS: usize = 64;
/// L2-resident direct-mapped cache size (power of two) for confirmed-known `CellId`s / `Name`s
/// during parallel shard verification.
const CELL_CACHE_LEN: usize = 1usize << 12;
const CELL_CACHE_MASK: usize = CELL_CACHE_LEN - 1;
const NAME_CACHE_LEN: usize = 1usize << 12;
const NAME_CACHE_MASK: usize = NAME_CACHE_LEN - 1;

#[inline(always)]
fn cell_cache_slot(cid: &CellId) -> usize {
    let [s0, s1, ..] = cid.of.subject.0;
    let [c0, c1, ..] = cid.cell.0;
    let a = u16::from_le_bytes([s0, s1]);
    let b = u16::from_le_bytes([c0, c1]);
    let k = u16::from(cid.of.kind.wire_byte());
    usize::from(a ^ b.rotate_left(5) ^ k) & CELL_CACHE_MASK
}

#[inline(always)]
fn name_cache_slot(name: &Name) -> usize {
    let [s0, s1, ..] = name.subject.0;
    let a = u16::from_le_bytes([s0, s1]);
    let k = u16::from(name.kind.wire_byte());
    usize::from(a ^ k.rotate_left(7)) & NAME_CACHE_MASK
}

/// Linear 3-way sorted-stream deduplicating merge (pass `core::iter::empty()` for a 2-way merge).
fn merge_3_sorted<T: Copy + Ord>(
    mut a: impl Iterator<Item = T>,
    mut b: impl Iterator<Item = T>,
    mut c: impl Iterator<Item = T>,
    mut visit: impl FnMut(T),
) {
    let mut pa = a.next();
    let mut pb = b.next();
    let mut pc = c.next();
    let mut last: Option<T> = None;
    loop {
        let min = match (pa, pb, pc) {
            (None, None, None) => break,
            (Some(x), None, None) | (None, Some(x), None) | (None, None, Some(x)) => x,
            (Some(x), Some(y), None) | (Some(x), None, Some(y)) | (None, Some(x), Some(y)) => x.min(y),
            (Some(x), Some(y), Some(z)) => x.min(y).min(z),
        };
        if pa == Some(min) {
            pa = a.next();
        }
        if pb == Some(min) {
            pb = b.next();
        }
        if pc == Some(min) {
            pc = c.next();
        }
        if last != Some(min) {
            last = Some(min);
            visit(min);
        }
    }
}

/// Splits a strictly ascending weighted key stream into at most `shard_count` disjoint inclusive
/// `(lo, hi)` ranges balanced by cumulative weight.
fn split_weighted_ranges<'a, K: Copy>(
    items: impl Iterator<Item = (K, usize)>,
    total_weight: usize,
    shard_count: usize,
    alloc: SharedAlloc<'a>,
) -> impl core::ops::Deref<Target = CapVec<(K, K)>> {
    let mut shards = guarded_column(shard_count, alloc.local());
    let target = (total_weight / shard_count.max(1)).max(1);
    let mut cur_lo: Option<K> = None;
    let mut cur_hi: Option<K> = None;
    let mut cur_weight = 0usize;
    for (key, weight) in items {
        match cur_lo {
            None => {
                cur_lo = Some(key);
                cur_hi = Some(key);
                cur_weight = weight;
            }
            Some(lo) => {
                if cur_weight >= target && shards.len() + 1 < shard_count {
                    if let Some(hi) = cur_hi {
                        with alloc = alloc.local() { shards.push((lo, hi)) };
                    }
                    cur_lo = Some(key);
                    cur_hi = Some(key);
                    cur_weight = weight;
                } else {
                    cur_hi = Some(key);
                    cur_weight = cur_weight.saturating_add(weight);
                }
            }
        }
    }
    if let (Some(lo), Some(hi)) = (cur_lo, cur_hi) {
        with alloc = alloc.local() { shards.push((lo, hi)) };
    }
    shards
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum PartitionJobKind {
    Section { section: usize, bits: u8, count: usize },
    CollectBaseNames,
    CollectBaseCells,
    ScanRowReads { range: Option<(Name, Name)> },
    ScanReaders { range: Option<(CellId, CellId)> },
}

/// One independent pre-page job of a whole-answer encode ([`encode_par`], [`encode_compact_par`]):
/// either partitioning one of the eight sections (`ROWS`, `CELLS`, `OWED_CELLS`, `OWED_TASKS`,
/// `FILES`, `CAUSES`, `RECORDS`, or `READERS`) into CSR page buckets, or collecting/verifying
/// canonical `TaskTable` names and cells in parallel across worker threads while producing
/// bit-identical output to serial [`encode`] / [`encode_compact`] (Rule 25).
pub struct PartitionJob<'k, 'm> {
    kept: &'k Kept<'m>,
    kind: PartitionJobKind,
}

enum PartitionedSection<'k, 'm, 'a> {
    Rows(Partitioned<'a, (&'k Name, &'k Row<'m>)>),
    Cells(Partitioned<'a, (&'k CellId, &'k (ContentId, Gen))>),
    OwedCells(Partitioned<'a, (&'k CellId, &'k Gen)>),
    OwedTasks(Partitioned<'a, (&'k Name, &'k Planned)>),
    Files(Partitioned<'a, (&'k Name, &'k SVec<'m, Name>)>),
    Causes(Partitioned<'a, (&'k Name, &'k (Gen, Cause))>),
    Records(Partitioned<'a, (&'k Name, &'k Key)>),
    Readers(Partitioned<'a, (&'k CellId, &'k [Name])>),
    BaseNames(Collected<'k, 'a>),
    BaseCells(Collected<'k, 'a>),
    ScanExtra(Collected<'k, 'a>),
}

// Worker results may be allocated by a different grant from the coordinator's.
struct Collected<'k, 'a> {
    alloc: SharedAlloc<'a>,
    names: CapVec<&'k Name>,
    cells: CapVec<&'k CellId>,
    extra_names: CapVec<Name>,
    extra_cells: CapVec<CellId>,
}

impl<'k, 'a> Collected<'k, 'a> {
    fn empty(alloc: SharedAlloc<'a>) -> Self {
        Self {
            alloc,
            names: CapVec::new(),
            cells: CapVec::new(),
            extra_names: CapVec::new(),
            extra_cells: CapVec::new(),
        }
    }

    fn append_extra(&mut self, from: &Self) {
        with alloc = self.alloc.local() {
            self.extra_names.extend_from_slice(&from.extra_names);
            self.extra_cells.extend_from_slice(&from.extra_cells);
        }
    }
}

impl Drop for Collected<'_, '_> {
    fn drop(&mut self) {
        with alloc = self.alloc.local() {
            self.names.clear_and_free();
            self.cells.clear_and_free();
            self.extra_names.clear_and_free();
            self.extra_cells.clear_and_free();
        }
    }
}

/// The partitioned CSR page buckets or collected `TaskTable` name/cell slice produced by one [`PartitionJob`].
pub struct PartitionBuilt<'k, 'm, 'a> {
    kept: &'k Kept<'m>,
    job: PartitionJobKind,
    section: PartitionedSection<'k, 'm, 'a>,
}

impl<'k, 'm> PartitionJob<'k, 'm> {
    /// Execute this partitioning or name/cell collection job in `alloc`.
    pub fn run<'a>(&self, alloc: SharedAlloc<'a>) -> PartitionBuilt<'k, 'm, 'a> {
        let answer = &self.kept.answer;
        let section = match self.kind {
            PartitionJobKind::Section { section, bits, count } => match section {
                ROWS => PartitionedSection::Rows(partition_by_page(
                    count,
                    answer.rows.iter().map(|(name, row)| (content_page_of(*name, bits), (name, row))),
                    alloc,
                )),
                CELLS => PartitionedSection::Cells(if answer.cells.len() >= SCAN_PAR_MIN {
                    partition_by_page_two_pass(
                        count,
                        || answer.cells.iter().map(|(id, val)| (content_page_of(id.of, bits), (id, val))),
                        alloc,
                    )
                } else {
                    partition_by_page(
                        count,
                        answer.cells.iter().map(|(id, val)| (content_page_of(id.of, bits), (id, val))),
                        alloc,
                    )
                }),
                OWED_CELLS => PartitionedSection::OwedCells(partition_by_page(
                    count,
                    answer.owed_cells.iter().map(|(id, moved)| (content_page_of(id.of, bits), (id, moved))),
                    alloc,
                )),
                OWED_TASKS => PartitionedSection::OwedTasks(partition_by_page(
                    count,
                    answer.owed_tasks.iter().map(|(name, planned)| (content_page_of(*name, bits), (name, planned))),
                    alloc,
                )),
                FILES => PartitionedSection::Files(partition_by_page(
                    count,
                    answer.by_file.iter().map(|(file, names)| (content_page_of(*file, bits), (file, names))),
                    alloc,
                )),
                CAUSES => PartitionedSection::Causes(partition_by_page(
                    count,
                    sorted_join_names(self.kept.causes.iter(), answer.rows.keys())
                        .map(|(name, cause)| (content_page_of(*name, bits), (name, cause))),
                    alloc,
                )),
                RECORDS => PartitionedSection::Records(partition_by_page(
                    count,
                    sorted_join_names(self.kept.records.iter(), answer.rows.keys())
                        .map(|(name, key)| (content_page_of(*name, bits), (name, key))),
                    alloc,
                )),
                _ => PartitionedSection::Readers(partition_by_page(
                    count,
                    answer.readers.iter().map(|(id, names)| (readers_page_of(id, bits), (id, names))),
                    alloc,
                )),
            },
            PartitionJobKind::CollectBaseNames => {
                let est = answer
                    .rows
                    .len()
                    .saturating_add(answer.by_file.len())
                    .saturating_add(answer.owed_tasks.len());
                let mut data = Collected::empty(alloc);
                with alloc = alloc.local() { data.names.reserve_exact(est) };
                merge_3_sorted(
                    answer.rows.keys(),
                    answer.by_file.keys(),
                    answer.owed_tasks.keys(),
                    |n| with alloc = alloc.local() { data.names.push(n) },
                );
                for plan in answer.owed_tasks.values() {
                    if !answer.by_file.contains_key(&plan.file) {
                        with alloc = alloc.local() { data.extra_names.push(plan.file) };
                    }
                }
                for members in answer.by_file.values() {
                    for &m in members.iter() {
                        if !answer.rows.contains_key(&m) {
                            with alloc = alloc.local() { data.extra_names.push(m) };
                        }
                    }
                }
                PartitionedSection::BaseNames(data)
            }
            PartitionJobKind::CollectBaseCells => {
                let est_cells = answer.cells.len().max(answer.readers.len()).saturating_add(answer.owed_cells.len());
                let mut data = Collected::empty(alloc);
                with alloc = alloc.local() {
                    data.cells.reserve_exact(est_cells);
                    data.names.reserve_exact(answer.rows.len());
                }
                let mut last_owner: Option<&'k Name> = None;
                merge_3_sorted(
                    answer.cells.keys(),
                    answer.owed_cells.keys(),
                    answer.readers.iter().map(|(id, _)| id),
                    |cid| {
                        with alloc = alloc.local() { data.cells.push(cid) };
                        if last_owner != Some(&cid.of) {
                            last_owner = Some(&cid.of);
                            with alloc = alloc.local() { data.names.push(&cid.of) };
                        }
                    },
                );
                for (_, &(_, cause)) in sorted_join_names(self.kept.causes.iter(), answer.rows.keys()) {
                    let Cause::ReadMoved { read, .. } = cause else { continue };
                    if !answer.cells.contains_key(&read)
                        && !answer.owed_cells.contains_key(&read)
                        && answer.readers.get(&read).is_none()
                    {
                        with alloc = alloc.local() { data.extra_cells.push(read) };
                        with alloc = alloc.local() { data.extra_names.push(read.of) };
                    }
                }
                PartitionedSection::BaseCells(data)
            }
            PartitionJobKind::ScanRowReads { range } => {
                let mut data = Collected::empty(alloc);
                let mut cell_cache = range.map(|_| {
                    guard_column(with alloc = alloc.local() { CapVec::from_elem(None, CELL_CACHE_LEN) }, alloc.local())
                });
                let mut last_file: Option<Name> = None;
                let mut last_cell: Option<CellId> = None;
                let has_owed = !answer.owed_cells.is_empty();
                let mut visit_row = |row: &Row<'m>| {
                    if last_file != Some(row.file) {
                        last_file = Some(row.file);
                        if !answer.by_file.contains_key(&row.file) {
                            with alloc = alloc.local() { data.extra_names.push(row.file) };
                        }
                    }
                    for &(cid, _) in row.reads.iter() {
                        if let Some(cache) = cell_cache.as_mut() {
                            let slot = cell_cache_slot(&cid);
                            if cache.get(slot).copied().flatten() == Some(cid) {
                                continue;
                            }
                            if answer.cells.contains_key(&cid)
                                || answer.readers.get(&cid).is_some()
                                || (has_owed && answer.owed_cells.contains_key(&cid))
                            {
                                if let Some(entry) = cache.get_mut(slot) {
                                    *entry = Some(cid);
                                }
                                continue;
                            }
                        } else if last_cell == Some(cid) {
                            continue;
                        } else if answer.cells.contains_key(&cid)
                            || answer.readers.get(&cid).is_some()
                            || (has_owed && answer.owed_cells.contains_key(&cid))
                        {
                            last_cell = Some(cid);
                            continue;
                        }
                        with alloc = alloc.local() { data.extra_cells.push(cid) };
                        with alloc = alloc.local() { data.extra_names.push(cid.of) };
                    }
                };
                match range {
                    Some((lo, hi)) => {
                        for (_, row) in answer.rows.range(lo..=hi) {
                            visit_row(row);
                        }
                    }
                    None => {
                        for row in answer.rows.values() {
                            visit_row(row);
                        }
                    }
                }
                PartitionedSection::ScanExtra(data)
            }
            PartitionJobKind::ScanReaders { range } => {
                let mut data = Collected::empty(alloc);
                let mut name_cache = range.map(|_| {
                    guard_column(with alloc = alloc.local() { CapVec::from_elem(None, NAME_CACHE_LEN) }, alloc.local())
                });
                let mut last_name: Option<Name> = None;
                let mut visit_readers = |readers: &[Name]| {
                    for &r in readers.iter() {
                        if let Some(cache) = name_cache.as_mut() {
                            let slot = name_cache_slot(&r);
                            if cache.get(slot).copied().flatten() == Some(r) {
                                continue;
                            }
                            if answer.rows.contains_key(&r) {
                                if let Some(entry) = cache.get_mut(slot) {
                                    *entry = Some(r);
                                }
                                continue;
                            }
                        } else if last_name == Some(r) {
                            continue;
                        } else if answer.rows.contains_key(&r) {
                            last_name = Some(r);
                            continue;
                        }
                        with alloc = alloc.local() { data.extra_names.push(r) };
                    }
                };
                match range {
                    Some((lo, hi)) => {
                        for (_, readers) in answer.readers.range(lo..=hi) {
                            visit_readers(readers);
                        }
                    }
                    None => {
                        for (_, readers) in answer.readers.iter() {
                            visit_readers(readers);
                        }
                    }
                }
                PartitionedSection::ScanExtra(data)
            }
        };
        PartitionBuilt { kept: self.kept, job: self.kind, section }
    }
}

/// Output of [`encode_par`]: the canonical [`Encoded`] answer plus optional worker-computed
/// record CRCs (`page_crcs[i]` matches `encoded.puts[i]` for `i < encoded.task_puts`).
pub struct EncodedPar<'a> {
    pub encoded: Encoded<'a>,
    pub page_crcs: SVec<'a, Option<u32>>,
}

fn verify_partition_jobs<'k, 'm>(
    part_jobs: &mut [PartitionJob<'k, 'm>],
    built_parts: &mut [PartitionBuilt<'k, 'm, '_>],
) -> Result<(), PagesError> {
    // Both scan kinds return ScanExtra, so the ranges must travel with their results.
    if part_jobs.first().map_or(false, |first| built_parts.iter().any(|part| !core::ptr::eq(part.kept, first.kept))) {
        return Err(PagesError::Total { page: ROOT_PAGE, field: "completed partition jobs" });
    }
    if !built_parts.iter().map(|p| p.job).eq(part_jobs.iter().map(|j| j.kind)) {
        part_jobs.sort_unstable_by_key(|j| j.kind);
        built_parts.sort_unstable_by_key(|p| p.job);
        if !built_parts.iter().map(|p| p.job).eq(part_jobs.iter().map(|j| j.kind)) {
            return Err(PagesError::Total { page: ROOT_PAGE, field: "completed partition jobs" });
        }
    }
    Ok(())
}

fn verify_page_jobs(
    jobs: &[WholePageJob<'_, '_, '_>],
    built: &[WholePageBuilt<'_>],
    count: usize,
    chunk_count: Option<usize>,
    alloc: SharedAlloc<'_>,
) -> Result<(), PagesError> {
    let field = if chunk_count.is_some() { "completed page or task chunk jobs" } else { "completed page jobs" };
    let incomplete = PagesError::Total { page: ROOT_PAGE, field };
    if built.len() != jobs.len() {
        return Err(incomplete);
    }
    // Sparse page numbers and dense task chunk numbers are distinct namespaces.
    let mut pages = guard_column(with alloc = alloc.local() { CapVec::from_elem(false, count) }, alloc.local());
    let mut chunks = guard_column(with alloc = alloc.local() { CapVec::from_elem(false, chunk_count.unwrap_or(0)) }, alloc.local());
    for job in jobs {
        let pending = match &job.kind {
            WholeJobKind::Page(p) => pages.get_mut(PagesError::wire_index(ROOT_PAGE, p.index)?),
            WholeJobKind::TaskChunk { chunk_idx, .. } => chunks.get_mut(*chunk_idx),
        }.ok_or(incomplete)?;
        if core::mem::replace(pending, true) {
            return Err(incomplete);
        }
    }
    let mut failure: Option<PagesError> = None;
    for result in built.iter() {
        if jobs.first().map(|job| job.batch) != Some(result.batch) {
            return Err(incomplete);
        }
        let pending = match &result.kind {
            WholeBuiltKind::Page(Err(error)) => {
                failure = Some(failure.map_or(*error, |prior| prior.min(*error)));
                continue;
            }
            WholeBuiltKind::Page(Ok(p)) => pages.get_mut(PagesError::wire_index(ROOT_PAGE, p.index)?),
            WholeBuiltKind::TaskChunk { chunk_idx, .. } => chunks.get_mut(*chunk_idx),
        };
        if !pending.map_or(false, core::mem::take) {
            return Err(incomplete);
        }
    }
    match failure {
        Some(error) => Err(error),
        None => Ok(()),
    }
}

fn run_parts_serial<'k, 'm, 'a>(jobs: &[PartitionJob<'k, 'm>], alloc: SharedAlloc<'a>) -> SVec<'a, PartitionBuilt<'k, 'm, 'a>> {
    let mut out = Vec::with_capacity_in(jobs.len(), alloc);
    for job in jobs {
        out.push(job.run(alloc));
    }
    out
}

fn run_whole_serial<'a>(jobs: &[WholePageJob<'_, '_, '_>], alloc: SharedAlloc<'a>) -> SVec<'a, WholePageBuilt<'a>> {
    let mut out = Vec::with_capacity_in(jobs.len(), alloc);
    for job in jobs {
        out.push(job.run(alloc));
    }
    out
}

/// Interns every unique `Name` (strictly ascending) and every unique `(TaskId, Cell)` (strictly
/// ascending) collected during the parallel pre-page phase into `tasks` with zero hash-dedup
/// scratch tables and zero cell sort on cold builds (Rule 25).
///
/// Returns `true` when `tasks` started empty (`!old_had_tasks && !old_had_cells`), guaranteeing
/// that `TaskId` is strictly monotonic with `Name` and `CellNo` is strictly monotonic with
/// `CellId` so `PageEncodeJob` can skip all per-page `TaskId`/`CellNo` re-sorting!
fn intern_from_collected<'k, 'a>(
    tasks: &mut crate::task_table::TaskEdit<'_, '_>,
    names: Collected<'k, 'a>,
    mut cells: Collected<'k, 'a>,
    mut extras: Collected<'k, 'a>,
    alloc: SharedAlloc<'a>,
) -> Result<bool, PagesError> {
    let base_names = &names.names;
    let cell_owners = &cells.names;
    let base_cells = &cells.cells;
    let extra_names = &mut extras.extra_names;
    let extra_cells = &mut extras.extra_cells;
    let old_had_tasks = tasks.table().total_slots() > 0;
    let old_had_cells = tasks.table().cell_count() > 0;
    let monotonic = !old_had_tasks && !old_had_cells;
    if !extra_names.is_empty() {
        extra_names.sort_unstable();
        extra_names.dedup();
    }
    let est_names = base_names.len().saturating_add(extra_names.len());
    let mut names_to_intern = guarded_column(est_names, alloc.local());
    merge_3_sorted(
        base_names.iter().copied(),
        cell_owners.iter().copied(),
        extra_names.iter(),
        |&n| {
            if !old_had_tasks || tasks.table().id_of(n).is_none() {
                with alloc = alloc.local() { names_to_intern.push(n) };
            }
        },
    );
    drop(names);
    with alloc = cells.alloc.local() { cells.names.clear_and_free() };
    with alloc = extras.alloc.local() { extras.extra_names.clear_and_free() };
    tasks.intern_sorted_names(&names_to_intern)?;
    drop(names_to_intern);

    if !extra_cells.is_empty() {
        extra_cells.sort_unstable();
        extra_cells.dedup();
    }
    if monotonic && extra_cells.is_empty() {
        // Cold fast path: `TaskId` is strictly monotonic with `Name` and `base_cells` is already
        // strictly ascending and deduplicated by `(Name, Cell)` — O(N + M) two-pointer chunk fill
        // with zero copy, zero sort, zero `id_of` probes, and zero SwissTable construction!
        tasks.intern_cold_sorted_cell_ids(base_cells)?;
        return Ok(true);
    }

    let mut last_of: Option<(Name, crate::task_table::TaskId)> = None;
    let est_cells = base_cells.len().saturating_add(extra_cells.len());
    let mut cells_to_intern = guarded_column(est_cells, alloc.local());
    merge_3_sorted(
        base_cells.iter().copied(),
        extra_cells.iter(),
        core::iter::empty(),
        |&cid| {
            let of = match last_of {
                Some((pn, ptid)) if pn == cid.of => ptid,
                Some(_) | None => {
                    let Some(tid) = tasks.table().id_of(cid.of) else { return };
                    last_of = Some((cid.of, tid));
                    tid
                }
            };
            if old_had_cells && tasks.table().cell_no_of_parts(of, cid.cell).is_some() {
                return;
            }
            with alloc = alloc.local() { cells_to_intern.push((of, cid.cell)) };
        },
    );
    if old_had_tasks {
        cells_to_intern.sort_unstable();
    }
    tasks.intern_sorted_cells(&cells_to_intern)?;
    Ok(monotonic)
}

/// Computes canonical paging `bits` and total `row.reads` count in one linear pass over `kept`.
fn estimate_whole_bits(
    kept: &Kept<'_>,
    last: Option<&Root<'_>>,
    forced_bits: Option<u8>,
    compact: bool,
    files_kept: bool,
) -> (u8, usize) {
    let answer = &kept.answer;
    let mut total_row_reads = 0usize;
    let mut content_bytes = 0u64;
    for row in answer.rows.values() {
        total_row_reads = total_row_reads.saturating_add(row.reads.len());
        if forced_bits.is_none() {
            content_bytes = content_bytes.saturating_add(bep7::estimate_row_v7(row.defines.len(), row.reads.len(), compact));
        }
    }
    let bits = match forced_bits {
        Some(bits) => bits.clamp(1, MOST_BITS),
        None => {
            let cell_w = if compact { bep7::CELL_ENTRY_V7_COMPACT } else { bep7::CELL_ENTRY_V7_FULL + bep7::DICT_CELL };
            let owed_cell_w = if compact { bep7::OWED_CELL_V7 } else { bep7::OWED_CELL_V7 + bep7::DICT_CELL };
            let task_w = bep7::OWED_TASK_V7 + if compact { 0 } else { NAME };
            let fixed = cell_w.saturating_mul(answer.cells.len())
                .saturating_add(owed_cell_w.saturating_mul(answer.owed_cells.len()))
                .saturating_add(task_w.saturating_mul(answer.owed_tasks.len()));
            content_bytes = content_bytes.saturating_add(bep7::sat_u64(fixed));
            for names in answer.by_file.values().filter(|_| files_kept) {
                let f = bep7::FILE_MEMBER_V7.saturating_mul(names.len())
                    .saturating_add(if compact { 8 } else { NAME + 4 });
                content_bytes = content_bytes.saturating_add(bep7::sat_u64(f));
            }
            // Linear `O(|causes| + |records| + |rows|)` sorted merge instead of B-tree point probes.
            let cause_bytes: usize = sorted_join_names(kept.causes.iter(), answer.rows.keys())
                .map(|(_, &(_, cause))| bep7::cause_len_v7(cause))
                .fold(0, usize::saturating_add);
            let rec_bytes = (bep7::RECORD_V7 + ID)
                .saturating_mul(sorted_join_names(kept.records.iter(), answer.rows.keys()).count());
            content_bytes = content_bytes.saturating_add(bep7::sat_u64(cause_bytes.saturating_add(rec_bytes)));
            let edge_w = if compact { 2u64 } else { bep7::sat_u64(bep7::IDX) };
            let reader_head_w = if compact {
                bep7::sat_u64(bep7::READER_HEAD_V8_DELTA)
            } else {
                bep7::sat_u64(bep7::READER_HEAD_V7)
            };
            let reader_bytes = reader_head_w
                .saturating_mul(bep7::sat_u64(answer.readers.len()))
                .saturating_add(edge_w.saturating_mul(bep7::sat_u64(answer.readers.edges())))
                .saturating_add(
                    bep7::sat_u64(bep7::SPARSE_BLOOM_ENTRY)
                        .saturating_mul(bep7::sat_u64(answer.reader_blooms.len())),
                );
            if compact {
                bits_kept_compact(content_bytes, reader_bytes, last.map(|root| root.bits))
            } else {
                bits_kept_partitioned(content_bytes.saturating_add(reader_bytes), last.map(|root| root.bits))
            }
        }
    };
    (bits, total_row_reads)
}

// Jobs and their results contain borrows and ordinary Rust owners. The guard
// drops unconsumed jobs on early return and releases the backing allocation.
fn job_buffer<J>(capacity: usize, alloc: SharedAlloc<'_>) -> LinearGuard<CapVec<J>, impl FnOnce(CapVec<J>)> {
    let local = alloc.local();
    LinearGuard::new(with alloc = local { CapVec::with_capacity(capacity) }, move |v: CapVec<J>| v.drop_with(local))
}

/// Reorders weighted jobs so heaviest jobs are distributed evenly across binary-split subtrees
/// (bit-reversal placement of descending-weight order) preventing tail stragglers in divide-and-conquer
/// parallel pools while keeping output order independent of job order (Rule 100).
fn balance_weighted_jobs<J>(
    mut weighted: LinearGuard<CapVec<(u64, J)>, impl FnOnce(CapVec<(u64, J)>)>,
    alloc: SharedAlloc<'_>,
) -> LinearGuard<CapVec<J>, impl FnOnce(CapVec<J>)> {
    let n = weighted.len();
    let mut out = job_buffer(n, alloc);
    if n >= 16 {
        let mut ranked = job_buffer(n, alloc);
        while let Some((weight, job)) = weighted.pop() {
            with alloc = alloc.local() { ranked.push((weight, weighted.len(), job)) };
        }
        // Pop heaviest first, with the lowest original index winning ties.
        ranked.sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| b.1.cmp(&a.1)));
        while let Some((_, _, job)) = ranked.pop() {
            let slot = bep7::sat_u64(weighted.len().reverse_bits());
            with alloc = alloc.local() { weighted.push((slot, job)) };
        }
        weighted.sort_unstable_by_key(|&(slot, _)| core::cmp::Reverse(slot));
    } else {
        weighted.reverse();
    }
    while let Some((_, job)) = weighted.pop() {
        with alloc = alloc.local() { out.push(job) };
    }
    out
}

/// `kept` encoded in compact `BER7` + `BEP7` `TaskTable` SoA form (`PAGE_FLAG_COMPACT`):
/// - Eliminates 100% of 33-byte `Name` duplication across all content & `READERS` pages via global
///   chunked `BEXT` [`TaskTable`] chunks (4,096 tasks/chunk).
/// - Generation-checked canonically sorted `ROWS.reads` (`4 B/read`, optional sparse `bloom_runs`).
/// - 16-byte BLAKE3 digest prefix + `moved_at: Gen` inline in `CELLS`.
/// - Contiguous SoA `READERS` (`&[TaskId]` + optional parallel `&[ModBloom]`).
pub fn encode_compact<'a>(
    kept: &Kept<'_>,
    tasks: &mut TaskTable<'_>,
    last: Option<&Root<'_>>,
    alloc: SharedAlloc<'a>,
) -> Result<Encoded<'a>, PagesError> {
    encode_compact_inner(kept, tasks, last, None, PagesPlant::None, alloc)
}

/// Whether a whole-answer compact encode of `kept` over `last` keeps `last`'s exact compact
/// paging geometry (`bits` and `compact == true`), so cloning `last`'s [`TaskTable`] preserves
/// existing `TaskId`s and avoids rewriting unchanged pages on `Phases` saves.
pub fn reuses_compact_paging(kept: &Kept<'_>, last: Option<&Root<'_>>) -> bool {
    let Some(root) = last else { return false };
    if !root.compact {
        return false;
    }
    let (bits, _) = estimate_whole_bits(kept, Some(root), None, true, true);
    bits == root.bits
}

/// [`encode_compact`] with caller-supplied parallel executors for pre-page partitioning +
/// sharded name/cell collection (`run_parts`) and `BEP9` page + `BEX2` task-chunk encoding
/// (`run_pages`), keeping output byte-for-byte identical to serial [`encode_compact`] (Rule 25).
/// When `last` uses 2-level radix paging (`bits > RADIX_FLAT_MAX_BITS`), `get_radix` reads dirty
/// old radix leaf shards so unchanged pages inside dirty shards are never rewritten.
#[expect(clippy::too_many_arguments, reason = "parallel compact whole-answer encoder with radix shard lookup")]
pub fn encode_compact_par<'k, 'm, 't, 'a, 'g, G, FP, F>(
    kept: &'k Kept<'m>,
    tasks: &'k mut TaskTable<'t>,
    last: Option<&Root<'_>>,
    get_radix: G,
    alloc: SharedAlloc<'a>,
    run_parts: FP,
    run_pages: F,
) -> Result<EncodedPar<'a>, PagesError>
where
    G: FnMut(Key) -> Got<'g>,
    FP: FnOnce(&[PartitionJob<'k, 'm>]) -> SVec<'a, PartitionBuilt<'k, 'm, 'a>>,
    F: FnOnce(&[WholePageJob<'_, '_, '_>]) -> SVec<'a, WholePageBuilt<'a>>,
{
    encode_compact_with(kept, tasks, last, None, PagesPlant::None, get_radix, alloc, run_parts, run_pages)
}

/// [`encode_compact`] at an explicit `bits` count (clamped to `1..=MOST_BITS`), for testing
/// compact flat and 2-level radix roots at arbitrary paging depths.
pub fn encode_compact_at_bits<'a>(
    kept: &Kept<'_>,
    tasks: &mut TaskTable<'_>,
    bits: u8,
    alloc: SharedAlloc<'a>,
) -> Result<Encoded<'a>, PagesError> {
    encode_compact_inner(
        kept,
        tasks,
        None,
        Some(bits.clamp(1, MOST_BITS)),
        PagesPlant::None,
        alloc,
    )
}

fn encode_compact_inner<'a>(
    kept: &Kept<'_>,
    tasks: &mut TaskTable<'_>,
    last: Option<&Root<'_>>,
    forced_bits: Option<u8>,
    plant: PagesPlant,
    alloc: SharedAlloc<'a>,
) -> Result<Encoded<'a>, PagesError> {
    encode_compact_with(
        kept,
        tasks,
        last,
        forced_bits,
        plant,
        |_| None,
        alloc,
        |jobs| run_parts_serial(jobs, alloc),
        |jobs| run_whole_serial(jobs, alloc),
    )
    .map(|out| out.encoded)
}

#[expect(clippy::too_many_arguments, reason = "unified compact whole-answer encoder shared by serial and parallel paths")]
fn encode_compact_with<'k, 'm, 't, 'a, 'g, G, FP, F>(
    kept: &'k Kept<'m>,
    tasks: &'k mut TaskTable<'t>,
    last: Option<&Root<'_>>,
    forced_bits: Option<u8>,
    plant: PagesPlant,
    get_radix: G,
    alloc: SharedAlloc<'a>,
    run_parts: FP,
    run_pages: F,
) -> Result<EncodedPar<'a>, PagesError>
where
    G: FnMut(Key) -> Got<'g>,
    FP: FnOnce(&[PartitionJob<'k, 'm>]) -> SVec<'a, PartitionBuilt<'k, 'm, 'a>>,
    F: FnOnce(&[WholePageJob<'_, '_, '_>]) -> SVec<'a, WholePageBuilt<'a>>,
{
    let answer = kept.whole_answer()?;
    let files_kept = plant != PagesPlant::FilesDropped;
    let (bits, total_row_reads) = estimate_whole_bits(kept, last, forced_bits, true, files_kept);
    let count = 1usize << bits;

    // Fan out CSR section partitioning AND parallel name/cell collection + edge verification in
    // ONE barrier-free `run_parts` wave, balanced across binary-split subtrees (Rule 100).
    let mut weighted_parts = job_buffer(SECTIONS + 2 + MAX_SCAN_SHARDS * 2, alloc);
    let cells_w = bep7::sat_u64(answer.cells.len()).max(1);
    let readers_w = bep7::sat_u64(answer.readers.len()).max(1);
    let rows_w = bep7::sat_u64(answer.rows.len()).max(1);
    let candidates: [(usize, bool, u64); SECTIONS] = [
        (CELLS, !answer.cells.is_empty(), cells_w.saturating_mul(16)),
        (READERS, !answer.readers.is_empty(), readers_w.saturating_mul(16)),
        (ROWS, !answer.rows.is_empty(), rows_w.saturating_mul(8)),
        (CAUSES, !kept.causes.is_empty() && !answer.rows.is_empty(), bep7::sat_u64(kept.causes.len()).saturating_mul(4)),
        (RECORDS, !kept.records.is_empty() && !answer.rows.is_empty(), bep7::sat_u64(kept.records.len()).saturating_mul(4)),
        (FILES, files_kept && !answer.by_file.is_empty(), bep7::sat_u64(answer.by_file.len()).saturating_mul(4)),
        (OWED_CELLS, !answer.owed_cells.is_empty(), bep7::sat_u64(answer.owed_cells.len()).saturating_mul(4)),
        (OWED_TASKS, !answer.owed_tasks.is_empty(), bep7::sat_u64(answer.owed_tasks.len()).saturating_mul(4)),
    ];
    with alloc = alloc.local() { weighted_parts.push((
        cells_w.saturating_add(readers_w).saturating_mul(12),
        PartitionJob { kept, kind: PartitionJobKind::CollectBaseCells },
    )) };
    with alloc = alloc.local() { weighted_parts.push((
        rows_w.saturating_mul(6),
        PartitionJob { kept, kind: PartitionJobKind::CollectBaseNames },
    )) };
    for (section, non_empty, w) in candidates {
        if non_empty {
            with alloc = alloc.local() { weighted_parts.push((
                w.max(1),
                PartitionJob { kept, kind: PartitionJobKind::Section { section, bits, count } },
            )) };
        }
    }
    if !answer.readers.is_empty() {
        let edges = answer.readers.edges();
        if edges < SCAN_PAR_MIN {
            with alloc = alloc.local() { weighted_parts.push((
                bep7::sat_u64(edges).max(1),
                PartitionJob { kept, kind: PartitionJobKind::ScanReaders { range: None } },
            )) };
        } else {
            let shard_count = (edges / SCAN_TARGET_EDGES).clamp(2, MAX_SCAN_SHARDS);
            let total_w = edges.saturating_add(answer.readers.len());
            let per_shard_w = bep7::sat_u64(total_w / shard_count).max(1);
            let ranges = split_weighted_ranges(
                answer.readers.iter().map(|(&id, names)| (id, names.len().saturating_add(1))),
                total_w,
                shard_count,
                alloc,
            );
            for &(lo, hi) in ranges.iter() {
                with alloc = alloc.local() { weighted_parts.push((
                    per_shard_w,
                    PartitionJob { kept, kind: PartitionJobKind::ScanReaders { range: Some((lo, hi)) } },
                )) };
            }
        }
    }
    if !answer.rows.is_empty() {
        if total_row_reads < SCAN_PAR_MIN {
            with alloc = alloc.local() { weighted_parts.push((
                bep7::sat_u64(total_row_reads).max(1),
                PartitionJob { kept, kind: PartitionJobKind::ScanRowReads { range: None } },
            )) };
        } else {
            let shard_count = (total_row_reads / SCAN_TARGET_EDGES).clamp(2, MAX_SCAN_SHARDS);
            let total_w = total_row_reads.saturating_add(answer.rows.len());
            let per_shard_w = bep7::sat_u64(total_w / shard_count).max(1);
            let ranges = split_weighted_ranges(
                answer.rows.iter().map(|(&name, row)| (name, row.reads.len().saturating_add(1))),
                total_w,
                shard_count,
                alloc,
            );
            for &(lo, hi) in ranges.iter() {
                with alloc = alloc.local() { weighted_parts.push((
                    per_shard_w,
                    PartitionJob { kept, kind: PartitionJobKind::ScanRowReads { range: Some((lo, hi)) } },
                )) };
            }
        }
    }

    let mut part_jobs = balance_weighted_jobs(weighted_parts, alloc);
    let mut built_parts = run_parts(&part_jobs);
    verify_partition_jobs(&mut part_jobs, &mut built_parts)?;
    drop(part_jobs);

    let mut sections = SectionParts::empty(alloc);
    let mut names = Collected::empty(alloc);
    let mut cells = Collected::empty(alloc);
    let mut extras = Collected::empty(alloc);

    for one in built_parts {
        match one.section {
            PartitionedSection::Rows(p) => sections.rows = p,
            PartitionedSection::Cells(p) => sections.cells = p,
            PartitionedSection::OwedCells(p) => sections.owed_cells = p,
            PartitionedSection::OwedTasks(p) => sections.owed_tasks = p,
            PartitionedSection::Files(p) => sections.files = p,
            PartitionedSection::Causes(p) => sections.causes = p,
            PartitionedSection::Records(p) => sections.records = p,
            PartitionedSection::Readers(p) => sections.readers = p,
            PartitionedSection::BaseNames(data) => {
                extras.append_extra(&data);
                names = data;
            }
            PartitionedSection::BaseCells(data) => {
                extras.append_extra(&data);
                cells = data;
            }
            PartitionedSection::ScanExtra(data) => extras.append_extra(&data),
        }
    }

    let mut staged = tasks.edit()?;
    let tasks_monotonic = intern_from_collected(&mut staged, names, cells, extras, alloc)?;
    let out = encode_after_parts(
        kept,
        last,
        bits,
        PAGE_FLAG_COMPACT,
        Some(staged.table()),
        tasks_monotonic,
        sections,
        plant,
        get_radix,
        alloc,
        |jobs| {
            let built = run_pages(jobs);
            verify_page_jobs(jobs, &built, count, Some(staged.table().chunk_count()), alloc)?;
            Ok(built)
        },
    )?;
    staged.commit(&out.encoded.task_chunks)?;
    Ok(out)
}

struct SectionParts<'k, 'm, 'a> {
    rows: Partitioned<'a, (&'k Name, &'k Row<'m>)>,
    cells: Partitioned<'a, (&'k CellId, &'k (ContentId, Gen))>,
    owed_cells: Partitioned<'a, (&'k CellId, &'k Gen)>,
    owed_tasks: Partitioned<'a, (&'k Name, &'k Planned)>,
    files: Partitioned<'a, (&'k Name, &'k SVec<'m, Name>)>,
    causes: Partitioned<'a, (&'k Name, &'k (Gen, Cause))>,
    records: Partitioned<'a, (&'k Name, &'k Key)>,
    readers: Partitioned<'a, (&'k CellId, &'k [Name])>,
}

impl<'k, 'm, 'a> SectionParts<'k, 'm, 'a> {
    fn empty(alloc: SharedAlloc<'a>) -> Self {
        Self {
            rows: Partitioned::empty(alloc),
            cells: Partitioned::empty(alloc),
            owed_cells: Partitioned::empty(alloc),
            owed_tasks: Partitioned::empty(alloc),
            files: Partitioned::empty(alloc),
            causes: Partitioned::empty(alloc),
            records: Partitioned::empty(alloc),
            readers: Partitioned::empty(alloc),
        }
    }
}

/// `kept` as pages of about [`PAGE_BYTES`], paged as the last
/// root was while its bits still fit ([`bits_kept`]); `last` is that root, whose pages
/// are not put again. A partial or invalid answer returns its encoding error.
pub fn encode<'a>(kept: &Kept<'_>, last: Option<&Root<'_>>, alloc: SharedAlloc<'a>) -> Result<Encoded<'a>, PagesError> {
    let result = try_encode_par(
        kept, last, |_| None, alloc,
        |jobs| run_parts_serial(jobs, alloc),
        |jobs| run_whole_serial(jobs, alloc),
    )?;
    Ok(result.encoded)
}

/// [`encode`] with caller-supplied executors for both the 8 independent [`PartitionJob`]s and
/// the independent [`WholePageJob`]s so a multi-threaded driver can partition all sections,
/// serialize pages, compute per-file plan digests, BLAKE3-hash, and CRC-32C-checksum every
/// non-empty page in parallel while producing output byte-for-byte identical to serial [`encode`]
/// (Rule 25).
///
/// Panics on a delta, a stored-backed answer, invalid page data or incorrect executor results.
/// Use [`try_encode_par`] to handle these errors.
pub fn encode_par<'k, 'm, 'a, 'g, G, FP, F>(
    kept: &'k Kept<'m>,
    last: Option<&Root<'_>>,
    get_radix: G,
    alloc: SharedAlloc<'a>,
    run_parts: FP,
    run_pages: F,
) -> EncodedPar<'a>
where
    G: FnMut(Key) -> Got<'g>,
    FP: FnOnce(&[PartitionJob<'k, 'm>]) -> SVec<'a, PartitionBuilt<'k, 'm, 'a>>,
    F: FnOnce(&[WholePageJob<'_, '_, '_>]) -> SVec<'a, WholePageBuilt<'a>>,
{
    require_whole_answer(try_encode_par(kept, last, get_radix, alloc, run_parts, run_pages))
}

// The infallible entry points require a complete answer. No empty or partial
// encoding is safe to publish as a substitute when that precondition fails.
fn require_whole_answer<'a>(result: Result<EncodedPar<'a>, PagesError>) -> EncodedPar<'a> {
    match result {
        Ok(encoded) => encoded,
        Err(error) => panic!("whole-answer encoding failed. Use try_encode_par for details or encode_changes_compact or encode_changes_radix for deltas: {error:?}"),
    }
}

/// Like [`encode_par`], returning [`PagesError::Base`] for a delta or stored-backed answer
/// before any partition, page or radix callback runs. Returns [`PagesError::Total`]
/// if an executor fails to return each scheduled job exactly once.
pub fn try_encode_par<'k, 'm, 'a, 'g, G, FP, F>(
    kept: &'k Kept<'m>,
    last: Option<&Root<'_>>,
    get_radix: G,
    alloc: SharedAlloc<'a>,
    run_parts: FP,
    run_pages: F,
) -> Result<EncodedPar<'a>, PagesError>
where
    G: FnMut(Key) -> Got<'g>,
    FP: FnOnce(&[PartitionJob<'k, 'm>]) -> SVec<'a, PartitionBuilt<'k, 'm, 'a>>,
    F: FnOnce(&[WholePageJob<'_, '_, '_>]) -> SVec<'a, WholePageBuilt<'a>>,
{
    encode_inner(
        kept,
        last,
        None,
        0,
        PagesPlant::None,
        get_radix,
        alloc,
        run_parts,
        run_pages,
    )
}

/// `kept` encoded at an explicit `bits` count (clamped to `1..=MOST_BITS`), primarily for testing
/// large-paging radix trees (`bits = 10..=16`) without allocating gigabytes of synthetic rows.
pub fn encode_at_bits<'a>(kept: &Kept<'_>, bits: u8, alloc: SharedAlloc<'a>) -> Encoded<'a> {
    require_whole_answer(encode_inner(
        kept,
        None,
        Some(bits.clamp(1, MOST_BITS)),
        0,
        PagesPlant::None,
        |_| None,
        alloc,
        |jobs| run_parts_serial(jobs, alloc),
        |jobs| run_whole_serial(jobs, alloc),
    )).encoded
}

/// [`encode`] with a planted bug ([`PagesPlant`]).
pub fn encode_planted<'a>(kept: &Kept<'_>, last: Option<&Root<'_>>, plant: PagesPlant, alloc: SharedAlloc<'a>) -> Encoded<'a> {
    require_whole_answer(encode_inner(
        kept,
        last,
        None,
        0,
        plant,
        |_| None,
        alloc,
        |jobs| run_parts_serial(jobs, alloc),
        |jobs| run_whole_serial(jobs, alloc),
    )).encoded
}

#[expect(clippy::too_many_arguments, reason = "self-contained whole-answer BEP9 encoder")]
fn encode_inner<'k, 'm, 'a, 'g, G, FP, F>(
    kept: &'k Kept<'m>,
    last: Option<&Root<'_>>,
    forced_bits: Option<u8>,
    page_flags: u8,
    plant: PagesPlant,
    get_radix: G,
    alloc: SharedAlloc<'a>,
    run_parts: FP,
    run_pages: F,
) -> Result<EncodedPar<'a>, PagesError>
where
    G: FnMut(Key) -> Got<'g>,
    FP: FnOnce(&[PartitionJob<'k, 'm>]) -> SVec<'a, PartitionBuilt<'k, 'm, 'a>>,
    F: FnOnce(&[WholePageJob<'_, '_, '_>]) -> SVec<'a, WholePageBuilt<'a>>,
{
    let answer = kept.whole_answer()?;
    let files_kept = plant != PagesPlant::FilesDropped;
    let (bits, _) = estimate_whole_bits(kept, last, forced_bits, false, files_kept);
    let count = 1usize << bits;
    let mut part_jobs = job_buffer(SECTIONS, alloc);
    let candidates: [(usize, bool); SECTIONS] = [
        (READERS, !answer.readers.is_empty()),
        (ROWS, !answer.rows.is_empty()),
        (CELLS, !answer.cells.is_empty()),
        (CAUSES, !kept.causes.is_empty() && !answer.rows.is_empty()),
        (RECORDS, !kept.records.is_empty() && !answer.rows.is_empty()),
        (FILES, files_kept && !answer.by_file.is_empty()),
        (OWED_CELLS, !answer.owed_cells.is_empty()),
        (OWED_TASKS, !answer.owed_tasks.is_empty()),
    ];
    for (section, non_empty) in candidates {
        if non_empty {
            with alloc = alloc.local() { part_jobs.push(PartitionJob { kept, kind: PartitionJobKind::Section { section, bits, count } }) };
        }
    }
    let mut built_parts = run_parts(&part_jobs);
    verify_partition_jobs(&mut part_jobs, &mut built_parts)?;
    drop(part_jobs);

    let mut sections = SectionParts::empty(alloc);
    for one in built_parts {
        match one.section {
            PartitionedSection::Rows(p) => sections.rows = p,
            PartitionedSection::Cells(p) => sections.cells = p,
            PartitionedSection::OwedCells(p) => sections.owed_cells = p,
            PartitionedSection::OwedTasks(p) => sections.owed_tasks = p,
            PartitionedSection::Files(p) => sections.files = p,
            PartitionedSection::Causes(p) => sections.causes = p,
            PartitionedSection::Records(p) => sections.records = p,
            PartitionedSection::Readers(p) => sections.readers = p,
            PartitionedSection::BaseNames (_)
            | PartitionedSection::BaseCells (_)
            | PartitionedSection::ScanExtra (_) => {}
        }
    }
    encode_after_parts(
        kept,
        last,
        bits,
        page_flags,
        None,
        false,
        sections,
        plant,
        get_radix,
        alloc,
        |jobs| {
            let built = run_pages(jobs);
            verify_page_jobs(jobs, &built, count, None, alloc)?;
            Ok(built)
        },
    )
}

#[expect(clippy::too_many_arguments, reason = "whole-answer BEP9 page & BEX2 chunk encoder")]
fn encode_after_parts<'k, 'm, 't, 'a, 'g, G, F>(
    kept: &'k Kept<'m>,
    last: Option<&Root<'_>>,
    bits: u8,
    page_flags: u8,
    tasks: Option<&TaskTable<'t>>,
    tasks_monotonic: bool,
    sections: SectionParts<'k, 'm, 'a>,
    plant: PagesPlant,
    mut get_radix: G,
    alloc: SharedAlloc<'a>,
    run_pages: F,
) -> Result<EncodedPar<'a>, PagesError>
where
    G: FnMut(Key) -> Got<'g>,
    F: FnOnce(&[WholePageJob<'_, '_, '_>]) -> Result<SVec<'a, WholePageBuilt<'a>>, PagesError>,
{
    let answer = &kept.answer;
    let compact = (page_flags & bep7::PAGE_FLAG_TASK_TABLE) != 0;
    let files_kept = plant != PagesPlant::FilesDropped;
    if files_kept && answer.rows.iter().any(|(name, row)| {
        !row.inline && !answer.by_file.get(&row.file).map_or(false, |members| members.binary_search(name).is_ok())
    }) {
        return Err(PagesError::Total { page: ROOT_PAGE, field: "non-inline row missing from file" });
    }
    let count = 1usize << bits;

    let mut row_blooms_by_reader = guarded_column(answer.reader_blooms.len(), alloc.local());
    for (&(cid, reader), &bloom) in answer.reader_blooms.iter() {
        with alloc = alloc.local() { row_blooms_by_reader.push((reader, cid, bloom)) };
    }
    row_blooms_by_reader.sort_unstable_by_key(|&(reader, cid, _)| (reader, cid));

    let same_paging = last.filter(|root| root.bits == bits && root.compact == compact);
    if let Some(root) = same_paging {
        root.validate_geometry()?;
    }
    let bad_index = PagesError::Total { page: ROOT_PAGE, field: "page index" };
    let bad_size = PagesError::Total { page: ROOT_PAGE, field: "page bytes" };
    let batch = next_batch()?;
    let radix_same_paging = bits > RADIX_FLAT_MAX_BITS && same_paging.is_some();
    let chunk_jobs_count = tasks.map_or(0, TaskTable::chunk_count);
    let mut weighted_jobs = job_buffer(count.min(4096).saturating_add(chunk_jobs_count), alloc);

    if let Some(t) = tasks {
        // A successful encode can still be abandoned before the store commits.
        // Only the last published root proves that a chunk is already durable.
        let old_keys: &[Key] = last.map_or(&[], |root| root.task_chunks.as_slice());
        for (chunk_idx, chunk) in t.chunks().iter().enumerate() {
            let old_key = old_keys.get(chunk_idx).copied().unwrap_or_default();
            let weight = bep7::sat_u64(
                chunk.count().saturating_mul(33).saturating_add(chunk.cell_count().saturating_mul(20)),
            )
            .max(1);
            with alloc = alloc.local() { weighted_jobs.push((
                weight,
                WholePageJob {
                    batch,
                    kind: WholeJobKind::TaskChunk { chunk_idx, old_key, chunk },
                },
            )) };
        }
    }

    for index in 0..count {
        let rows = sections.rows.slice(index);
        let cells = sections.cells.slice(index);
        let owed_cells = sections.owed_cells.slice(index);
        let owed_tasks = sections.owed_tasks.slice(index);
        let files = sections.files.slice(index);
        let causes = sections.causes.slice(index);
        let records = sections.records.slice(index);
        let readers = sections.readers.slice(index);
        if rows.is_empty()
            && cells.is_empty()
            && owed_cells.is_empty()
            && owed_tasks.is_empty()
            && files.is_empty()
            && causes.is_empty()
            && records.is_empty()
            && readers.is_empty()
        {
            continue;
        }
        let last_flat_key = if radix_same_paging {
            None
        } else {
            same_paging.and_then(|root| root.pages.get(index).copied())
        };
        let row_reads_w = rows.iter().map(|&(_, r)| r.reads.len()).fold(0, usize::saturating_add);
        let reader_edges_w = readers.iter().map(|&(_, ns)| ns.len()).fold(0, usize::saturating_add);
        let weight = bep7::sat_u64(
            row_reads_w
                .saturating_mul(4)
                .saturating_add(reader_edges_w.saturating_mul(4))
                .saturating_add(cells.len().saturating_mul(32))
                .saturating_add(rows.len().saturating_mul(128))
                .saturating_add(files.len().saturating_mul(64)),
        )
        .max(1);
        with alloc = alloc.local() { weighted_jobs.push((
            weight,
            WholePageJob {
                batch,
                kind: WholeJobKind::Page(PageEncodeJob {
                    index: PagesError::wire_u32(ROOT_PAGE, "page index", index)?,
                    bits,
                    page_flags,
                    tasks,
                    tasks_monotonic,
                    last_flat_key,
                    answer,
                    row_blooms_by_reader: row_blooms_by_reader.as_slice(),
                    rows,
                    cells,
                    owed_cells,
                    owed_tasks,
                    files,
                    causes,
                    records,
                    readers,
                }),
            },
        )) };
    }

    let jobs = balance_weighted_jobs(weighted_jobs, alloc);
    let built_all = run_pages(&jobs)?;
    drop(jobs);
    drop(sections);

    let mut built = job_buffer(built_all.len().saturating_sub(chunk_jobs_count), alloc);
    let mut built_chunks = job_buffer(chunk_jobs_count, alloc);
    for one in built_all {
        match one.kind {
            WholeBuiltKind::Page(p) => with alloc = alloc.local() { built.push(p?) },
            WholeBuiltKind::TaskChunk { chunk_idx, key, bytes, changed } => {
                with alloc = alloc.local() { built_chunks.push((chunk_idx, key, bytes, changed)) };
            }
        }
    }

    // Guarantee deterministic ascending page-index and chunk-index order regardless of worker completion order (Rule 25).
    if !built.windows(2).all(|pair| pair.first().map(|a| a.index) < pair.get(1).map(|b| b.index)) {
        built.sort_unstable_by_key(|one| one.index);
    }
    let mut task_chunks = Vec::with_capacity_in(built_chunks.len(), alloc);
    let mut chunk_puts = job_buffer(built_chunks.len(), alloc);
    if tasks.is_some() {
        if !built_chunks.windows(2).all(|pair| pair.first().map(|a| a.0) < pair.get(1).map(|b| b.0)) {
            built_chunks.sort_unstable_by_key(|one| one.0);
        }
        built_chunks.reverse();
        while let Some((_, key, bytes, changed)) = built_chunks.pop() {
            task_chunks.push(key);
            if changed {
                with alloc = alloc.local() { chunk_puts.push((key, bytes)) };
            }
        }
    }

    let mut directory = changes::directory(kept, alloc)?;
    let mut pages: SVec<'a, Key> = Vec::from_elem_in(Key::default(), count, alloc);
    let mut puts: SVec<'a, (Key, SVec<'a, u8>)> = Vec::new_in(alloc);
    let mut page_crcs: SVec<'a, Option<u32>> = Vec::new_in(alloc);
    let mut records = RecordIndex::new_in(0, alloc);
    let mut bytes = 0u64;
    let mut live_pages = 0u32;

    let mut page_deltas: Option<SVec<'a, PageDelta>> = None;

    if radix_same_paging {
        for one in built.iter_mut() {
            let idx = PagesError::wire_index(ROOT_PAGE, one.index)?;
            *pages.get_mut(idx).ok_or(bad_index)? = one.key;
            bytes = bytes.checked_add(one.byte_len).ok_or(bad_size)?;
            live_pages = live_pages.saturating_add(1);
            for &(file, digest) in one.records.files.iter() {
                directory.files.insert(file, digest);
            }
        }
        let shard_count = 1usize << (bits - RADIX_LEAF_BITS);
        let mut shard_unchanged = guarded_column(shard_count, alloc.local());
        let mut old_shards = job_buffer(shard_count, alloc);
        let mut all_old_shards_known = true;
        for shard_idx in 0..shard_count {
            let from = shard_idx * RADIX_LEAF_PAGES;
            let to = from + RADIX_LEAF_PAGES;
            let shard_u32 = PagesError::wire_u32(ROOT_PAGE, "page index", shard_idx)?;
            let slice = pages.get(from..to).ok_or(bad_index)?;
            let old_shard_key = same_paging
                .and_then(|r| r.page_shards.get(shard_idx).copied())
                .ok_or(bad_index)?;
            let unchanged = match changes::encode_radix_shard(bits, shard_u32, slice, alloc)? {
                Some((shard_key, _)) => old_shard_key == shard_key,
                None => old_shard_key == Key::default(),
            };
            with alloc = alloc.local() { shard_unchanged.push(unchanged) };
            if unchanged || old_shard_key == Key::default() {
                with alloc = alloc.local() { old_shards.push(None) };
            } else {
                // Serial callers need no old shard. A supplied record, however,
                // must authenticate before it can inform the delta proof.
                match get_radix(old_shard_key) {
                    Some(record) => {
                        let sealed = requested(Some(record), old_shard_key, ROOT_PAGE)?;
                        let shard = decode_radix_shard(sealed, shard_u32, bits, alloc)?;
                        with alloc = alloc.local() { old_shards.push(Some(shard)) };
                    }
                    None => {
                        all_old_shards_known = false;
                        with alloc = alloc.local() { old_shards.push(None) };
                    }
                }
            }
        }
        built.reverse();
        while let Some(one) = built.pop() {
            let (shard_idx, slot) = Root::shard_of(PagesError::wire_index(ROOT_PAGE, one.index)?);
            let unchanged = *shard_unchanged.get(shard_idx).ok_or(bad_index)?
                || old_shards
                    .get(shard_idx)
                    .and_then(Option::as_ref)
                    .and_then(|shard| shard.keys.get(slot)) == Some(&one.key);
            if !unchanged {
                records.push(one.key, one.records);
                puts.push((one.key, one.bytes));
                page_crcs.push(one.crc);
            }
        }
        if all_old_shards_known {
            let mut deltas = Vec::new_in(alloc);
            for shard_idx in 0..shard_count {
                if *shard_unchanged.get(shard_idx).ok_or(bad_index)? {
                    continue;
                }
                let from = shard_idx * RADIX_LEAF_PAGES;
                let old_keys = old_shards.get(shard_idx).and_then(Option::as_ref);
                for slot in 0..RADIX_LEAF_PAGES {
                    let old = match old_keys {
                        Some(shard) => *shard.keys.get(slot).ok_or(bad_index)?,
                        None => Key::default(),
                    };
                    let new = *pages.get(from + slot).ok_or(bad_index)?;
                    if old != new {
                        deltas.push(PageDelta {
                            index: PagesError::wire_u32(ROOT_PAGE, "page index", from + slot)?,
                            old,
                            new,
                        });
                    }
                }
            }
            page_deltas = Some(deltas);
        }
    } else {
        built.reverse();
        while let Some(one) = built.pop() {
            let idx = PagesError::wire_index(ROOT_PAGE, one.index)?;
            *pages.get_mut(idx).ok_or(bad_index)? = one.key;
            bytes = bytes.checked_add(one.byte_len).ok_or(bad_size)?;
            live_pages = live_pages.saturating_add(1);
            for &(file, digest) in one.records.files.iter() {
                directory.files.insert(file, digest);
            }
            if one.changed {
                records.push(one.key, one.records);
                puts.push((one.key, one.bytes));
                page_crcs.push(one.crc);
            }
        }
    }
    let task_puts = PagesError::wire_u32(ROOT_PAGE, "task puts", puts.len())?;
    // Append any dirty `BEX2` task chunks after task pages and before directory records / root.
    chunk_puts.reverse();
    while let Some(put) = chunk_puts.pop() {
        puts.push(put);
    }
    // Each planned file's place beside its digest; a place of no file the root plans is not kept.
    directory.places.extend(kept.places.iter().filter(|(file, _)| directory.files.contains_key(*file)).map(|(&file, &place)| (file, place)));
    directory.serial = answer.serial;
    directory.bits = bits;
    directory.bytes = bytes;
    directory.live_pages = live_pages;
    directory.compact = compact;
    directory.task_chunks = task_chunks;
    let encoded = directory.finish_whole(pages, same_paging, puts, task_puts, records, page_deltas, plant, alloc)?;
    Ok(EncodedPar { encoded, page_crcs })
}


/// Bytes read in order, each refusal naming its page and offset.
struct Rd<'b> {
    bytes: &'b [u8],
    at: usize,
    page: u32,
}

impl<'b> Rd<'b> {
    fn take(&mut self, n: usize) -> Result<&'b [u8], PagesError> {
        let short = PagesError::Short {
            page: self.page,
            at: bep7::sat_u32(self.bytes.len()),
        };
        let end = self.at.checked_add(n).ok_or(short)?;
        let taken = self.bytes.get(self.at..end).ok_or(short)?;
        self.at = end;
        Ok(taken)
    }

    fn array<const N: usize>(&mut self) -> Result<[u8; N], PagesError> {
        let mut field = [0; N];
        field.copy_from_slice(self.take(N)?);
        Ok(field)
    }

    fn u8(&mut self) -> Result<u8, PagesError> {
        Ok(u8::from_le_bytes(self.array()?))
    }

    fn u16(&mut self) -> Result<u16, PagesError> {
        Ok(u16::from_le_bytes(self.array()?))
    }

    fn u32(&mut self) -> Result<u32, PagesError> {
        Ok(u32::from_le_bytes(self.array()?))
    }

    fn u64(&mut self) -> Result<u64, PagesError> {
        Ok(u64::from_le_bytes(self.array()?))
    }

    fn id(&mut self) -> Result<ContentId, PagesError> {
        Ok(ContentId(self.array()?))
    }

    fn tag(&self, byte: u8) -> PagesError {
        PagesError::Tag { page: self.page, at: bep7::sat_u32(self.at.saturating_sub(1)), byte }
    }

    fn name(&mut self) -> Result<Name, PagesError> {
        let byte = self.u8()?;
        let kind = Kind::from_wire_byte(byte).ok_or(self.tag(byte))?;
        Ok(Name::new(kind, self.id()?))
    }

    fn cell(&mut self) -> Result<Cell, PagesError> {
        Ok(Cell(self.array()?))
    }

    fn cell_id(&mut self) -> Result<CellId, PagesError> {
        Ok(CellId { of: self.name()?, cell: self.cell()? })
    }

    fn phase(&mut self) -> Result<Phase, PagesError> {
        let byte = self.u8()?;
        let stage = *Stage::ALL.get(usize::from(byte)).ok_or(self.tag(byte))?;
        Ok(Phase::new(stage, self.u16()?))
    }

    /// A count of entries of `width` bytes each that the page still holds.
    fn count(&mut self, width: usize) -> Result<usize, PagesError> {
        let count = self.u32()?;
        let n = PagesError::wire_index(self.page, count)?;
        match n.checked_mul(width).and_then(|need| self.at.checked_add(need)) {
            Some(end) if end <= self.bytes.len() => Ok(n),
            Some(_) | None => Err(PagesError::Short { page: self.page, at: bep7::sat_u32(self.bytes.len()) }),
        }
    }
}

/// Decodes one 256-page radix leaf shard (`BEX1`) whose bytes are proved by `sealed`.
pub fn decode_radix_shard<'a>(sealed: Sealed<'_>, shard: u32, bits: u8, alloc: SharedAlloc<'a>) -> Result<RadixShard<'a>, PagesError> {
    let bytes = sealed.bytes();
    let mut r = Rd { bytes, at: 0, page: ROOT_PAGE };
    if r.take(4)? != RADIX_SHARD_MAGIC || r.u8()? != bits || r.u32()? != shard {
        return Err(PagesError::Magic { page: ROOT_PAGE });
    }
    if bits <= RADIX_FLAT_MAX_BITS || bits > MOST_BITS || shard >= (1u32 << (bits - RADIX_LEAF_BITS)) {
        return Err(PagesError::Magic { page: ROOT_PAGE });
    }
    if bytes.len() != RADIX_SHARD_BYTES {
        return Err(if bytes.len() < RADIX_SHARD_BYTES {
            PagesError::Short { page: ROOT_PAGE, at: bep7::sat_u32(bytes.len()) }
        } else {
            PagesError::Trailing { page: ROOT_PAGE, at: bep7::sat_u32(RADIX_SHARD_BYTES) }
        });
    }
    let mut keys = blaze_own::Box::try_new_in([Key::default(); RADIX_LEAF_PAGES], alloc)
        .map_err(|r| PagesError::allocation(ROOT_PAGE, "radix keys", r.why))?;
    for slot in keys.iter_mut() {
        *slot = Key(r.id()?);
    }
    Ok(RadixShard { keys })
}

/// The root's bytes, known to be its key's ([`Sealed`]), read whole for inline flat roots
/// (`bits <= RADIX_FLAT_MAX_BITS`). Radix roots (`bits > RADIX_FLAT_MAX_BITS`) require
/// [`decode_root_with`] so their directory sub-records can be read from the store.
pub fn decode_root<'a>(root: Sealed<'_>, alloc: SharedAlloc<'a>) -> Result<Root<'a>, PagesError> {
    decode_root_with(root, |_| None, alloc)
}

/// Decodes a flat (`(flags & 1) == 0`) or 2-level radix (`(flags & 1) == 1`) `BER9` answer root
/// (supporting both self-contained and compact `TaskTable` roots). In radix mode, reads only the
/// top root and its directory sub-records (`places`, `summary`, non-empty `file_shards`) through
/// `get` — ZERO page leaf shards are fetched upfront.
pub fn decode_root_with<'a, 'g>(root: Sealed<'_>, get: impl FnMut(Key) -> Got<'g>, alloc: SharedAlloc<'a>) -> Result<Root<'a>, PagesError> {
    let mut r = Rd { bytes: root.bytes(), at: 0, page: ROOT_PAGE };
    if r.take(4)? != ROOT_MAGIC {
        return Err(PagesError::Magic { page: ROOT_PAGE });
    }
    let serial = Gen(r.u64()?);
    let bits = r.u8()?;
    let total = r.u64()?;
    let flags = r.u8()?;
    if flags & !(ROOT_FLAG_RADIX | ROOT_FLAG_COMPACT) != 0 {
        return Err(PagesError::Tag { page: ROOT_PAGE, at: 21, byte: flags });
    }
    let is_radix = (flags & ROOT_FLAG_RADIX) != 0;
    let compact = (flags & ROOT_FLAG_COMPACT) != 0;
    let live_pages = r.u32()?;
    let outlines = r.u32()?;
    if bits == 0 || bits > MOST_BITS {
        return Err(PagesError::Count { page: ROOT_PAGE, count: u32::from(bits) });
    }
    let max_pages = 1u32 << bits;
    if live_pages > max_pages {
        return Err(PagesError::Count { page: ROOT_PAGE, count: live_pages });
    }
    let task_chunk_count = r.count(ID)?;
    if let Some(last) = task_chunk_count.checked_sub(1) {
        if !compact || crate::task_table::TaskId::from_parts(last, 0).is_none() {
            return Err(PagesError::Count { page: ROOT_PAGE, count: bep7::sat_u32(task_chunk_count) });
        }
    }
    if compact && live_pages != 0 && task_chunk_count == 0 {
        return Err(PagesError::Count { page: ROOT_PAGE, count: 0 });
    }
    let mut task_chunks = Vec::try_with_capacity_in(task_chunk_count.min(4096), alloc)
        .map_err(|why| PagesError::allocation(ROOT_PAGE, "task chunk keys", why))?;
    for _ in 0..task_chunk_count {
        let key = Key(r.id()?);
        if key == Key::default() {
            return Err(PagesError::Total { page: ROOT_PAGE, field: "task chunk key" });
        }
        task_chunks.try_push(key).map_err(|r| PagesError::allocation(ROOT_PAGE, "task chunk keys", r.why))?;
    }
    let root = if !is_radix {
        if bits > RADIX_FLAT_MAX_BITS {
            return Err(PagesError::Tag { page: ROOT_PAGE, at: 21, byte: flags });
        }
        let count = r.count(ID)?;
        if count != 1usize << bits {
            return Err(PagesError::Count {
                page: ROOT_PAGE,
                count: u32::try_from(count).unwrap_or(u32::MAX),
            });
        }
        let mut pages = Vec::try_with_capacity_in(count, alloc)
            .map_err(|why| PagesError::allocation(ROOT_PAGE, "page keys", why))?;
        let mut nonzero = 0u32;
        for _ in 0..count {
            let key = Key(r.id()?);
            if key != Key::default() {
                nonzero = nonzero.saturating_add(1);
            }
            pages.push(key);
        }
        if live_pages != nonzero {
            return Err(PagesError::Count { page: ROOT_PAGE, count: live_pages });
        }
        changes::read_flat_directory(r, serial, bits, total, live_pages, outlines, compact, task_chunks, pages, alloc)?
    } else {
        if bits <= RADIX_FLAT_MAX_BITS {
            return Err(PagesError::Tag { page: ROOT_PAGE, at: 21, byte: flags });
        }
        let expected_shards = 1usize << (bits - RADIX_LEAF_BITS);
        let shard_count = r.count(ID)?;
        if shard_count != expected_shards {
            return Err(PagesError::Count {
                page: ROOT_PAGE,
                count: u32::try_from(shard_count).unwrap_or(u32::MAX),
            });
        }
        let mut page_shards = Vec::try_with_capacity_in(shard_count, alloc)
            .map_err(|why| PagesError::allocation(ROOT_PAGE, "page shard keys", why))?;
        let mut nonempty_shards = 0u32;
        for _ in 0..shard_count {
            let key = Key(r.id()?);
            if key != Key::default() {
                nonempty_shards = nonempty_shards.saturating_add(1);
            }
            page_shards.push(key);
        }
        let radix_cap = nonempty_shards.saturating_mul(u32::try_from(RADIX_LEAF_PAGES).unwrap_or(u32::MAX));
        if live_pages < nonempty_shards || live_pages > radix_cap {
            return Err(PagesError::Count { page: ROOT_PAGE, count: live_pages });
        }
        changes::read_radix_directory(r, serial, bits, total, live_pages, outlines, compact, task_chunks, page_shards, get, alloc)?
    };
    // Even a page with no entries needs its header and the terminal u32 offset.
    // That offset must represent the entire page length.
    let live = u64::from(live_pages);
    if total < live * bep7::sat_u64(bep7::HEAD_V7 + bep7::IDX) || total > live * u64::from(u32::MAX) {
        return Err(PagesError::Total { page: ROOT_PAGE, field: "page count or bytes" });
    }
    Ok(root)
}


/// What [`decode`] asks for a key: `None` when the store has no record of it; else the record
/// as [`Sealed`], or the [`Torn`] that [`Sealed::hashed`] found.
pub type Got<'g> = Option<Result<Sealed<'g>, Torn>>;

/// A seal proves the bytes belong to its own key. Bind it to the requested edge too.
pub(crate) fn requested<'g>(got: Got<'g>, key: Key, page: u32) -> Result<Sealed<'g>, PagesError> {
    let sealed = got.ok_or(PagesError::Missing { page, key })?.map_err(|torn| torn.at(page))?;
    if sealed.key() != key {
        return Err(PagesError::Digest { page, want: key, got: sealed.key() });
    }
    Ok(sealed)
}

/// The answer the root `key` names, every record through `get`, each known once to be its
/// key's ([`Sealed`]), then walked whole (the module docs, "Checked once"). Works on both
/// self-contained and compact `TaskTable` `BER7` roots.
pub fn decode<'a, 'g>(key: Key, mut get: impl FnMut(Key) -> Got<'g>, alloc: SharedAlloc<'a>) -> Result<Kept<'a>, PagesError> {
    let root = requested(get(key), key, ROOT_PAGE)?;
    let root = decode_root_with(root, &mut get, alloc)?;
    decode_at(&root, get, alloc)
}

/// Decodes a compact `BER7` + `BEP7` `TaskTable` answer root, returning both the restored [`Kept`]
/// and its decoded [`TaskTable`].
pub fn decode_compact<'a, 'g>(
    key: Key,
    mut get: impl FnMut(Key) -> Got<'g>,
    alloc: SharedAlloc<'a>,
) -> Result<(Kept<'a>, TaskTable<'a>), PagesError> {
    let sealed_root = requested(get(key), key, ROOT_PAGE)?;
    let root = decode_root_with(sealed_root, &mut get, alloc)?;
    let tasks = TaskTable::decode_all(&root.task_chunks, &mut get, alloc)?;
    let kept = decode_compact_at(&root, &tasks, get, alloc)?;
    Ok((kept, tasks))
}

fn require_task_table(
    root: &Root<'_>,
    tasks: &TaskTable<'_>,
    alloc: SharedAlloc<'_>,
) -> Result<(), PagesError> {
    if !root.compact {
        return Err(PagesError::Magic { page: ROOT_PAGE });
    }
    // The same numeric task and cell IDs can denote different inputs in another root.
    if tasks.chunk_count() != root.task_chunks.len() {
        return Err(PagesError::Count {
            page: ROOT_PAGE,
            count: u32::try_from(tasks.chunk_count()).unwrap_or(u32::MAX),
        });
    }
    for (chunk, &want) in tasks.chunks().iter().zip(root.task_chunks.iter()) {
        let got = match chunk.current_key() {
            Some(key) => key,
            None => chunk.encode(alloc)?.0,
        };
        if got != want {
            return Err(PagesError::Digest { page: ROOT_PAGE, want, got });
        }
    }
    Ok(())
}

/// Exhaustive read of a compact `BER7` root using an already-decoded [`TaskTable`].
pub fn decode_compact_at<'a, 'g>(
    root: &Root<'_>,
    tasks: &TaskTable<'_>,
    mut get: impl FnMut(Key) -> Got<'g>,
    alloc: SharedAlloc<'a>,
) -> Result<Kept<'a>, PagesError> {
    require_task_table(root, tasks, alloc)?;
    let mut kept = restore_pages(root, Some(tasks), &mut get, alloc)?;
    // Compact `CELLS` entries store only a 16-byte BLAKE3 digest prefix; hydrate the full 32-byte
    // digest from each defining row's `defines` while preserving `moved_at`.
    for (cid, (digest, _)) in kept.answer.cells.values_mut_with_ids() {
        let full = kept.answer.rows.get(&cid.of).and_then(|row| {
            match row.defines.binary_search_by_key(&cid.cell, |&(cell, _)| cell) {
                Ok(at) => row.defines.get(at).map(|entry| entry.1),
                Err(_) => None,
            }
        });
        if let Some(full) = full {
            if bep7::digest_prefix16(&full) != bep7::digest_prefix16(digest) {
                return Err(PagesError::Total { page: content_page_of(cid.of, root.bits), field: "cell definition digest" });
            }
            *digest = full;
        } else if *digest != blaze_drive::key::ABSENT {
            // Inspection can expose orphan prefixes. An engine must never reuse
            // the padded prefix as a full observation of a non-absent cell.
            kept.answer.invalid_page.store(true, core::sync::atomic::Ordering::Release);
        }
    }
    // Owned rows compare digests. An omitted observation's ABSENT placeholder must
    // never certify a read if the producer has disappeared or disappears next.
    for (&name, row) in kept.answer.rows.iter_mut() {
        let mut force_owe = false;
        for (cid, seen) in row.reads.iter_mut() {
            if kept.answer.owed_cells.contains_key(cid) {
                force_owe = true;
            } else if let Some(&(full_digest, moved_at)) = kept.answer.cells.get(cid) {
                if moved_at > row.serial {
                    force_owe = true;
                } else {
                    *seen = full_digest;
                }
            }
        }
        if force_owe && !kept.answer.owed_tasks.contains_key(&name) {
            let _ = kept.answer.owed_tasks.try_insert(name, crate::RowFacts::of(row).planned(name))
                .map_err(|r| PagesError::allocation(content_page_of(name, root.bits), "owed task", r.why))?;
        }
    }
    Ok(kept)
}

/// Exhaustive read for inspection and tooling that explicitly asks for every row: each page
/// walked whole ([`VerifiedPage::open_whole`]), as it restores every entry anyway.
pub fn decode_at<'a, 'g>(root: &Root<'_>, mut get: impl FnMut(Key) -> Got<'g>, alloc: SharedAlloc<'a>) -> Result<Kept<'a>, PagesError> {
    if root.compact {
        let tasks = TaskTable::decode_all(&root.task_chunks, &mut get, alloc)?;
        return decode_compact_at(root, &tasks, get, alloc);
    }
    restore_pages(root, None, get, alloc)
}

/// Exhaustive reads must reconcile the directory with the pages. The lazy root
/// decoder cannot count nonempty radix slots without fetching every shard.
fn restore_pages<'a, 'g>(
    root: &Root<'_>,
    tasks: Option<&TaskTable<'_>>,
    mut get: impl FnMut(Key) -> Got<'g>,
    alloc: SharedAlloc<'a>,
) -> Result<Kept<'a>, PagesError> {
    root.validate_geometry()?;
    let mut kept = Kept::new_in(alloc);
    kept.answer.serial = root.serial;
    for (&file, &place) in root.places.iter() {
        let _ = kept.places.try_insert(file, place)
            .map_err(|r| PagesError::allocation(ROOT_PAGE, "file places", r.why))?;
    }
    let mut reader_pairs = guarded_column(0, alloc.local());
    // File pages can precede their rows. Keep only borrowed views until the
    // rows are available to verify the claims used by lazy plan lookups.
    let mut file_pages = BTreeMap::new_in(alloc);
    let mut live = 0u32;
    let mut bytes = 0u64;
    let mut restore = |index: u32, sealed: Sealed<'g>| -> Result<(), PagesError> {
        live += 1;
        bytes = bytes.checked_add(bep7::sat_u64(sealed.bytes().len()))
            .ok_or(PagesError::Total { page: index, field: "page byte count" })?;
        let page = match tasks {
            Some(table) => VerifiedPage::open_whole_compact(sealed, index, root.bits, table)?,
            None => VerifiedPage::open_whole(sealed, index, root.bits)?,
        };
        page.validate_serial(root.serial)?;
        match tasks {
            Some(table) => page.restore_compact(table, &mut kept, &mut reader_pairs, alloc),
            None => page.restore(&mut kept, &mut reader_pairs, alloc),
        }?;
        if page.entries(FILES).next().is_some() {
            let _ = file_pages.try_insert(index, page)
                .map_err(|r| PagesError::allocation(index, "file pages", r.why))?;
        }
        Ok(())
    };
    if !root.is_radix() {
        for (index, &key) in (0u32..).zip(root.pages.iter()) {
            if key != Key::default() {
                restore(index, requested(get(key), key, index)?)?;
            }
        }
    } else {
        for (shard_idx, &shard_key) in (0u32..).zip(root.page_shards.iter()) {
            if shard_key == Key::default() { continue; }
            let sealed = requested(get(shard_key), shard_key, ROOT_PAGE)?;
            let shard = decode_radix_shard(sealed, shard_idx, root.bits, alloc)?;
            let base = shard_idx << RADIX_LEAF_BITS;
            for (index, &key) in (base..).zip(shard.keys.iter()) {
                if key != Key::default() {
                    restore(index, requested(get(key), key, index)?)?;
                }
            }
        }
    }
    if live != root.live_pages || bytes != root.bytes {
        return Err(PagesError::Total { page: ROOT_PAGE, field: "page count or bytes" });
    }
    if !kept.answer.owed_cells.iter().eq(root.owed_cells.iter())
        || !kept.answer.owed_tasks.iter().eq(root.owed_tasks.iter())
    {
        return Err(PagesError::Base { serial: root.serial });
    }
    kept.answer.readers = Readers::try_from_cap_pairs(&mut reader_pairs, alloc)
        .map_err(|why| PagesError::allocation(ROOT_PAGE, "reverse index", why))?;
    // A perfectly sealed older page can still disagree with its siblings.
    // Walk the materialized rows once, including observations of absent cells:
    // creating such a cell must wake those readers after a restart.
    let answer = &mut kept.answer;
    let mut units = root.units.iter();
    let mut findings = root.findings.iter();
    let mut outlines = 0u32;
    let summary = PagesError::Total { page: ROOT_PAGE, field: "row summary" };
    for (&name, row) in answer.rows.iter() {
        if row.phase.stage == Stage::Units && units.next() != Some(&name) {
            return Err(summary);
        }
        if row.phase.stage == Stage::Outlines {
            outlines = outlines.checked_add(1).ok_or(summary)?;
        }
        if (row.failed || row.findings > 0) && findings.next() != Some((&name, &row.findings)) {
            return Err(summary);
        }
        for &(cell, digest) in row.defines.iter() {
            let id = CellId { of: name, cell };
            let page = content_page_of(name, root.bits);
            match answer.cells.get(&id) {
                Some(&(value, _)) if !root.compact && value != digest => {
                    return Err(PagesError::Total { page, field: "cell definition digest" });
                }
                None if digest != blaze_drive::key::ABSENT => {
                    // A sparse producer can omit an unobserved cell. Without a
                    // move stamp no existing observation can be certified.
                    if answer.readers.get(&id).is_some() {
                        return Err(PagesError::Total { page, field: "missing cell generation" });
                    }
                    let _ = answer.cells.try_insert(id, (digest, root.serial))
                        .map_err(|why| PagesError::allocation(page, "sparse cell", why))?;
                }
                Some(_) | None => {}
            }
        }
        validate_readers(answer, name, row, root.bits)?;
    }
    if units.next().is_some() || findings.next().is_some() || outlines != root.outlines {
        return Err(summary);
    }
    let directory = PagesError::Total { page: ROOT_PAGE, field: "file directory" };
    if answer.by_file.len() != root.files.len() {
        return Err(directory);
    }
    let mut flat = guarded_column(0, alloc.local());
    for ((&file, names), (&expected, &digest)) in answer.by_file.iter().zip(root.files.iter()) {
        flat.clear();
        let page = content_page_of(file, root.bits);
        let actual = with alloc = alloc.local() { append_file_plan(answer, file, names, page, &mut flat)? };
        if file != expected || actual != digest {
            return Err(directory);
        }
        // A None directory digest still permits individual standing members.
        // Compare their actual wire claims, including phase and source.
        let view = file_pages.get(&page).ok_or(directory)?;
        let claims = flat.get(NAME + 4..).ok_or(directory)?;
        if !view.file_members_match_flat(file, claims, tasks) {
            return Err(PagesError::Total { page, field: "file member claim" });
        }
    }
    Ok(kept)
}

/// The simulations' read of a root they hold as bytes: hashed against its key (no store proves
/// it), then read.
#[cfg(test)]
pub(crate) fn decode_root_hashed<'a>(key: Key, bytes: &[u8], alloc: SharedAlloc<'a>) -> Result<Root<'a>, PagesError> {
    decode_root(Sealed::hashed(key, bytes).map_err(|torn| torn.at(ROOT_PAGE))?, alloc)
}

/// A page's own structure walked whole, its bytes taken as its key's: what the cut-page test
/// refuses by the form alone.
#[cfg(test)]
pub(crate) fn decode_page_for_test(bytes: &[u8], page: u32, bits: u8) -> Result<(), PagesError> {
    let sealed = Sealed { key: content_key(bytes), bytes, check: Check::Hashed };
    VerifiedPage::open_whole(sealed, page, bits).map(|_| ())
}

#[cfg(test)]
mod codex_regression_tests {
    use super::{
        Answer, BTreeMap, CELL, CELLS, CapVec, Cause, Cell, CellId, ContentId, Erased, FilePlace, Gen, Header, ID,
        Kept, Key, Kind, MOST_BITS, ModBloom, Name, PAGE_BYTES, PagesError, PagesPlant, Phase, Planned,
        RADIX_FLAT_MAX_BITS, RADIX_LEAF_BITS, RADIX_SHARD_BYTES, RADIX_SHARD_MAGIC, READERS, ROOT_FLAG_FLAT,
        ROOT_HEAD, ROOT_MAGIC, ROOT_PAGE, RadixShard, Readers, Root, Row, SECTIONS, SVec, Sealed, SharedAlloc,
        Stage, TaskTable, Vec, VerifiedPage, WholeBuiltKind, bep7, bits_for, bits_kept, content_key,
        content_page_of, decode, decode_at, decode_compact, decode_radix_shard, decode_root_hashed,
        decode_root_with, digest_prefix16, encode, encode_at_bits, encode_changes, encode_compact,
        encode_compact_at_bits, encode_compact_par, encode_compact_with, encode_par, guard_column, half_pages,
        guarded_column, job_buffer, page_for_ask, readers_page_of, run_parts_serial, run_whole_serial, try_encode_par,
    };
    use crate::test_support::Require;

    #[test]
    fn radix_leaf_must_belong_to_the_declared_directory() {
        let alloc = blaze_own::testing::heap().shared();
        let bits = RADIX_FLAT_MAX_BITS + 1;
        let count = 1u32 << (bits - RADIX_LEAF_BITS);
        for (depth, shard, valid) in [(bits, count - 1, true), (bits, count, false), (0, 0, false), (255, 0, false)] {
            let mut bytes = [0u8; RADIX_SHARD_BYTES];
            bytes[..4].copy_from_slice(RADIX_SHARD_MAGIC);
            bytes[4] = depth;
            bytes[5..9].copy_from_slice(&shard.to_le_bytes());
            let sealed = Sealed::hashed(content_key(&bytes), &bytes).require("sealed leaf");
            assert_eq!(decode_radix_shard(sealed, shard, depth, alloc).is_ok(), valid);
            if valid {
                let fail = blaze_own::testing::FailAt::at(alloc, 0);
                let erased = Erased::new(&fail);
                assert!(matches!(decode_radix_shard(sealed, shard, depth, erased.shared()), Err(PagesError::Refused { .. })));
                assert!(decode_radix_shard(sealed, shard, depth, erased.shared()).is_ok());
            }
        }
    }

    /// Pages are sized by bytes: tempo's table of 2026-11-17 (65,536 rows, 2.6 GB of pages),
    /// paged by bytes, has pages of at most `PAGE_BYTES` on average (65,536 pages of ~40 KB);
    /// paged as before by 512 rows it had 128 pages of ~20 MB, of which a one-statement edit
    /// read all (the control). A table near a boundary keeps its paging (`bits_kept`).
    #[test]
    fn pages_are_sized_by_bytes() {
        assert_eq!((bits_for(0), bits_for(PAGE_BYTES), bits_for(PAGE_BYTES + 1)), (0, 0, 1));
        let cap: u64 = PAGE_BYTES << MOST_BITS;
        assert_eq!(bits_for(cap), MOST_BITS);
        assert!(cap >> MOST_BITS <= PAGE_BYTES, "at cap, pages average {} bytes", cap >> MOST_BITS);
        let tempo: u64 = 2_600_000_000;
        let bits = bits_for(tempo);
        assert_eq!(bits, MOST_BITS);
        assert!(tempo >> bits <= 64 << 10, "tempo's pages average {} bytes", tempo >> bits);
        // Control: the old rule (fewest bits keeping 512 rows a page) on its 65,536 rows.
        let mut by_rows = 0u8;
        while 65_536u64 > 512u64 << by_rows {
            by_rows += 1;
        }
        assert!(tempo >> by_rows > 100 * PAGE_BYTES, "control: by rows, a page averages {} bytes", tempo >> by_rows);
        // Kept within two of what the size asks, else paged again.
        assert_eq!(bits_kept(PAGE_BYTES << 4, Some(5)), 5);
        assert_eq!(bits_kept(PAGE_BYTES << 4, Some(6)), 6);
        assert_eq!(bits_kept(PAGE_BYTES << 4, Some(7)), 4);
        assert_eq!(bits_kept(PAGE_BYTES << 4, Some(3)), 4);
        assert_eq!(bits_kept(PAGE_BYTES << 4, None), 4);
        assert_eq!(bits_kept(u64::MAX, Some(MOST_BITS + 1)), MOST_BITS);
        assert_eq!(half_pages(u8::MAX), half_pages(MOST_BITS));
    }

    #[test]
    fn exhaustive_restore_reconciles_directory_totals_and_obligations() {
        let alloc = blaze_own::testing::heap().shared();
        let encoded = encode(&Kept::new_in(alloc), None, alloc).require("encode whole answer");
        let (_, bytes) = encoded.puts.last().require("root");
        let mut root = decode_root_hashed(encoded.root, bytes, alloc).require("empty root");
        root.bytes = 1;
        assert!(matches!(decode_at(&root, |_| None, alloc), Err(PagesError::Total { .. })));
        root.bytes = 0;
        let of = Name::new(Kind::BodyCheck, ContentId::of("owed", b"task"));
        root.owed_cells.insert(CellId { of, cell: Cell([1; 16]) }, Gen(1));
        assert!(matches!(decode_at(&root, |_| None, alloc), Err(PagesError::Base { .. })));
    }

    #[test]
    fn root_keys_and_sizes_are_checked_before_lazy_use() {
        let alloc = blaze_own::testing::heap().shared();
        let mut kept = Kept::new_in(alloc);
        kept.answer.serial = Gen(1);
        let of = Name::new(Kind::BodyCheck, ContentId([3; ID]));
        kept.answer.owed_cells.insert(CellId { of, cell: Cell([1; CELL]) }, Gen(1));
        let encoded = encode_compact(&kept, &mut TaskTable::new_in(alloc), None, alloc).require("one chunk");
        let (_, bytes) = encoded.puts.last().require("root");
        let read = |bytes: &[u8]| decode_root_hashed(content_key(bytes), bytes, alloc);
        assert!(read(bytes).is_ok());
        for end in 0..bytes.len() {
            assert!(read(&bytes[..end]).is_err());
        }
        let mut bad = guarded_column(bytes.len() + 1, alloc.local());
        with alloc = alloc.local() {
            bad.extend_from_slice(bytes);
            bad.push(0);
        }
        assert!(matches!(read(&bad), Err(PagesError::Trailing { .. })));
        bad.truncate(bytes.len());
        for size in [0, u64::MAX] {
            bad[13..21].copy_from_slice(&size.to_le_bytes());
            assert!(matches!(read(&bad), Err(PagesError::Total { field: "page count or bytes", .. })));
        }
        bad[13..21].copy_from_slice(&bytes[13..21]);
        bad[ROOT_HEAD + 4..ROOT_HEAD + 4 + ID].fill(0);
        assert!(matches!(read(&bad), Err(PagesError::Total { field: "task chunk key", .. })));
        bad.truncate(ROOT_HEAD);
        with alloc = alloc.local() {
            bad.extend_from_slice(&0u32.to_le_bytes());
            bad.extend_from_slice(&bytes[ROOT_HEAD + 4 + ID..]);
        }
        assert!(matches!(read(&bad), Err(PagesError::Count { count: 0, .. })));

        for at in 0..2 {
            let fail = blaze_own::testing::FailAt::at(alloc, at);
            let erased = Erased::new(&fail);
            assert!(matches!(decode_root_hashed(encoded.root, bytes, erased.shared()), Err(PagesError::Refused { .. })));
            assert!(decode_root_hashed(encoded.root, bytes, erased.shared()).is_ok());
        }
    }

    #[test]
    fn decode_root_rejects_unbounded_live_pages() {
        let alloc = blaze_own::testing::heap().shared();
        let local = alloc.local();
        let make_flat = |bits: u8, live_pages: u32| with alloc = local {
            let mut flat = guarded_column(0, local);
            flat.extend_from_slice(ROOT_MAGIC);
            flat.extend_from_slice(&0u64.to_le_bytes()); // serial
            flat.push(bits);
            flat.extend_from_slice(&0u64.to_le_bytes()); // total
            flat.push(ROOT_FLAG_FLAT);
            flat.extend_from_slice(&live_pages.to_le_bytes());
            flat.extend_from_slice(&0u32.to_le_bytes()); // outlines
            flat.extend_from_slice(&0u32.to_le_bytes()); // task_chunks
            let n = 1u32 << bits;
            flat.extend_from_slice(&n.to_le_bytes()); // count
            for _ in 0..n {
                flat.extend_from_slice(&[0u8; 32]);
            }
            flat
        };

        let flat = make_flat(2, 999_999);
        let key = content_key(&flat);
        assert!(
            matches!(decode_root_hashed(key, &flat, alloc), Err(PagesError::Count { page: ROOT_PAGE, .. })),
            "flat root with live_pages > 1 << bits must be rejected"
        );

        let flat_mismatch = make_flat(2, 2);
        let key2 = content_key(&flat_mismatch);
        assert!(
            matches!(decode_root_hashed(key2, &flat_mismatch, alloc), Err(PagesError::Count { page: ROOT_PAGE, .. })),
            "flat root whose live_pages disagrees with nonzero page keys must be rejected"
        );
    }

    #[test]
    fn try_encode_par_matches_serial_for_a_whole_answer() {
        let alloc = blaze_own::testing::heap().shared();
        let kept = Kept::new_in(alloc);
        let parallel = try_encode_par(
            &kept,
            None,
            |_| None,
            alloc,
            |jobs| run_parts_serial(jobs, alloc),
            |jobs| run_whole_serial(jobs, alloc),
        )
        .require("whole answer");
        assert_eq!(parallel.encoded.root, encode(&kept, None, alloc).require("encode whole answer").root);
    }

    struct TestStored<'p, 'm> {
        bits: u8,
        pages: &'m BTreeMap<u32, VerifiedPage<'p>, SharedAlloc<'static>>,
    }
    impl crate::StoredPages for TestStored<'_, '_> {
        fn page(&self, name: Name) -> Result<Option<&VerifiedPage<'_>>, PagesError> {
            Ok(self.pages.get(&content_page_of(name, self.bits)))
        }
        fn page_for(&self, name: Name, ask: crate::Ask) -> Result<Option<&VerifiedPage<'_>>, PagesError> {
            Ok(self.pages.get(&page_for_ask(name, ask, self.bits)))
        }
        fn finding(&self, _: Name) -> Option<u32> { None }
        fn refusal(&self) -> Option<PagesError> { None }
        fn visit_rows(&self, visit: &mut dyn FnMut(Name) -> Result<(), crate::LastError>) -> Result<(), crate::LastError> {
            for (&idx, page) in self.pages.iter() {
                if idx < half_pages(self.bits) {
                    for n in page.row_names() {
                        visit(n)?;
                    }
                }
            }
            Ok(())
        }
    }

    #[test]
    fn try_encode_par_rejects_delta_before_scheduling() {
        let alloc = blaze_own::testing::heap().shared();
        let mut kept = Kept::new_in(alloc);
        let overlay = crate::Overlay::new_in(kept.answer, Gen(8), crate::Plant::None, alloc).require("overlay");
        let (answer, work) = overlay.into_parts();
        kept.answer = answer;
        kept.answer.serial = work.serial();
        kept.answer.work = Some(work);
        let result = try_encode_par(
            &kept,
            None,
            |_| panic!("unexpected radix lookup"),
            alloc,
            |_| panic!("unexpected partition jobs"),
            |_| panic!("unexpected page jobs"),
        );
        assert!(matches!(result, Err(PagesError::Base { serial: Gen(8) })));
    }

    #[test]
    fn try_encode_par_rejects_stored_before_scheduling() {
        let alloc = blaze_own::testing::heap().shared();
        let opened = BTreeMap::new_in(alloc);
        let stored = TestStored { bits: 1, pages: &opened };
        let mut kept = Kept::new_in(alloc);
        kept.answer = Answer::from_pages(&stored, Gen(9), alloc);
        let result = try_encode_par(
            &kept,
            None,
            |_| panic!("unexpected radix lookup"),
            alloc,
            |_| panic!("unexpected partition jobs"),
            |_| panic!("unexpected page jobs"),
        );
        assert!(matches!(result, Err(PagesError::Base { serial: Gen(9) })));
    }

    #[test]
    fn try_encode_par_rejects_missing_partition() {
        let alloc = blaze_own::testing::heap().shared();
        let mut kept = Kept::new_in(alloc);
        let of = Name::new(Kind::BodyCheck, ContentId::of("partition", b"task"));
        kept.answer.owed_cells.insert(CellId { of, cell: Cell([1; 16]) }, Gen(1));
        let result = try_encode_par(
            &kept,
            None,
            |_| None,
            alloc,
            |jobs| run_parts_serial(&jobs[1..], alloc),
            |_| panic!("unexpected page jobs"),
        );
        assert!(matches!(result, Err(PagesError::Total { page: ROOT_PAGE, field: "completed partition jobs" })));
    }

    #[test]
    fn try_encode_par_rejects_missing_or_duplicate_pages() {
        let alloc = blaze_own::testing::heap().shared();
        let mut kept = Kept::new_in(alloc);
        kept.answer.serial = Gen(1);
        let of = Name::new(Kind::BodyCheck, ContentId::of("page", b"producer"));
        let reader = Name::new(Kind::BodyCheck, ContentId::of("page", b"reader"));
        let id = CellId { of, cell: Cell([1; 16]) };
        kept.answer.cells.insert(id, (ContentId::of("page", b"value"), Gen(1)));
        let mut pairs = Vec::new_in(alloc);
        pairs.push((id, reader));
        kept.answer.readers = Readers::from_pairs(pairs, alloc);
        for duplicate in [false, true] {
            let result = try_encode_par(
                &kept,
                None,
                |_| None,
                alloc,
                |jobs| run_parts_serial(jobs, alloc),
                |jobs| {
                    assert_eq!(jobs.len(), 2, "one content page and one readers page");
                    let mut built = run_whole_serial(&jobs[..1], alloc);
                    if duplicate {
                        built.push(jobs[0].run(alloc));
                    }
                    built
                },
            );
            assert!(matches!(result, Err(PagesError::Total { page: ROOT_PAGE, field: "completed page jobs" })));
        }
        for reverse in [false, true] {
            let result = try_encode_par(
                &kept, None, |_| None, alloc,
                |jobs| run_parts_serial(jobs, alloc),
                |jobs| {
                    let mut built = run_whole_serial(jobs, alloc);
                    for (page, one) in (0u32..).zip(built.iter_mut()) {
                        one.kind = WholeBuiltKind::Page(Err(PagesError::Magic { page }));
                    }
                    if reverse {
                        built.reverse();
                    }
                    built
                },
            );
            assert!(matches!(result, Err(PagesError::Magic { page: 0 })));
        }
    }

    #[test]
    fn compact_retry_rejects_stale_results_and_reemits_unpublished_chunks() {
        let alloc = blaze_own::testing::heap().shared();
        let mut kept = Kept::new_in(alloc);
        kept.answer.serial = Gen(1);
        let of = Name::new(Kind::BodyCheck, ContentId::of("retry", b"task"));
        kept.answer.owed_cells.insert(CellId { of, cell: Cell([1; 16]) }, Gen(1));
        let mut tasks = TaskTable::new_in(alloc);
        let mut stale = Vec::new_in(alloc);
        let cancelled = encode_compact_par(
            &kept, &mut tasks, None, |_| None, alloc,
            |jobs| run_parts_serial(jobs, alloc),
            |jobs| {
                stale = run_whole_serial(jobs, alloc);
                Vec::new_in(alloc)
            },
        );
        assert!(cancelled.is_err());
        assert_eq!((tasks.total_slots(), tasks.cell_count()), (0, 0));
        let replay = encode_compact_par(
            &kept, &mut tasks, None, |_| None, alloc,
            |jobs| run_parts_serial(jobs, alloc),
            |_| stale,
        );
        assert!(replay.is_err());
        assert_eq!((tasks.total_slots(), tasks.cell_count()), (0, 0));
        let abandoned = encode_compact(&kept, &mut tasks, None, alloc).require("first encode");
        let retry = encode_compact(&kept, &mut tasks, None, alloc).require("retry");
        assert_eq!(abandoned.root, retry.root);
        assert!(!retry.task_chunks.is_empty());
        let mut missing = blaze_own::BTreeSet::new_in(alloc);
        for &key in retry.task_chunks.iter() {
            missing.insert(key);
        }
        for (key, bytes) in retry.puts.iter() {
            if missing.contains(key) && content_key(bytes) == *key {
                missing.remove(key);
            }
        }
        assert!(missing.is_empty());
    }

    #[test]
    fn encode_par_matches_serial_and_round_trips_out_of_order() {
        let alloc = blaze_own::testing::heap().shared();
        let mut kept = Kept::new_in(alloc);
        kept.answer.serial = Gen(7);
        let phase = Phase::new(Stage::Bodies, 0);
        let mut reader_pairs = Vec::new_in(alloc);
        for i in 0..96u32 {
            let file = Name::new(Kind::FileItems, ContentId::of("par file", &(i % 8).to_le_bytes()));
            let name = Name::new(Kind::BodyCheck, ContentId::of("par task", &i.to_le_bytes()));
            let src = ContentId::of("par src", &i.to_le_bytes());
            let out = ContentId::of("par out", &i.to_le_bytes());
            let rec_key = Key(ContentId::of("par rec", &i.to_le_bytes()));
            let cell = Cell(digest_prefix16(&ContentId::of("par cell", &i.to_le_bytes())));
            let cid = CellId { of: name, cell };
            let mut defines = Vec::new_in(alloc);
            defines.push((cell, out));
            let mut reads = Vec::new_in(alloc);
            let mut by_cell = Vec::new_in(alloc);
            if i > 0 {
                let prev = Name::new(Kind::BodyCheck, ContentId::of("par task", &(i - 1).to_le_bytes()));
                let prev_cell = Cell(digest_prefix16(&ContentId::of("par cell", &(i - 1).to_le_bytes())));
                let prev_id = CellId { of: prev, cell: prev_cell };
                reads.push((prev_id, ContentId::of("par out", &(i - 1).to_le_bytes())));
                by_cell.push(0u32);
                reader_pairs.push((prev_id, name));
            }
            kept.answer.cells.insert(cid, (out, Gen(7)));
            kept.answer.by_file.entry(file).or_insert_with(|| Vec::new_in(alloc)).push(name);
            kept.places.insert(file, FilePlace { unit: file, edition: 3, flags: 1 });
            kept.answer.rows.insert(name, Row {
                key: Key(src), phase, file, source: src, out, serial: Gen(7),
                defines, reads, by_cell, findings: i % 3, inline: i % 5 == 0, failed: i % 7 == 0,
            });
            kept.causes.insert(name, (Gen(7), Cause::New));
            kept.records.insert(name, rec_key);
        }
        kept.answer.readers = Readers::from_pairs(reader_pairs, alloc);
        for names in kept.answer.by_file.values_mut() {
            names.sort_unstable();
        }
        let owed_file = Name::new(Kind::FileItems, ContentId::of("par owed file", b"f"));
        let owed_name = Name::new(Kind::BodyCheck, ContentId::of("par owed task", b"t"));
        kept.answer.owed_tasks.insert(owed_name, Planned { name: owed_name, phase, source: ContentId::of("par owed src", b"s"), file: owed_file });
        let owed_cid = CellId { of: owed_name, cell: Cell([3; 16]) };
        kept.answer.owed_cells.insert(owed_cid, Gen(7));

        // Add orphan causes & records (names absent from `answer.rows`: before, between, and after
        // existing keys) to verify `SortedJoinNames` matches `BTreeMap::contains_key` filtering.
        for orphan in 200..216u32 {
            let ghost = Name::new(Kind::BodyCheck, ContentId::of("par ghost", &orphan.to_le_bytes()));
            kept.causes.insert(ghost, (Gen(7), Cause::KeyMoved));
            kept.records.insert(ghost, Key(ContentId::of("par ghost rec", &orphan.to_le_bytes())));
        }

        let synthetic_crc = |k: &[u8; 32], bytes: &[u8]| -> u32 {
            let mut h = u32::from_le_bytes([k[0], k[1], k[2], k[3]]) ^ u32::try_from(bytes.len()).unwrap_or(0);
            for &b in bytes {
                h = h.rotate_left(5).wrapping_add(u32::from(b));
            }
            h
        };
        let serial = encode(&kept, None, alloc).require("encode whole answer");
        let par_rev_out = encode_par(
            &kept,
            None,
            |_| None,
            alloc,
            |part_jobs| {
                let mut out = Vec::with_capacity_in(part_jobs.len(), alloc);
                for job in part_jobs.iter().rev() {
                    out.push(job.run(alloc));
                }
                out
            },
            |jobs| {
                let mut out = Vec::with_capacity_in(jobs.len(), alloc);
                for job in jobs.iter().rev() {
                    out.push(job.run_in_with_crc(alloc, alloc, Some(synthetic_crc)));
                }
                out
            },
        );
        let par_rev = par_rev_out.encoded;
        assert_eq!(par_rev_out.page_crcs.len(), usize::try_from(par_rev.task_puts).unwrap_or(0));
        for (i, crc) in par_rev_out.page_crcs.iter().enumerate() {
            let (pk, pb) = &par_rev.puts[i];
            assert_eq!(*crc, Some(synthetic_crc(&pk.0.0, pb.as_slice())), "worker CRC must match page {i}");
        }
        assert_eq!(serial.root, par_rev.root, "encode_par must match serial encode root byte-for-byte");
        assert_eq!(serial.bits, par_rev.bits);
        assert_eq!(serial.bytes, par_rev.bytes);
        assert_eq!(serial.live_pages, par_rev.live_pages);
        assert_eq!(serial.pages, par_rev.pages);
        assert_eq!(serial.page_shards, par_rev.page_shards);
        assert_eq!(serial.tree_keys, par_rev.tree_keys);
        assert_eq!(serial.puts.len(), par_rev.puts.len());
        for ((sk, sb), (pk, pb)) in serial.puts.iter().zip(par_rev.puts.iter()) {
            assert_eq!(sk, pk);
            assert_eq!(sb.as_slice(), pb.as_slice());
        }

        // Round-trip decode over `par_rev.puts` must produce the exact same root (Rule 26).
        let mut store: BTreeMap<Key, &[u8], _> = BTreeMap::new_in(alloc);
        for (k, bytes) in par_rev.puts.iter() {
            store.insert(*k, bytes.as_slice());
        }
        let decoded = match decode(par_rev.root, |k| store.get(&k).map(|b| Sealed::hashed(k, b)), alloc) {
            Ok(back) => back,
            Err(why) => panic!("decode after encode_par failed: {why}"),
        };
        let reencoded = encode(&decoded, None, alloc).require("encode whole answer");
        assert_eq!(reencoded.root, par_rev.root, "round-trip after encode_par must preserve root");
    }

    #[test]
    fn previous_root_magic_ber6_is_rejected() {
        let alloc = blaze_own::testing::heap().shared();
        for old_magic in [b"BER5", b"BER6", b"BER7", b"BER8"] {
            let mut old = [0u8; 4 + 64];
            old[..4].copy_from_slice(old_magic);
            let key = content_key(&old);
            assert_eq!(
                decode_root_hashed(key, &old, alloc).err(),
                Some(PagesError::Magic { page: ROOT_PAGE }),
                "old root magic must be rejected with PagesError::Magic"
            );
        }

        // `BER7` with `bits == 0` is invalid (partitioned roots require `bits >= 1`).
        let mut zero_bits = [0u8; ROOT_HEAD + 4 + 4 + ID];
        zero_bits[..4].copy_from_slice(ROOT_MAGIC);
        zero_bits[21] = ROOT_FLAG_FLAT;
        zero_bits[ROOT_HEAD + 4..ROOT_HEAD + 8].copy_from_slice(&1u32.to_le_bytes());
        let key0 = content_key(&zero_bits);
        assert_eq!(
            decode_root_hashed(key0, &zero_bits, alloc).err(),
            Some(PagesError::Count { page: ROOT_PAGE, count: 0 }),
            "BER7 root with bits == 0 must be rejected"
        );
    }

    #[test]
    fn partitioned_content_and_readers_round_trip_flat_and_radix() {
        let alloc = blaze_own::testing::heap().shared();
        let mut kept = Kept::new_in(alloc);
        kept.answer.serial = Gen(3);
        let phase = Phase::new(Stage::Bodies, 0);
        let mut reader_pairs = Vec::new_in(alloc);
        for i in 0..64u32 {
            let file = Name::new(Kind::FileItems, ContentId::of("part file", &(i % 6).to_le_bytes()));
            let name = Name::new(Kind::BodyCheck, ContentId::of("part task", &i.to_le_bytes()));
            let src = ContentId::of("part src", &i.to_le_bytes());
            let out = ContentId::of("part out", &i.to_le_bytes());
            let rec = Key(ContentId::of("part rec", &i.to_le_bytes()));
            let cell = Cell(digest_prefix16(&ContentId::of("part cell", &i.to_le_bytes())));
            let cid = CellId { of: name, cell };
            let mut defines = Vec::new_in(alloc);
            defines.push((cell, out));
            let mut reads = Vec::new_in(alloc);
            let mut by_cell = Vec::new_in(alloc);
            if i > 0 {
                let prev = Name::new(Kind::BodyCheck, ContentId::of("part task", &(i - 1).to_le_bytes()));
                let prev_cell = Cell(digest_prefix16(&ContentId::of("part cell", &(i - 1).to_le_bytes())));
                let prev_id = CellId { of: prev, cell: prev_cell };
                reads.push((prev_id, ContentId::of("part out", &(i - 1).to_le_bytes())));
                by_cell.push(0u32);
                reader_pairs.push((prev_id, name));
            }
            kept.answer.cells.insert(cid, (out, Gen(3)));
            kept.answer.by_file.entry(file).or_insert_with(|| Vec::new_in(alloc)).push(name);
            kept.places.insert(file, FilePlace { unit: file, edition: 3, flags: 1 });
            kept.answer.rows.insert(name, Row {
                key: Key(src), phase, file, source: src, out, serial: Gen(3),
                defines, reads, by_cell, findings: 0, inline: false, failed: false,
            });
            kept.causes.insert(name, (Gen(3), Cause::New));
            kept.records.insert(name, rec);
        }
        kept.answer.readers = Readers::from_pairs(reader_pairs, alloc);
        for names in kept.answer.by_file.values_mut() {
            names.sort_unstable();
        }

        for bits in [4u8, 10u8, 16u8] {
            let encoded = encode_at_bits(&kept, bits, alloc);
            assert_eq!(encoded.bits, bits);
            assert_eq!(encoded.is_radix(), bits > RADIX_FLAT_MAX_BITS);
            let half = half_pages(bits);

            let mut store: BTreeMap<Key, &[u8], _> = BTreeMap::new_in(alloc);
            for (k, bytes) in encoded.puts.iter() {
                store.insert(*k, bytes.as_slice());
            }

            // Build lookup of page_key -> page_records len.
            let mut recs_len: BTreeMap<Key, usize, _> = BTreeMap::new_in(alloc);
            for (k, recs) in encoded.page_records() {
                recs_len.insert(k, recs.len());
            }

            let root = decode_root_with(
                Sealed::hashed(encoded.root, store[&encoded.root]).require("sealed root"),
                |k| store.get(&k).map(|b| Sealed::hashed(k, b)),
                alloc,
            )
            .require("decode root");

            let mut seen_content_pages = 0usize;
            let mut seen_readers_pages = 0usize;
            let mut check_page = |idx: u32, key: Key| {
                let sealed = Sealed::hashed(key, store[&key]).require("sealed page");
                let vp = VerifiedPage::open_whole(sealed, idx, bits).require("open_whole");
                if idx < half {
                    seen_content_pages += 1;
                    assert!(vp.entries(READERS).next().is_none(), "lower-half content page {idx} must hold 0 READERS");
                } else {
                    seen_readers_pages += 1;
                    assert!(vp.row_names().next().is_none(), "upper-half readers page {idx} must hold 0 ROWS");
                    assert!(vp.entries(CELLS).next().is_none(), "upper-half readers page {idx} must hold 0 CELLS");
                    assert!(vp.records().next().is_none(), "upper-half readers page {idx} must hold 0 RECORDS");
                    assert_eq!(recs_len.get(&key).copied().unwrap_or(0), 0, "upper-half readers page {idx} must publish 0 page_records");
                    assert!(vp.entries(READERS).next().is_some(), "live upper-half page {idx} must hold READERS");
                }
            };

            if !root.is_radix() {
                for (idx, &key) in root.pages.iter().enumerate() {
                    if key != Key::default() {
                        check_page(u32::try_from(idx).unwrap_or(u32::MAX), key);
                    }
                }
            } else {
                for (shard_idx, &shard_key) in root.page_shards.iter().enumerate() {
                    if shard_key == Key::default() {
                        continue;
                    }
                    let shard = decode_radix_shard(
                        Sealed::hashed(shard_key, store[&shard_key]).require("sealed shard"),
                        u32::try_from(shard_idx).unwrap_or(u32::MAX),
                        bits,
                        alloc,
                    )
                    .require("decode shard");
                    let base = shard_idx << RADIX_LEAF_BITS;
                    for (slot, &key) in shard.keys.iter().enumerate() {
                        if key != Key::default() {
                            check_page(u32::try_from(base + slot).unwrap_or(u32::MAX), key);
                        }
                    }
                }
            }
            assert!(seen_content_pages > 0 && seen_readers_pages > 0);

            let back = decode(encoded.root, |k| store.get(&k).map(|b| Sealed::hashed(k, b)), alloc)
                .require("round-trip decode");
            assert_eq!(encode_at_bits(&back, bits, alloc).root, encoded.root, "round-trip at bits={bits} must preserve root");
        }
    }

    #[test]
    fn adding_reader_rewrites_producer_only_for_missing_stamps() {
        let alloc = blaze_own::testing::heap().shared();
        let tools = crate::Tools([blaze_drive::key::Tool(ContentId([5; 32])); blaze_drive::key::KINDS]);
        let phase_names = Phase::new(Stage::Names, 0);
        let phase_bodies = Phase::new(Stage::Bodies, 0);

        for (bits, sparse) in [(4u8, false), (10u8, false), (4u8, true), (10u8, true)] {
            let half = half_pages(bits);
            let producer_file = Name::new(Kind::FileItems, ContentId::of("core file", b"core/lib.rs"));
            let producer = Name::new(Kind::CrateScope, ContentId::of("core scope", b"core"));
            let producer_page = content_page_of(producer, bits);
            assert!(producer_page < half);

            // Pick a workspace file and two body tasks on content pages distinct from `producer_page`.
            let ws_file = (0..1000u32)
                .map(|i| Name::new(Kind::FileItems, ContentId::of("ws file", &i.to_le_bytes())))
                .find(|f| content_page_of(*f, bits) != producer_page)
                .require("distinct ws file page");
            let existing_body = (0..1000u32)
                .map(|i| Name::new(Kind::BodyCheck, ContentId::of("ws body 0", &i.to_le_bytes())))
                .find(|n| content_page_of(*n, bits) != producer_page)
                .require("distinct existing body page");
            let added_body = (0..1000u32)
                .map(|i| Name::new(Kind::BodyCheck, ContentId::of("ws body 1", &i.to_le_bytes())))
                .find(|n| content_page_of(*n, bits) != producer_page && *n != existing_body)
                .require("distinct added body page");

            let producer_src = ContentId::of("core src", b"v1");
            let producer_rec = Key(ContentId::of("core rec", b"v1"));
            let body_src = ContentId::of("body src", b"v1");
            let body_rec = Key(ContentId::of("body rec", b"v1"));

            // Producer defines 12 cells on `producer_page`.
            let mut defines = Vec::new_in(alloc);
            let producer_cells: [_; 12] = core::array::from_fn(|i| {
                let c = u8::try_from(i).require("producer cell index");
                let cell = Cell([c + 1; 16]);
                let dig = ContentId::of("core cell dig", &[c]);
                defines.push((cell, dig));
                (CellId { of: producer, cell }, dig)
            });

            let mut cold = Kept::new_in(alloc);
            cold.answer.serial = Gen(1);
            for &(cid, dig) in producer_cells.iter() {
                if !sparse || cid == producer_cells[0].0 {
                    cold.answer.cells.insert(cid, (dig, Gen(1)));
                }
            }
            cold.answer.rows.insert(producer, Row {
                key: tools.key(producer, &producer_src), phase: phase_names, file: producer_file,
                source: producer_src, out: producer_rec.0, serial: Gen(1),
                defines, reads: Vec::new_in(alloc), by_cell: Vec::new_in(alloc),
                findings: 0, inline: false, failed: false,
            });
            cold.causes.insert(producer, (Gen(1), Cause::New));
            cold.records.insert(producer, producer_rec);
            let mut prod_members = Vec::new_in(alloc);
            prod_members.push(producer);
            cold.answer.by_file.insert(producer_file, prod_members);
            cold.places.insert(producer_file, FilePlace { unit: producer_file, edition: 3, flags: 0 });

            // Existing body already reads cell 0.
            let mut b0_reads = Vec::new_in(alloc);
            b0_reads.push(producer_cells[0]);
            let mut b0_idx = Vec::new_in(alloc);
            b0_idx.push(0u32);
            cold.answer.rows.insert(existing_body, Row {
                key: tools.key(existing_body, &body_src), phase: phase_bodies, file: ws_file,
                source: body_src, out: body_rec.0, serial: Gen(1),
                defines: Vec::new_in(alloc), reads: b0_reads, by_cell: b0_idx,
                findings: 0, inline: false, failed: false,
            });
            cold.causes.insert(existing_body, (Gen(1), Cause::New));
            cold.records.insert(existing_body, body_rec);
            let mut ws_members = Vec::new_in(alloc);
            ws_members.push(existing_body);
            cold.answer.by_file.insert(ws_file, ws_members);
            cold.places.insert(ws_file, FilePlace { unit: ws_file, edition: 3, flags: 0 });
            let mut rpairs = Vec::new_in(alloc);
            rpairs.push((producer_cells[0].0, existing_body));
            cold.answer.readers = Readers::from_pairs(rpairs, alloc);

            let enc_v1 = encode_at_bits(&cold, bits, alloc);
            let mut store: BTreeMap<Key, SVec<'_, u8>, _> = BTreeMap::new_in(alloc);
            for (k, b) in enc_v1.puts.iter() {
                store.insert(*k, SVec::from_slice_in(b, alloc));
            }
            let root_v1 = decode_root_with(
                Sealed::hashed(enc_v1.root, &store[&enc_v1.root]).require("root v1"),
                |k| store.get(&k).map(|b| Sealed::hashed(k, b)),
                alloc,
            )
            .require("decode root v1");

            // Capture producer's exact lower-half page key before the edit.
            let page_key_in = |root: &Root<'_>, idx: u32, st: &BTreeMap<Key, SVec<'static, u8>, SharedAlloc<'static>>| -> Key {
                let i = usize::try_from(idx).unwrap_or(usize::MAX);
                if !root.is_radix() {
                    root.pages[i]
                } else {
                    let (s, slot) = Root::shard_of(i);
                    let sk = root.page_shards[s];
                    if sk == Key::default() {
                        return Key::default();
                    }
                    let shard = decode_radix_shard(
                        Sealed::hashed(sk, &st[&sk]).require("shard"),
                        u32::try_from(s).unwrap_or(u32::MAX),
                        root.bits,
                        alloc,
                    )
                    .require("decode shard");
                    shard.keys[slot]
                }
            };
            let producer_page_key_v1 = page_key_in(&root_v1, producer_page, &store);
            assert_ne!(producer_page_key_v1, Key::default());

            // Pre-open all live pages into a `StoredPages` map.
            let mut opened: BTreeMap<u32, VerifiedPage<'_>, SharedAlloc<'static>> = BTreeMap::new_in(alloc);
            for idx in 0..(1u32 << bits) {
                let k = page_key_in(&root_v1, idx, &store);
                if k != Key::default() {
                    let vp = VerifiedPage::open_whole(Sealed::hashed(k, &store[&k]).require("page"), idx, bits).require("open page");
                    opened.insert(idx, vp);
                }
            }
            let stored = TestStored { bits, pages: &opened };

            // Edit: add `added_body` to `ws_file`, reading ALL 12 cells of `producer`!
            let mut next_members = Vec::new_in(alloc);
            next_members.push(Planned { name: existing_body, phase: phase_bodies, file: ws_file, source: body_src });
            next_members.push(Planned { name: added_body, phase: phase_bodies, file: ws_file, source: body_src });
            next_members.sort_unstable_by_key(|p| p.name);
            let edit = crate::Edit { files: &[(ws_file, next_members.as_slice())] };
            let mut eng = crate::Engine::new_in(tools, Answer::from_pages(&stored, Gen(1), alloc), &edit, crate::Everything, crate::Plant::None, alloc).require("engine");
            assert_eq!(eng.next_phase().require("phase"), Some(phase_bodies));
            assert_eq!(eng.tasks().len(), 1);
            let task = eng.tasks()[0];
            assert_eq!(task.planned.name, added_body);
            let mut reads = Vec::new_in(alloc);
            for &(cid, dig) in producer_cells.iter() {
                reads.push((cid, dig));
            }
            let mut batch = crate::Buffer::new_in(alloc);
            batch.done.push(crate::Done {
                name: added_body, key: task.key, out: body_rec.0,
                defines: Vec::new_in(alloc), reads, findings: 0, failed: false,
            });
            eng.merge(core::slice::from_mut(&mut batch)).require("merge");
            assert_eq!(eng.next_phase().require("settled"), None);
            let crate::Finished { answer: edit_answer, causes: edit_causes, .. } = eng.finish().require("finish");
            let mut payloads = BTreeMap::new_in(alloc);
            payloads.insert(added_body, body_rec);
            let edit_kept = Kept::after(BTreeMap::new_in(alloc), edit_answer, &edit_causes, payloads);

            let enc_v2 = encode_changes(&edit_kept, &root_v1, alloc, |k| store.get(&k).map(|b| Sealed::hashed(k, b)))
                .require("encode_changes");
            let deltas = enc_v2.page_deltas.as_ref().require("incremental deltas");
            assert_eq!(deltas.iter().any(|d| d.index == producer_page), sparse);
            // Every touched readers page must lie in the upper half and have 0 page_records!
            let mut rec_map: BTreeMap<Key, usize, _> = BTreeMap::new_in(alloc);
            for (k, recs) in enc_v2.page_records() {
                rec_map.insert(k, recs.len());
            }
            for &(cid, _) in producer_cells.iter() {
                let rp = readers_page_of(&cid, bits);
                assert!(rp >= half, "readers page {rp} must be in upper half >= {half}");
                let delta = deltas.iter().find(|d| d.index == rp).require("readers page must be updated");
                assert_eq!(rec_map.get(&delta.new).copied().unwrap_or(0), 0, "readers page {rp} must have 0 RECORDS");
            }

            // Only a sparse producer needs a new page to carry its first stamps.
            drop(edit_kept);
            drop(edit_causes);
            drop(stored);
            drop(opened);
            for (k, b) in enc_v2.puts.iter() {
                store.insert(*k, SVec::from_slice_in(b, alloc));
            }
            let root_v2 = decode_root_with(
                Sealed::hashed(enc_v2.root, &store[&enc_v2.root]).require("root v2"),
                |k| store.get(&k).map(|b| Sealed::hashed(k, b)),
                alloc,
            )
            .require("decode root v2");
            assert_eq!(
                page_key_in(&root_v2, producer_page, &store) != producer_page_key_v1,
                sparse
            );
            // Verify every cell's readers list includes `added_body`.
            for &(cid, _) in producer_cells.iter() {
                let rp = readers_page_of(&cid, bits);
                let rk = page_key_in(&root_v2, rp, &store);
                let vp = VerifiedPage::open_whole(Sealed::hashed(rk, &store[&rk]).require("rp"), rp, bits).require("open_whole rp");
                assert!(vp.readers(&cid).any(|r| r == added_body), "added_body must be in readers of {cid:?}");
            }
            let decoded = decode(enc_v2.root, |k| store.get(&k).map(|b| Sealed::hashed(k, b)), alloc).require("decode v2");
            for &(cid, digest) in producer_cells.iter() {
                assert_eq!(decoded.answer.cells.get(&cid), Some(&(digest, Gen(1))));
            }
            assert_eq!(encode_at_bits(&decoded, bits, alloc).root, enc_v2.root, "round-trip v2 at bits={bits}");
        }
    }

    #[test]
    fn compact_decode_hydrates_full_cell_digests_and_standing_reads() {
        let alloc = blaze_own::testing::heap().shared();
        let prod_file = Name::new(Kind::FileItems, ContentId::of("hydrate file", b"prod.rs"));
        let reader_file = Name::new(Kind::FileItems, ContentId::of("hydrate file", b"reader.rs"));
        let producer = Name::new(Kind::Signature, ContentId::of("hydrate task", b"producer"));
        let reader = Name::new(Kind::BodyCheck, ContentId::of("hydrate task", b"reader"));

        let standing_cell = Cell([0x11; 16]);
        let owed_cell = Cell([0x22; 16]);
        let newer_cell = Cell([0x33; 16]);
        let absent_cell = Cell([0x44; 16]);

        let standing_cid = CellId { of: producer, cell: standing_cell };
        let owed_cid = CellId { of: producer, cell: owed_cell };
        let newer_cid = CellId { of: producer, cell: newer_cell };
        let absent_cid = CellId { of: producer, cell: absent_cell };

        // Full 32-byte digests with non-zero upper 16 bytes so half-zeroed 16-byte prefixes fail.
        let standing_digest = ContentId::of("hydrate digest", b"standing");
        let owed_digest = ContentId::of("hydrate digest", b"owed");
        let newer_digest = ContentId::of("hydrate digest", b"newer");
        assert_ne!(&standing_digest.0[16..], &[0u8; 16]);
        assert_ne!(&owed_digest.0[16..], &[0u8; 16]);
        assert_ne!(&newer_digest.0[16..], &[0u8; 16]);

        let prod_src = ContentId::of("hydrate src", b"prod");
        let prod_out = ContentId::of("hydrate out", b"prod");
        let reader_src = ContentId::of("hydrate src", b"reader");
        let reader_out = ContentId::of("hydrate out", b"reader");

        let mut kept = Kept::new_in(alloc);
        kept.answer.serial = Gen(4);

        let mut defines = Vec::new_in(alloc);
        defines.push((standing_cell, standing_digest));
        defines.push((owed_cell, owed_digest));
        defines.push((newer_cell, newer_digest));
        kept.answer.cells.insert(standing_cid, (standing_digest, Gen(2)));
        kept.answer.cells.insert(owed_cid, (owed_digest, Gen(2)));
        kept.answer.cells.insert(newer_cid, (newer_digest, Gen(4)));
        kept.answer.owed_cells.insert(owed_cid, Gen(2));

        kept.answer.rows.insert(
            producer,
            Row {
                key: Key(prod_src),
                phase: Phase::new(Stage::Heads, 0),
                file: prod_file,
                source: prod_src,
                out: prod_out,
                serial: Gen(4),
                defines,
                reads: Vec::new_in(alloc),
                by_cell: Vec::new_in(alloc),
                findings: 0,
                inline: false,
                failed: false,
            },
        );
        kept.causes.insert(producer, (Gen(4), Cause::KeyMoved));
        kept.records.insert(producer, Key(prod_out));
        let mut prod_members = Vec::new_in(alloc);
        prod_members.push(producer);
        kept.answer.by_file.insert(prod_file, prod_members);
        kept.places.insert(prod_file, FilePlace { unit: prod_file, edition: 3, flags: 0 });

        let mut reads = Vec::new_in(alloc);
        reads.push((standing_cid, standing_digest));
        reads.push((owed_cid, blaze_drive::key::ABSENT));
        reads.push((newer_cid, blaze_drive::key::ABSENT));
        reads.push((absent_cid, blaze_drive::key::ABSENT));
        let by_cell = crate::engine::by_cell(reader, &reads, alloc).require("distinct reads");
        kept.answer.rows.insert(
            reader,
            Row {
                key: Key(reader_src),
                phase: Phase::new(Stage::Bodies, 0),
                file: reader_file,
                source: reader_src,
                out: reader_out,
                serial: Gen(3),
                defines: Vec::new_in(alloc),
                reads,
                by_cell,
                findings: 0,
                inline: false,
                failed: false,
            },
        );
        kept.causes.insert(reader, (Gen(3), Cause::New));
        kept.records.insert(reader, Key(reader_out));
        let mut reader_members = Vec::new_in(alloc);
        reader_members.push(reader);
        kept.answer.by_file.insert(reader_file, reader_members);
        kept.places.insert(reader_file, FilePlace { unit: reader_file, edition: 3, flags: 0 });

        let mut rpairs = Vec::new_in(alloc);
        rpairs.push((standing_cid, reader));
        rpairs.push((owed_cid, reader));
        rpairs.push((newer_cid, reader));
        rpairs.push((absent_cid, reader));
        kept.answer.readers = Readers::from_pairs(rpairs, alloc);

        let mut tasks = TaskTable::new_in(alloc);
        let encoded = encode_compact(&kept, &mut tasks, None, alloc).require("encode_compact");
        let mut store: BTreeMap<Key, &[u8], _> = BTreeMap::new_in(alloc);
        for (k, bytes) in encoded.puts.iter() {
            store.insert(*k, bytes.as_slice());
        }

        let decoded = decode(encoded.root, |k| store.get(&k).map(|b| Sealed::hashed(k, b)), alloc)
            .require("decode compact root");

        // All defined cells recover their full 32-byte digests and original `moved_at` generations.
        assert_eq!(decoded.answer.cells.get(&standing_cid), Some(&(standing_digest, Gen(2))));
        assert_eq!(decoded.answer.cells.get(&owed_cid), Some(&(owed_digest, Gen(2))));
        assert_eq!(decoded.answer.cells.get(&newer_cid), Some(&(newer_digest, Gen(4))));

        // Standing read (`moved_at <= row.serial` and not owed) recovers its full 32-byte digest;
        // owed, newer (`moved_at > row.serial`), and absent reads remain `ABSENT`.
        let decoded_reader = decoded.answer.rows.get(&reader).require("decoded reader row");
        assert_eq!(decoded_reader.read_of(&standing_cid).0, Some(standing_digest));
        assert_eq!(decoded_reader.read_of(&owed_cid).0, Some(blaze_drive::key::ABSENT));
        assert_eq!(decoded_reader.read_of(&newer_cid).0, Some(blaze_drive::key::ABSENT));
        assert_eq!(decoded_reader.read_of(&absent_cid).0, Some(blaze_drive::key::ABSENT));
    }

    #[test]
    fn encode_compact_par_matches_serial_byte_for_byte_across_workers_and_schedules() {
        let alloc = blaze_own::testing::heap().shared();
        let mut kept = Kept::new_in(alloc);
        kept.answer.serial = Gen(9);
        let phase_heads = Phase::new(Stage::Heads, 0);
        let phase_bodies = Phase::new(Stage::Bodies, 0);

        // Build > 8,200 cells (spanning >= 2 BEX2 chunks) and >= SCAN_PAR_MIN (16,384) read/reader
        // edges so both parallel `ScanRowReads`/`ScanReaders` sharding and parallel `BEX2` chunk
        // encoding are causally exercised (Rule 23).
        let num_producers: u32 = 128;
        let cells_per_producer: u32 = 66; // 128 * 66 = 8,448 cells (> 8,192 -> 2 BEX2 chunks!)
        let mut hot_cells = guarded_column(0, alloc.local());
        for p in 0..num_producers {
            let file = Name::new(Kind::FileItems, ContentId::of("cpar prod file", &(p % 8).to_le_bytes()));
            let name = Name::new(Kind::Signature, ContentId::of("cpar prod", &p.to_le_bytes()));
            let src = ContentId::of("cpar prod src", &p.to_le_bytes());
            let out = ContentId::of("cpar prod out", &p.to_le_bytes());
            let mut defines = Vec::new_in(alloc);
            for c in 0..cells_per_producer {
                let mut raw = [0u8; 16];
                raw[..4].copy_from_slice(&p.to_le_bytes());
                raw[4..8].copy_from_slice(&c.to_le_bytes());
                let cell = Cell(raw);
                let cid = CellId { of: name, cell };
                defines.push((cell, out));
                kept.answer.cells.insert(cid, (out, Gen(9)));
                if c < 2 {
                    with alloc = alloc.local() { hot_cells.push((cid, out)) };
                }
            }
            kept.answer.by_file.entry(file).or_insert_with(|| Vec::new_in(alloc)).push(name);
            kept.places.insert(file, FilePlace { unit: file, edition: 3, flags: 1 });
            kept.answer.rows.insert(
                name,
                Row {
                    key: Key(src),
                    phase: phase_heads,
                    file,
                    source: src,
                    out,
                    serial: Gen(9),
                    defines,
                    reads: Vec::new_in(alloc),
                    by_cell: Vec::new_in(alloc),
                    findings: 0,
                    inline: false,
                    failed: false,
                },
            );
            kept.causes.insert(name, (Gen(9), Cause::New));
            kept.records.insert(name, Key(out));
        }

        // An absent observation must still have a reverse edge.
        let orphan_read_owner = Name::new(Kind::Signature, ContentId::of("cpar orphan owner", b"o"));
        let orphan_read_cid = CellId { of: orphan_read_owner, cell: Cell([0xAB; 16]) };

        // 160 body tasks each reading 128 hot cells => 20,480 read & reader edges (>= SCAN_PAR_MIN).
        let mut reader_pairs = Vec::new_in(alloc);
        let num_bodies: u32 = 160;
        for b in 0..num_bodies {
            let file = Name::new(Kind::FileItems, ContentId::of("cpar body file", &(b % 12).to_le_bytes()));
            let name = Name::new(Kind::BodyCheck, ContentId::of("cpar body", &b.to_le_bytes()));
            let src = ContentId::of("cpar body src", &b.to_le_bytes());
            let out = ContentId::of("cpar body out", &b.to_le_bytes());
            let mut reads = Vec::new_in(alloc);
            let mut by_cell = Vec::new_in(alloc);
            for k in 0..128usize {
                let idx = (usize::try_from(b).unwrap_or(0) + k * 2) % hot_cells.len();
                let (cid, dig) = hot_cells[idx];
                reads.push((cid, dig));
                by_cell.push(u32::try_from(k).unwrap_or(0));
                reader_pairs.push((cid, name));
                if k == 0 && b % 16 == 0 {
                    kept.answer.reader_blooms.insert((cid, name), ModBloom(0x00FF_00FF_00FF_00FFu128));
                }
            }
            if b == 0 {
                reads.push((orphan_read_cid, blaze_drive::key::ABSENT));
                by_cell.push(128);
                reader_pairs.push((orphan_read_cid, name));
            }
            kept.answer.by_file.entry(file).or_insert_with(|| Vec::new_in(alloc)).push(name);
            kept.places.insert(file, FilePlace { unit: file, edition: 3, flags: 0 });
            kept.answer.rows.insert(
                name,
                Row {
                    key: Key(src),
                    phase: phase_bodies,
                    file,
                    source: src,
                    out,
                    serial: Gen(9),
                    defines: Vec::new_in(alloc),
                    reads,
                    by_cell,
                    findings: b % 4,
                    inline: false,
                    failed: false,
                },
            );
            let cause = if b == 1 {
                let moved_cid = CellId {
                    of: Name::new(Kind::Signature, ContentId::of("cpar moved owner", b"m")),
                    cell: Cell([0xCD; 16]),
                };
                Cause::ReadMoved { read: moved_cid, was: src, now: out }
            } else {
                Cause::New
            };
            kept.causes.insert(name, (Gen(9), cause));
            kept.records.insert(name, Key(out));
        }

        // Synthetic reader present ONLY in `answer.readers` (absent from `answer.rows`) to verify
        // `ScanReaders` extra-name discovery.
        let ghost_reader = Name::new(Kind::BodyCheck, ContentId::of("cpar ghost reader", b"g"));
        reader_pairs.push((hot_cells[0].0, ghost_reader));
        kept.answer.readers = Readers::from_pairs(reader_pairs, alloc);
        for names in kept.answer.by_file.values_mut() {
            names.sort_unstable();
        }
        let owed_file = Name::new(Kind::FileItems, ContentId::of("cpar owed file", b"of"));
        let owed_task = Name::new(Kind::BodyCheck, ContentId::of("cpar owed task", b"ot"));
        kept.answer.owed_tasks.insert(
            owed_task,
            Planned { name: owed_task, phase: phase_bodies, source: ContentId::of("cpar os", b"s"), file: owed_file },
        );
        kept.answer.owed_cells.insert(CellId { of: owed_task, cell: Cell([0x55; 16]) }, Gen(9));

        let synthetic_crc = |k: &[u8; 32], bytes: &[u8]| -> u32 {
            let mut h = u32::from_le_bytes([k[0], k[1], k[2], k[3]]) ^ bep7::sat_u32(bytes.len());
            for &b in bytes.iter().take(64) {
                h = h.rotate_left(5).wrapping_add(u32::from(b));
            }
            h
        };

        // 1. Serial `encode_compact` reference.
        let mut serial_tasks = TaskTable::new_in(alloc);
        let serial = encode_compact(&kept, &mut serial_tasks, None, alloc).require("serial encode_compact");
        assert!(serial.task_chunks.len() >= 2, "must exercise multi-chunk BEX2 TaskTable");

        // 2. Single-worker reversed `encode_compact_par` with CRC callback + causal fan-out checks.
        let mut rev_tasks = TaskTable::new_in(alloc);
        let mut part_jobs_seen = 0usize;
        let mut page_jobs_seen = 0usize;
        let par_rev_out = encode_compact_par(
            &kept,
            &mut rev_tasks,
            None,
            |_| None,
            alloc,
            |part_jobs| {
                part_jobs_seen = part_jobs.len();
                let mut out = Vec::with_capacity_in(part_jobs.len(), alloc);
                for job in part_jobs.iter().rev() {
                    out.push(job.run(alloc));
                }
                out
            },
            |jobs| {
                page_jobs_seen = jobs.len();
                let mut out = Vec::with_capacity_in(jobs.len(), alloc);
                for job in jobs.iter().rev() {
                    out.push(job.run_in_with_crc(alloc, alloc, Some(synthetic_crc)));
                }
                out
            },
        )
        .require("reversed encode_compact_par");
        // Causal proof (Rule 23): sharded edge scans fanned out into `run_parts`, and `BEX2`
        // task chunks fanned out into `run_pages`.
        assert!(
            part_jobs_seen >= SECTIONS + 4,
            "expected sharded scan jobs in run_parts (saw {part_jobs_seen})"
        );
        assert_eq!(
            page_jobs_seen,
            bep7::sat_usize(serial.live_pages) + serial.task_chunks.len(),
            "run_pages must execute both live BEP9 pages and BEX2 TaskChunks in parallel"
        );

        // 3. Deterministic 4-worker striped & interleaved execution order (simulating N=4 workers
        // completing shards/pages/chunks out of order without spawning threads).
        let mut mt_tasks = TaskTable::new_in(alloc);
        let par_mt_out = encode_compact_par(
            &kept,
            &mut mt_tasks,
            None,
            |_| None,
            alloc,
            |part_jobs| {
                let mut out = Vec::with_capacity_in(part_jobs.len(), alloc);
                for worker in (0..4usize).rev() {
                    let mut idx = worker;
                    while idx < part_jobs.len() {
                        out.push(part_jobs[idx].run(alloc));
                        idx += 4;
                    }
                }
                out
            },
            |jobs| {
                let mut out = Vec::with_capacity_in(jobs.len(), alloc);
                for worker in (0..4usize).rev() {
                    let mut idx = worker;
                    while idx < jobs.len() {
                        out.push(jobs[idx].run_in_with_crc(alloc, alloc, Some(synthetic_crc)));
                        idx += 4;
                    }
                }
                out
            },
        )
        .require("4-worker interleaved encode_compact_par");

        for (label, par_out) in [("reversed-1w", &par_rev_out), ("shuffled-4w", &par_mt_out)] {
            let par = &par_out.encoded;
            assert_eq!(par_out.page_crcs.len(), bep7::sat_usize(par.task_puts), "{label} page_crcs len");
            for (i, crc) in par_out.page_crcs.iter().enumerate() {
                let (pk, pb) = &par.puts[i];
                assert_eq!(*crc, Some(synthetic_crc(&pk.0.0, pb.as_slice())), "{label} CRC mismatch at page {i}");
            }
            assert_eq!(serial.root, par.root, "{label} root must match serial byte-for-byte");
            assert_eq!(serial.bits, par.bits, "{label} bits");
            assert_eq!(serial.bytes, par.bytes, "{label} bytes");
            assert_eq!(serial.live_pages, par.live_pages, "{label} live_pages");
            assert_eq!(serial.pages, par.pages, "{label} pages");
            assert_eq!(serial.page_shards, par.page_shards, "{label} page_shards");
            assert_eq!(serial.task_chunks, par.task_chunks, "{label} task_chunks");
            assert_eq!(serial.tree_keys, par.tree_keys, "{label} tree_keys");
            assert_eq!(serial.task_puts, par.task_puts, "{label} task_puts");
            assert_eq!(serial.puts.len(), par.puts.len(), "{label} puts len");
            for ((sk, sb), (pk, pb)) in serial.puts.iter().zip(par.puts.iter()) {
                assert_eq!(sk, pk, "{label} put key mismatch");
                assert_eq!(sb.as_slice(), pb.as_slice(), "{label} put bytes mismatch");
            }
        }

        // Round-trip `decode_compact` over multi-threaded `par_mt_out.encoded.puts`.
        let mut store: BTreeMap<Key, &[u8], _> = BTreeMap::new_in(alloc);
        for (k, bytes) in par_mt_out.encoded.puts.iter() {
            store.insert(*k, bytes.as_slice());
        }
        let (decoded, decoded_tasks) =
            decode_compact(par_mt_out.encoded.root, |k| store.get(&k).map(|b| Sealed::hashed(k, b)), alloc)
                .require("decode_compact after encode_compact_par");
        assert_eq!(decoded_tasks.live_count(), serial_tasks.live_count());
        assert_eq!(decoded_tasks.cell_count(), serial_tasks.cell_count());
        assert!(decoded_tasks.id_of(ghost_reader).is_some(), "ghost reader must be interned");
        assert!(decoded_tasks.cell_no_of(&orphan_read_cid).is_some(), "orphan read cell must be interned");
        let mut re_tasks = TaskTable::new_in(alloc);
        let reencoded = encode_compact(&decoded, &mut re_tasks, None, alloc).require("re-encode");
        assert_eq!(reencoded.root, par_mt_out.encoded.root, "round-trip must preserve compact root");
    }

    #[test]
    fn encode_compact_par_with_prepopulated_nonmonotonic_task_table_matches_serial() {
        let alloc = blaze_own::testing::heap().shared();
        let mut kept = Kept::new_in(alloc);
        kept.answer.serial = Gen(5);
        let phase = Phase::new(Stage::Bodies, 0);
        let mut task_names = guarded_column(32, alloc.local());
        let mut reader_pairs = Vec::new_in(alloc);
        for i in 0..32u32 {
            let file = Name::new(Kind::FileItems, ContentId::of("nonmono file", &(i % 4).to_le_bytes()));
            let name = Name::new(Kind::BodyCheck, ContentId::of("nonmono task", &i.to_le_bytes()));
            with alloc = alloc.local() { task_names.push(name) };
            let src = ContentId::of("nonmono src", &i.to_le_bytes());
            let out = ContentId::of("nonmono out", &i.to_le_bytes());
            let cell = Cell(digest_prefix16(&ContentId::of("nonmono cell", &i.to_le_bytes())));
            let cid = CellId { of: name, cell };
            let mut defines = Vec::new_in(alloc);
            defines.push((cell, out));
            let mut reads = Vec::new_in(alloc);
            let mut by_cell = Vec::new_in(alloc);
            if i > 0 {
                let prev = task_names[usize::try_from(i - 1).unwrap_or(0)];
                let prev_cell = Cell(digest_prefix16(&ContentId::of("nonmono cell", &(i - 1).to_le_bytes())));
                let prev_id = CellId { of: prev, cell: prev_cell };
                reads.push((prev_id, ContentId::of("nonmono out", &(i - 1).to_le_bytes())));
                by_cell.push(0);
                reader_pairs.push((prev_id, name));
            }
            kept.answer.cells.insert(cid, (out, Gen(5)));
            kept.answer.by_file.entry(file).or_insert_with(|| Vec::new_in(alloc)).push(name);
            kept.places.insert(file, FilePlace { unit: file, edition: 3, flags: 0 });
            kept.answer.rows.insert(
                name,
                Row {
                    key: Key(src),
                    phase,
                    file,
                    source: src,
                    out,
                    serial: Gen(5),
                    defines,
                    reads,
                    by_cell,
                    findings: 0,
                    inline: false,
                    failed: false,
                },
            );
            kept.causes.insert(name, (Gen(5), Cause::New));
            kept.records.insert(name, Key(out));
        }
        kept.answer.readers = Readers::from_pairs(reader_pairs, alloc);
        for names in kept.answer.by_file.values_mut() {
            names.sort_unstable();
        }

        // Pre-populate both TaskTables in strictly REVERSE Name order (plus one tombstoned task)
        // so `TaskId` is non-monotonic with `Name` and `tasks_monotonic == false`.
        task_names.sort_unstable();
        let make_prepopulated = || {
            let mut t = TaskTable::new_in(alloc);
            let retired = Name::new(Kind::BodyCheck, ContentId::of("nonmono retired", b"r"));
            let _ = t.intern(retired).require("intern retired");
            for &n in task_names.iter().rev().take(16) {
                let _ = t.intern(n).require("intern rev");
            }
            let _ = t.tombstone(retired);
            t
        };

        let mut t_serial = make_prepopulated();
        let serial = encode_compact(&kept, &mut t_serial, None, alloc).require("serial nonmono");

        let mut t_par = make_prepopulated();
        let par = encode_compact_par(
            &kept,
            &mut t_par,
            None,
            |_| None,
            alloc,
            |jobs| {
                let mut out = Vec::with_capacity_in(jobs.len(), alloc);
                for job in jobs.iter().rev() {
                    out.push(job.run(alloc));
                }
                out
            },
            |jobs| {
                let mut out = Vec::with_capacity_in(jobs.len(), alloc);
                for job in jobs.iter().rev() {
                    out.push(job.run(alloc));
                }
                out
            },
        )
        .require("par nonmono")
        .encoded;

        assert_eq!(serial.root, par.root);
        assert_eq!(serial.task_chunks, par.task_chunks);
        assert_eq!(serial.puts.len(), par.puts.len());
        for ((sk, sb), (pk, pb)) in serial.puts.iter().zip(par.puts.iter()) {
            assert_eq!(sk, pk);
            assert_eq!(sb.as_slice(), pb.as_slice());
        }
    }

    /// Rule-23 causal test: querying 10 keys on a 50,000-row compact `BEP9` + `BEX2` prior answer
    /// must touch and hash only `O(|Q|)` pages/rows (`rows_hashed <= 50`, NOT `50,000`), reject
    /// non-matching digests via the inline 16-byte `CELLS` prefix with 0 `Ask::Row` opens, answer
    /// `Overlay::saw` on moved cells with 0 `read_of_gen` comparisons, and scan `READERS` blooms
    /// in a single page lookup instead of per-reader rescans.
    #[test]
    fn large_compact_answer_queries_only_requested_keys_without_full_store_rehash() {
        use core::sync::atomic::{AtomicUsize, Ordering};
        use std::sync::OnceLock;

        let alloc = blaze_own::testing::heap().shared();
        let make_id = |seed: u64, n: u32| -> ContentId {
            // Deterministic SplitMix64 mixing so leading page bits spread uniformly across pages
            // without burning 50k BLAKE3 calls during test fixture construction.
            let mix = |mut x: u64| -> u64 {
                x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
                x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
                x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
                x ^ (x >> 31)
            };
            let w0 = mix(seed ^ u64::from(n));
            let w1 = mix(w0);
            let w2 = mix(w1);
            let w3 = mix(w2);
            let mut b = [0u8; 32];
            b[0..8].copy_from_slice(&w0.to_le_bytes());
            b[8..16].copy_from_slice(&w1.to_le_bytes());
            b[16..24].copy_from_slice(&w2.to_le_bytes());
            b[24..32].copy_from_slice(&w3.to_le_bytes());
            ContentId(b)
        };

        const TOTAL_ROWS: u32 = 50_000;
        const QUERIED: usize = 10;
        const BLOOM_READERS: u32 = 32;

        let mut kept = Kept::new_in(alloc);
        kept.answer.serial = Gen(7);
        let phase = Phase::new(Stage::Bodies, 0);
        let hub_file = Name::new(Kind::FileItems, make_id(0x1111, 0));
        let hub_name = Name::new(Kind::CrateScope, make_id(0x2222, 0));
        let hub_cell = Cell([0x55; 16]);
        let hub_cid = CellId { of: hub_name, cell: hub_cell };
        let hub_out = make_id(0x3333, 0);
        let hub_src = make_id(0x4444, 0);

        let mut hub_defs = Vec::with_capacity_in(1, alloc);
        hub_defs.push((hub_cell, hub_out));
        kept.answer.cells.insert(hub_cid, (hub_out, Gen(7)));
        kept.answer.rows.insert(
            hub_name,
            Row {
                key: Key(hub_src),
                phase: Phase::new(Stage::Names, 0),
                file: hub_file,
                source: hub_src,
                out: hub_out,
                serial: Gen(7),
                defines: hub_defs,
                reads: Vec::new_in(alloc),
                by_cell: Vec::new_in(alloc),
                findings: 0,
                inline: false,
                failed: false,
            },
        );
        kept.answer.by_file.entry(hub_file).or_insert_with(|| Vec::new_in(alloc)).push(hub_name);
        kept.places.insert(hub_file, FilePlace { unit: hub_file, edition: 3, flags: 0 });
        kept.records.insert(hub_name, Key(hub_out));

        let mut queried_rows = guarded_column(QUERIED, alloc.local());
        let mut bloom_reader_names = guarded_column(usize::try_from(BLOOM_READERS).require("reader count"), alloc.local());
        let mut expected_even_readers = guarded_column(usize::try_from(BLOOM_READERS / 2).require("even reader count"), alloc.local());
        let mut reader_pairs: SVec<'_, (CellId, Name)> = Vec::with_capacity_in(usize::try_from(BLOOM_READERS).unwrap_or(0), alloc);
        let stride = TOTAL_ROWS / u32::try_from(QUERIED).unwrap_or(1);

        for i in 1..TOTAL_ROWS {
            let file_id = i / 50 + 1;
            let file = Name::new(Kind::FileItems, make_id(0x1111, file_id));
            let name = Name::new(Kind::BodyCheck, make_id(0x5555, i));
            let src = make_id(0x6666, i);
            let out = make_id(0x7777, i);
            let mut cbytes = [0u8; 16];
            cbytes[..4].copy_from_slice(&i.to_le_bytes());
            let cell = Cell(cbytes);
            let cid = CellId { of: name, cell };

            let mut defines = Vec::with_capacity_in(1, alloc);
            defines.push((cell, out));
            let mut reads = Vec::new_in(alloc);
            let mut by_cell = Vec::new_in(alloc);
            if i <= BLOOM_READERS {
                reads.push((hub_cid, hub_out));
                by_cell.push(0u32);
                reader_pairs.push((hub_cid, name));
                // Even readers watch bit 1, odd readers watch bit 2.
                let bit = if i % 2 == 0 {
                    with alloc = alloc.local() { expected_even_readers.push(name) };
                    1u128 << 1
                } else {
                    1u128 << 2
                };
                kept.answer.reader_blooms.insert((hub_cid, name), crate::overlay::ModBloom(bit));
                with alloc = alloc.local() { bloom_reader_names.push(name) };
            }
            kept.answer.cells.insert(cid, (out, Gen(7)));
            kept.answer.by_file.entry(file).or_insert_with(|| Vec::new_in(alloc)).push(name);
            kept.places.entry(file).or_insert(FilePlace { unit: file, edition: 3, flags: 0 });
            kept.answer.rows.insert(
                name,
                Row {
                    key: Key(src),
                    phase,
                    file,
                    source: src,
                    out,
                    serial: Gen(7),
                    defines,
                    reads,
                    by_cell,
                    findings: 0,
                    inline: false,
                    failed: false,
                },
            );
            kept.records.insert(name, Key(out));
            if i % stride == 1 && queried_rows.len() < QUERIED {
                with alloc = alloc.local() { queried_rows.push((name, cid, out)) };
            }
        }
        assert_eq!(queried_rows.len(), QUERIED);
        kept.answer.readers = crate::engine::Readers::from_pairs(reader_pairs, alloc);
        for members in kept.answer.by_file.values_mut() {
            members.sort_unstable();
        }
        bloom_reader_names.sort_unstable();
        expected_even_readers.sort_unstable();

        // Encode all 50,000 rows into compact BEP9 + BEX2 at `MOST_BITS` (32,768 content pages,
        // ~1.5 rows/page average).
        let mut tasks = TaskTable::new_in(alloc);
        let encoded = encode_compact_at_bits(&kept, &mut tasks, MOST_BITS, alloc).require("encode 50k compact");
        let mut store: BTreeMap<Key, &[u8], _> = BTreeMap::new_in(alloc);
        for (k, bytes) in encoded.puts.iter() {
            store.insert(*k, bytes.as_slice());
        }
        let root = decode_root_with(
            Sealed::hashed(encoded.root, store.get(&encoded.root).copied().require("root bytes")).require("sealed root"),
            |k| store.get(&k).map(|b| Sealed::hashed(k, b)),
            alloc,
        )
        .require("decode root");
        let decoded_tasks = TaskTable::decode_all(
            &root.task_chunks,
            |k| store.get(&k).map(|b| Sealed::hashed(k, b)),
            alloc,
        )
        .require("decode task table");

        struct CountingStored<'p, 'locks> {
            root: &'p Root<'p>,
            tasks: &'p TaskTable<'p>,
            store: &'p BTreeMap<Key, &'p [u8], SharedAlloc<'static>>,
            shard_locks: &'locks [OnceLock<RadixShard<'static>>],
            page_locks: &'locks [OnceLock<blaze_own::Box<VerifiedPage<'p>, SharedAlloc<'static>>>],
            alloc: SharedAlloc<'static>,
            pages_hashed: AtomicUsize,
            rows_hashed: AtomicUsize,
            row_asks: AtomicUsize,
            readers_asks: AtomicUsize,
            header_calls: AtomicUsize,
        }

        impl<'p> CountingStored<'p, '_> {
            fn page_at(&self, index: usize) -> Result<Option<&VerifiedPage<'p>>, PagesError> {
                let page_key = if !self.root.is_radix() {
                    self.root.pages.get(index).copied().unwrap_or_default()
                } else {
                    let (shard_idx, slot_idx) = Root::shard_of(index);
                    let shard_key = self.root.page_shards.get(shard_idx).copied().unwrap_or_default();
                    if shard_key == Key::default() {
                        return Ok(None);
                    }
                    let shard_lock = self.shard_locks.get(shard_idx).ok_or(PagesError::Count {
                        page: ROOT_PAGE,
                        count: u32::try_from(shard_idx).unwrap_or(u32::MAX),
                    })?;
                    let shard = shard_lock.get_or_init(|| {
                        let bytes = self.store.get(&shard_key).copied().require("shard bytes");
                        let sealed = Sealed::hashed(shard_key, bytes).require("radix shard");
                        decode_radix_shard(sealed, u32::try_from(shard_idx).unwrap_or(u32::MAX), self.root.bits, self.alloc)
                            .require("decode shard")
                    });
                    shard.keys.get(slot_idx).copied().unwrap_or_default()
                };
                if page_key == Key::default() {
                    return Ok(None);
                }
                let lock = self.page_locks.get(index).ok_or(PagesError::Count {
                    page: ROOT_PAGE,
                    count: u32::try_from(index).unwrap_or(u32::MAX),
                })?;
                let vp = lock.get_or_init(|| {
                    let bytes = self.store.get(&page_key).copied().require("page bytes");
                    let sealed = Sealed::hashed(page_key, bytes).require("sealed page");
                    let opened = VerifiedPage::open(sealed, u32::try_from(index).unwrap_or(u32::MAX), self.root.bits)
                        .require("open compact page");
                    self.pages_hashed.fetch_add(1, Ordering::Relaxed);
                    self.rows_hashed.fetch_add(opened.row_task_ids().count(), Ordering::Relaxed);
                    blaze_own::Box::new_in(opened, self.alloc)
                });
                Ok(Some(vp))
            }
        }

        impl crate::StoredPages for CountingStored<'_, '_> {
            fn page(&self, name: Name) -> Result<Option<&VerifiedPage<'_>>, PagesError> {
                self.page_at(usize::try_from(content_page_of(name, self.root.bits)).unwrap_or(usize::MAX))
            }
            fn page_for(&self, name: Name, ask: crate::Ask) -> Result<Option<&VerifiedPage<'_>>, PagesError> {
                match ask {
                    crate::Ask::Row => {
                        self.row_asks.fetch_add(1, Ordering::Relaxed);
                    }
                    crate::Ask::Readers => {
                        self.readers_asks.fetch_add(1, Ordering::Relaxed);
                    }
                    crate::Ask::Cell(_) | crate::Ask::Header | crate::Ask::File | crate::Ask::PlannedKey
                    | crate::Ask::Witness | crate::Ask::Unsaid => {}
                }
                self.page_at(usize::try_from(page_for_ask(name, ask, self.root.bits)).unwrap_or(usize::MAX))
            }
            fn task_table(&self) -> Result<Option<&TaskTable<'_>>, PagesError> {
                Ok(Some(self.tasks))
            }
            fn header(&self, name: Name) -> Result<Option<Header>, PagesError> {
                self.header_calls.fetch_add(1, Ordering::Relaxed);
                let Some(page) = self.page_at(usize::try_from(content_page_of(name, self.root.bits)).unwrap_or(usize::MAX))? else {
                    return Ok(None);
                };
                let Some(row) = page.try_row(name, Some(self.tasks))? else {
                    return Ok(None);
                };
                Ok(Some(Header {
                    facts: row.facts,
                    reads: u32::try_from(row.reads_len()).unwrap_or(u32::MAX),
                    defines: u32::try_from(row.defines().len()).unwrap_or(u32::MAX),
                    record: page.record_with_tasks(name, self.tasks),
                }))
            }
            fn finding(&self, _: Name) -> Option<u32> {
                None
            }
            fn refusal(&self) -> Option<PagesError> {
                None
            }
            fn visit_rows(&self, _: &mut dyn FnMut(Name) -> Result<(), crate::LastError>) -> Result<(), crate::LastError> {
                panic!("causal test must never perform an exhaustive visit_rows scan")
            }
        }

        let mut shard_locks = job_buffer(root.page_shards.len(), alloc);
        let mut page_locks = job_buffer(root.page_count(), alloc);
        with alloc = alloc.local() {
            shard_locks.extend_from_iter((0..root.page_shards.len()).map(|_| OnceLock::new()));
            page_locks.extend_from_iter((0..root.page_count()).map(|_| OnceLock::new()));
        }
        let counting = CountingStored {
            root: &root,
            tasks: &decoded_tasks,
            store: &store,
            shard_locks: shard_locks.as_slice(),
            page_locks: page_locks.as_slice(),
            alloc,
            pages_hashed: AtomicUsize::new(0),
            rows_hashed: AtomicUsize::new(0),
            row_asks: AtomicUsize::new(0),
            readers_asks: AtomicUsize::new(0),
            header_calls: AtomicUsize::new(0),
        };
        let answer = Answer::from_pages(&counting, root.serial, alloc);

        // 1. Query 10 keys out of 50,000: O(|Q|) pages & rows hashed, NOT 50,000!
        for &(name, cid, expected_out) in queried_rows.iter() {
            let facts = answer.row_facts(name).require("row_facts").require("row exists");
            assert_eq!(facts.out, expected_out);
            // Verify 16-byte prefix fast path AND full 32-byte tail verification on prefix collision.
            let different = ContentId([0xEE; 32]);
            let mut same_prefix_diff_tail = expected_out.0;
            same_prefix_diff_tail[31] ^= 0xFF;
            assert!(!crate::LastAnswer::content_eq(&answer, cid, &different));
            assert!(!crate::LastAnswer::content_eq(&answer, cid, &ContentId(same_prefix_diff_tail)));
            assert!(crate::LastAnswer::content_eq(&answer, cid, &expected_out));
        }
        let pages_hashed = counting.pages_hashed.load(Ordering::Relaxed);
        let rows_hashed = counting.rows_hashed.load(Ordering::Relaxed);
        assert!(
            pages_hashed <= QUERIED,
            "causal: querying {QUERIED} keys must hash <= {QUERIED} pages, got {pages_hashed}"
        );
        assert!(
            rows_hashed <= 50,
            "causal: querying {QUERIED} keys out of {TOTAL_ROWS} rows must hash <= 50 rows, got {rows_hashed}"
        );
        assert_eq!(
            counting.row_asks.load(Ordering::Relaxed),
            0,
            "causal: row_facts + content_eq must not issue extra Ask::Row lookups"
        );

        // 2. Overlay::saw on a moved cell over compact BEP9 must bypass `read_of_gen` and `header`.
        let mut overlay = crate::Overlay::new_in(answer, Gen(8), crate::Plant::None, alloc).require("overlay");
        let new_hub_out = ContentId([0xDD; 32]);
        overlay.set_cell(hub_cid, Some(new_hub_out));
        let headers_before = counting.header_calls.load(Ordering::Relaxed);
        for &reader in bloom_reader_names.iter().take(10) {
            let (saw, compared) = overlay.saw(reader, hub_cid, new_hub_out).require("saw");
            assert_eq!(saw, Some(false));
            assert_eq!(
                compared, 0,
                "causal: moved cell on compact BEP9 gen_reads row must not scan reads list"
            );
        }
        assert_eq!(
            counting.header_calls.load(Ordering::Relaxed),
            headers_before,
            "causal: saw on moved cell must not call StoredPages::header / row_facts_v7"
        );

        // 3. Batch `wake_with_mask_from_readers` over 32 readers opens the `READERS` page ONCE.
        let readers_before = counting.readers_asks.load(Ordering::Relaxed);
        let mut woken = guard_column(CapVec::new(), alloc.local());
        with alloc = alloc.local() {
            overlay.wake_with_mask_from_readers(
                crate::CellDelta::masked(hub_cid, 1u128 << 1),
                bloom_reader_names.as_slice(),
                &mut woken,
            ).require("wake matching readers");
        }
        assert_eq!(
            woken.as_slice(),
            expected_even_readers.as_slice(),
            "mask `1 << 1` must wake the exact set of even Bloom readers"
        );
        assert_eq!(
            counting.readers_asks.load(Ordering::Relaxed) - readers_before,
            1,
            "causal: wake_with_mask_from_readers must scan the READERS page once, not once per reader"
        );
    }

    #[test]
    fn encode_compact_radix_reuses_unchanged_pages_inside_dirty_shards() {
        let alloc = blaze_own::testing::heap().shared();
        let make_kept = |mutated_idx: Option<u32>, serial: Gen| {
            let mut kept = Kept::new_in(alloc);
            kept.answer.serial = serial;
            let phase = Phase::new(Stage::Bodies, 0);
            let file = Name::new(Kind::FileItems, ContentId::of("radix dedup file", b"f"));
            kept.places.insert(file, FilePlace { unit: file, edition: 3, flags: 0 });
            let mut file_members = Vec::new_in(alloc);
            for i in 0..600u32 {
                let name = Name::new(Kind::BodyCheck, ContentId::of("radix dedup task", &i.to_le_bytes()));
                file_members.push(name);
                let src = ContentId::of("radix dedup src", &i.to_le_bytes());
                let out_tag = if mutated_idx == Some(i) { b"mutated".as_slice() } else { b"base".as_slice() };
                let out = ContentId::of("radix dedup out", &[&i.to_le_bytes()[..], out_tag].concat());
                let row_gen = if mutated_idx == Some(i) { serial } else { Gen(1) };
                kept.answer.rows.insert(
                    name,
                    Row {
                        key: Key(src),
                        phase,
                        file,
                        source: src,
                        out,
                        serial: row_gen,
                        defines: Vec::new_in(alloc),
                        reads: Vec::new_in(alloc),
                        by_cell: Vec::new_in(alloc),
                        findings: 0,
                        inline: false,
                        failed: false,
                    },
                );
                kept.causes.insert(name, (row_gen, Cause::New));
                kept.records.insert(name, Key(out));
            }
            file_members.sort_unstable();
            kept.answer.by_file.insert(file, file_members);
            kept
        };

        let bits = RADIX_FLAT_MAX_BITS + 1; // 10 bits => 4 radix leaf shards of 256 pages each
        let kept_v1 = make_kept(None, Gen(1));
        let mut tasks_v1 = TaskTable::new_in(alloc);
        let enc_v1 = encode_compact_with(
            &kept_v1,
            &mut tasks_v1,
            None,
            Some(bits),
            PagesPlant::None,
            |_| None,
            alloc,
            |jobs| run_parts_serial(jobs, alloc),
            |jobs| run_whole_serial(jobs, alloc),
        )
        .require("v1 radix compact")
        .encoded;
        assert!(enc_v1.is_radix());
        assert!(enc_v1.task_puts > 300, "v1 must span >300 live pages across radix shards, got {}", enc_v1.task_puts);

        let mut store_v1: blaze_own::BTreeMap<Key, SVec<'_, u8>, _> = blaze_own::BTreeMap::new_in(alloc);
        for (k, b) in enc_v1.puts.iter() {
            store_v1.insert(*k, Vec::from_slice_in(b.as_slice(), alloc));
        }
        let get_v1 = |k: Key| store_v1.get(&k).map(|b| Sealed::hashed(k, b.as_slice()));
        let root_v1 = decode_root_with(
            get_v1(enc_v1.root).require("v1 root").require("valid v1 root"),
            get_v1,
            alloc,
        )
        .require("decode v1 root");

        // Edit a single row out of 600 and re-encode via whole-answer compact path reusing `tasks_v1`
        // + `get_v1` radix lookup.
        let kept_v2 = make_kept(Some(42), Gen(2));
        // A supplied failed verification must not be mistaken for an
        // unavailable optional shard. The staged task edit must roll back.
        let mut retry = TaskTable::new_in(alloc);
        let torn = encode_compact_with(
            &kept_v2, &mut retry, Some(&root_v1), Some(bits), PagesPlant::None,
            |key| Some(Sealed::hashed(key, b"cut")), alloc,
            |jobs| run_parts_serial(jobs, alloc),
            |jobs| run_whole_serial(jobs, alloc),
        );
        assert!(matches!(torn, Err(PagesError::Digest { page: ROOT_PAGE, .. })));
        assert_eq!((retry.total_slots(), retry.cell_count()), (0, 0));
        let mut tasks_v2 = tasks_v1.clone_in(alloc);
        let enc_v2 = encode_compact_with(
            &kept_v2,
            &mut tasks_v2,
            Some(&root_v1),
            Some(bits),
            PagesPlant::None,
            get_v1,
            alloc,
            |jobs| run_parts_serial(jobs, alloc),
            |jobs| run_whole_serial(jobs, alloc),
        )
        .require("v2 radix compact")
        .encoded;

        // Without per-page radix dedup, the dirty 256-page shard would rewrite ~100+ unchanged
        // pages. With per-page dedup + reused TaskTable, only the 1 edited row's page is put.
        assert!(
            enc_v2.task_puts <= 2,
            "editing 1 row in a 256-page radix shard must put <= 2 pages, got {}",
            enc_v2.task_puts
        );
        let deltas = enc_v2.page_deltas.as_ref().require("radix whole encode must report exact page_deltas");
        assert_eq!(
            deltas.len(),
            usize::try_from(enc_v2.task_puts).unwrap_or(0),
            "page_deltas must match the exact changed page count"
        );

        // Byte-for-byte root identity against a no-dedup encode using the same TaskTable.
        let mut tasks_ref = tasks_v1;
        let enc_ref = encode_compact_with(
            &kept_v2,
            &mut tasks_ref,
            None,
            Some(bits),
            PagesPlant::None,
            |_| None,
            alloc,
            |jobs| run_parts_serial(jobs, alloc),
            |jobs| run_whole_serial(jobs, alloc),
        )
        .require("v2 ref radix compact")
        .encoded;
        assert_eq!(enc_v2.root, enc_ref.root, "per-page radix dedup must preserve exact root key");
        assert_eq!(enc_v2.page_shards, enc_ref.page_shards, "per-page radix dedup must preserve exact page_shards");
    }
}
