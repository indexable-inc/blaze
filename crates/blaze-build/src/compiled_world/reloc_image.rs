//! BZRW01. All integers are little endian. The four-cache-line header is
//! followed by six 8-aligned sections, with zeroes in the alignment gaps.
//! No native struct is cast onto the mapping, even at an unaligned host address.
//!
//! - Crates: count, 52-byte rows (ordinal, name span, hash, item span), names.
//! - Symbols: item and name counts, u64 seed, dense 12-byte ItemIndexRows,
//!   32-byte (ItemKey, content hash) pairs, key-sorted u32 item ordinals,
//!   u32 MPH pilots and 16-byte exact (parent, name, namespace, item) slots.
//!   The compact_index displacement function uses expanded pilots here.
//!   Full names replace probabilistic fingerprints. Aliases share a row.
//! - Impls: row and bucket counts, 16-byte CompactImplRows, sorted 16-byte
//!   (trait, self head, posting start, count) directory, u32 row ordinals.
//! - Heads and bodies: item count, count + 1 section-relative byte offsets,
//!   packed bytes. Bodyless items consume an empty span and have a sentinel.
//! - Code: function count, 16-byte entries, concatenated code/relocation pairs.
//!   Function ordinals are independent of item ordinals.

use blaze_ids::{ContentId, b3};
use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, AllocFailure, LinearGuard};
use blaze_typeck::ItemKey;

use super::{CrateIdx, LocalItemIdx, ShardItem, WorldFnId, WorldItemId, word};
use crate::guarded::scratch;
use crate::u32_to_usize;

pub const HEADER_SIZE: usize = 256;
const MAGIC: [u8; 8] = *b"BZRW01\0\0";
const VERSION: u32 = 1;
const SIGNED: u32 = 1;
const DIRECTORY: usize = 176;
const ROOT: usize = 224;
const BODYLESS: u32 = u32::MAX;
const DIRECT: u32 = 1 << 31;
const SEED_COUNT: u64 = 64;
const PILOT_COUNT: u32 = 1 << 16;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Section {
    Crates,
    Symbols,
    Impls,
    Heads,
    Bodies,
    Code,
}

use Section::{Bodies, Code, Crates, Heads, Impls, Symbols};

// Wire order and minimum prefix sizes, shared by both sides of the format.
const SECTIONS: [(Section, u32); 6] =
    [(Crates, 4), (Symbols, 16), (Impls, 8), (Heads, 8), (Bodies, 8), (Code, 4)];

impl Section {
    const fn descriptor(self) -> usize {
        let ordinal = match self {
            Crates => 0,
            Symbols => 1,
            Impls => 2,
            Heads => 3,
            Bodies => 4,
            Code => 5,
        };
        DIRECTORY + ordinal * 8
    }

    // Widen before multiplying untrusted counts, even on 32-bit hosts.
    fn table_len(self, rows: u32, auxiliary: u32) -> u64 {
        let n = u64::from(rows);
        match self {
            Crates => 4 + 52 * n,
            Symbols => 16 + 48 * n + 20 * u64::from(auxiliary),
            Impls => 8 + 20 * n + 16 * u64::from(auxiliary),
            Heads | Bodies => 8 + 4 * n,
            Code => 4 + 16 * n,
        }
    }
}

#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SectionRange {
    pub offset: u32,
    pub len: u32,
}

/// Bytes 0..112 identify the format, compiler, target and payload. The
/// signature at 112..176 covers 0..112 concatenated with 176..224. The
/// last 32 bytes store BLAKE3 of bytes 0..224, including the signature.
/// The content digest is BLAKE3 of bytes 256..end, including all padding.
#[repr(C, align(64))]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RelocWorldHeader {
    pub magic: [u8; 8],
    pub version: u32,
    pub flags: u32,
    pub compiler_id: [u8; 32],
    pub target_hash: [u8; 32],
    pub content_digest: [u8; 32],
    pub signature: [u8; 64],
    pub crates: SectionRange,
    pub symbols: SectionRange,
    pub impls: SectionRange,
    pub heads: SectionRange,
    pub bodies: SectionRange,
    pub code_index: SectionRange,
    pub header_digest: [u8; 32],
}

#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ItemIndexRow {
    pub kind_vis_flags: u32,
    pub head_off: u32,
    pub body_off: u32,
}

/// As in blaze-surface, the low six bits hold flags. The high 26 bits
/// select the impl header by item ordinal in the heads table.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CompactImplRow {
    pub impl_id: u32,
    pub trait_id: u32,
    pub self_head_key: u32,
    pub header_off_and_flags: u32,
}

/// Both offsets are relative to the start of the code section.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CodeIndexEntry {
    pub code_off: u32,
    pub code_len: u32,
    pub reloc_off: u32,
    pub reloc_len: u32,
}

const _: () = assert!(size_of::<RelocWorldHeader>() == HEADER_SIZE);
const _: () = assert!(core::mem::align_of::<RelocWorldHeader>() == 64);
const _: () = assert!(size_of::<ItemIndexRow>() == 12);
const _: () = assert!(size_of::<CompactImplRow>() == 16);
const _: () = assert!(size_of::<CodeIndexEntry>() == 16);

/// CrateIdx is the row ordinal. The item spans partition the dense item table.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RelocCrate<'a> {
    pub name: &'a [u8],
    pub hash: ContentId,
    pub first_item: u32,
    pub item_count: u32,
}

#[derive(Clone, Copy, Debug)]
pub struct RelocItem<'a> {
    /// The exported shard payload is the head.
    pub head: ShardItem<'a>,
    pub kind_vis_flags: u32,
    pub body: Option<&'a [u8]>,
}

#[derive(Clone, Copy, Debug)]
pub struct RelocSymbol {
    pub parent_mod: u32,
    pub name_sym: u32,
    pub ns: u8,
    pub item: WorldItemId,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RelocCode<'a> {
    pub code: &'a [u8],
    pub relocations: &'a [u8],
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RelocError {
    Allocation(AllocFailure),
    TooLarge,
    TruncatedHeader,
    Magic,
    Version(u32),
    Flags,
    Misaligned,
    Overlap,
    Bounds,
    Padding,
    HeaderDigest,
    ContentDigest,
    SignatureRequired,
    BadSignature,
    InvalidTable(&'static str),
    DuplicateSymbol,
    PlacementFailed,
}

impl core::fmt::Display for RelocError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "BZRW01 {self:?}")
    }
}

impl core::error::Error for RelocError {}

use RelocError::{Bounds, InvalidTable, TooLarge};

fn narrow(n: usize) -> Result<u32, RelocError> {
    u32::try_from(n).map_err(|_| TooLarge)
}

// Only used for fixed fields inside an already bounded table or header.
fn field<const N: usize>(bytes: &[u8], at: usize) -> [u8; N] {
    match bytes.get(at..).and_then(|tail| super::split_field::<N>(tail)) {
        Some((value, _)) => *value,
        None => [0; N],
    }
}

fn write_at(bytes: &mut [u8], at: usize, data: &[u8]) -> Result<(), RelocError> {
    let end = at.checked_add(data.len()).ok_or(TooLarge)?;
    bytes.get_mut(at..end).ok_or(Bounds)?.copy_from_slice(data);
    Ok(())
}

fn write_word(bytes: &mut [u8], at: usize, n: u32) -> Result<(), RelocError> {
    write_at(bytes, at, &n.to_le_bytes())
}

fn range(bytes: &[u8], at: usize) -> SectionRange {
    SectionRange { offset: word(bytes, at), len: word(bytes, at + 4) }
}

fn message(bytes: &[u8]) -> Result<[u8; 160], RelocError> {
    let mut out = [0; 160];
    write_at(&mut out, 0, bytes.get(..112).ok_or(Bounds)?)?;
    write_at(&mut out, 112, bytes.get(DIRECTORY..ROOT).ok_or(Bounds)?)?;
    Ok(out)
}

// Match blaze-scope compact_index's SplitMix64 hash and pilot reduction.
fn mix(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

fn symbol_hash(parent: u32, name: u32, ns: u8, seed: u64) -> u64 {
    mix(((u64::from(parent) << 32) | u64::from(name)) ^ mix(seed ^ u64::from(ns)))
}

fn bucket(hash: u64, count: u32) -> usize {
    // Multiply-high is strictly below count for every nonempty table.
    usize::try_from((u128::from(hash) * u128::from(count)) >> 64).unwrap_or(usize::MAX)
}

fn slot(hash: u64, pilot: u32, count: u32) -> usize {
    if pilot & DIRECT != 0 {
        return u32_to_usize(pilot & !DIRECT);
    }
    let salt = (u64::from(pilot) + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    bucket(mix(hash ^ salt), count)
}

/// Pack directly into one explicitly allocated output buffer. Scratch ordinals
/// are discarded after construction. Readers never reconstruct those indexes.
pub struct RelocWorldWriter<'a> {
    pub compiler_id: [u8; 32],
    pub target_hash: [u8; 32],
    pub crates: &'a [RelocCrate<'a>],
    pub items: &'a [RelocItem<'a>],
    pub symbols: &'a [RelocSymbol],
    pub impls: &'a [CompactImplRow],
    pub code: &'a [RelocCode<'a>],
}

fn grow(out: &mut CapVec<u8>, len: usize) -> Result<usize, RelocError> using alloc: Alloc<'_> {
    let start = out.len();
    let end = start.checked_add(len).ok_or(TooLarge)?;
    narrow(end)?;
    if isize::try_from(end).is_err() {
        return Err(TooLarge);
    }
    out.try_resize(end, 0).map_err(RelocError::Allocation)?;
    Ok(start)
}

fn append(out: &mut CapVec<u8>, data: &[u8]) -> Result<(), RelocError> using alloc: Alloc<'_> {
    let start = grow(out, data.len())?;
    write_at(out, start, data)
}

fn table(
    out: &mut CapVec<u8>,
    count: usize,
    width: usize,
    prefix: usize,
) -> Result<usize, RelocError> using alloc: Alloc<'_> {
    let len = count.checked_mul(width).and_then(|n| n.checked_add(prefix)).ok_or(TooLarge)?;
    let at = grow(out, len)?;
    write_word(out, at, narrow(count)?)?;
    Ok(at)
}

impl RelocWorldWriter<'_> {
    fn write_symbols(&self, out: &mut CapVec<u8>) -> Result<(), RelocError> using alloc: Alloc<'_> {
        let base = table(out, self.items.len(), 48, 16)?;
        let count = narrow(self.symbols.len())?;
        write_word(out, base + 4, count)?;
        let pilots = grow(out, self.symbols.len().checked_mul(20).ok_or(TooLarge)?)?;
        let keys = base + 16 + self.items.len() * 12;
        let order = keys + self.items.len() * 32;
        let mut ids = scratch(CapVec::try_with_capacity(self.items.len()).map_err(RelocError::Allocation)?, alloc);
        for (i, entry) in self.items.iter().enumerate() {
            ids.push(narrow(i)?);
            write_word(out, base + 16 + i * 12, entry.kind_vis_flags)?;
            let at = keys + i * 32;
            write_at(out, at, &entry.head.key.0.to_le_bytes())?;
            write_at(out, at + 16, &entry.head.content_hash.to_le_bytes())?;
        }
        ids.sort_unstable_by_key(|&id| {
            self.items.get(u32_to_usize(id)).map(|entry| entry.head.key.0)
        });
        let mut previous = None;
        for (i, &id) in ids.iter().enumerate() {
            let key = self.items.get(u32_to_usize(id)).ok_or(Bounds)?.head.key;
            if previous == Some(key) {
                return Err(InvalidTable("duplicate item key"));
            }
            write_word(out, order + i * 4, id)?;
            previous = Some(key);
        }
        drop(ids);
        let n = self.symbols.len();
        if n == 0 {
            return Ok(());
        }
        let mut members = scratch(CapVec::try_with_capacity(n).map_err(RelocError::Allocation)?, alloc);
        let mut groups = scratch(CapVec::try_with_capacity(n).map_err(RelocError::Allocation)?, alloc);
        let mut owners = scratch(CapVec::try_with_capacity(n).map_err(RelocError::Allocation)?, alloc);
        owners.resize(n, u32::MAX);
        for (i, symbol) in self.symbols.iter().enumerate() {
            if u32_to_usize(symbol.item.0) >= self.items.len() {
                return Err(InvalidTable("symbol item"));
            }
            members.push((0u64, narrow(i)?));
        }
        // Place the largest buckets first. A singleton takes the next unused
        // literal slot. Thus the last free slot never needs a random search.
        'seed: for seed in 0..SEED_COUNT {
            owners.fill(u32::MAX);
            groups.clear();
            out.get_mut(pilots..pilots + 4 * n).ok_or(Bounds)?.fill(0);
            for (hash, id) in members.iter_mut() {
                let s = self.symbols.get(u32_to_usize(*id)).ok_or(Bounds)?;
                *hash = symbol_hash(s.parent_mod, s.name_sym, s.ns, seed);
            }
            members.sort_unstable();
            let mut start = 0;
            while start < n {
                let mut previous = members.get(start).ok_or(Bounds)?.0;
                let b = bucket(previous, count);
                let mut end = start + 1;
                while let Some(&(hash, _)) = members.get(end) {
                    if bucket(hash, count) != b {
                        break;
                    }
                    if hash == previous {
                        // Check the entire input once. Different colliding pairs
                        // can otherwise force early retries and mask a duplicate.
                        if seed == 0 {
                            let key = |id: u32| {
                                self.symbols
                                    .get(u32_to_usize(id))
                                    .map(|s| (s.parent_mod, s.name_sym, s.ns))
                            };
                            members.sort_unstable_by_key(|&(_, id)| key(id));
                            let mut pairs = members.iter().zip(members.iter().skip(1));
                            if pairs.any(|(a, b)| key(a.1) == key(b.1)) {
                                return Err(RelocError::DuplicateSymbol);
                            }
                        }
                        continue 'seed;
                    }
                    previous = hash;
                    end += 1;
                }
                groups.push((core::cmp::Reverse(narrow(end - start)?), narrow(start)?));
                start = end;
            }
            groups.sort_unstable();
            let mut free = 0;
            for &(core::cmp::Reverse(len), first) in groups.iter() {
                let end = first.checked_add(len).ok_or(TooLarge)?;
                let group = members.get(u32_to_usize(first)..u32_to_usize(end)).ok_or(Bounds)?;
                let &(hash, id) = group.first().ok_or(Bounds)?;
                let b = bucket(hash, count);
                let pilot = if len == 1 {
                    while *owners.get(free).ok_or(Bounds)? != u32::MAX {
                        free += 1;
                    }
                    *owners.get_mut(free).ok_or(Bounds)? = id;
                    DIRECT | narrow(free)?
                } else {
                    let mut trial = 0;
                    loop {
                        let mut placed = 0;
                        for &(hash, id) in group {
                            let at = slot(hash, trial, count);
                            let owner = owners.get_mut(at).ok_or(Bounds)?;
                            if *owner != u32::MAX {
                                break;
                            }
                            *owner = id;
                            placed += 1;
                        }
                        if placed == group.len() {
                            break trial;
                        }
                        for &(hash, _) in group.iter().take(placed) {
                            *owners.get_mut(slot(hash, trial, count)).ok_or(Bounds)? = u32::MAX;
                        }
                        trial += 1;
                        if trial == PILOT_COUNT {
                            continue 'seed;
                        }
                    }
                };
                write_word(out, pilots + b * 4, pilot)?;
            }
            write_at(out, base + 8, &seed.to_le_bytes())?;
            for (i, &owner) in owners.iter().enumerate() {
                let s = self.symbols.get(u32_to_usize(owner)).ok_or(Bounds)?;
                let at = pilots + n * 4 + i * 16;
                write_word(out, at, s.parent_mod)?;
                write_word(out, at + 4, s.name_sym)?;
                write_word(out, at + 8, u32::from(s.ns))?;
                write_word(out, at + 12, s.item.0)?;
            }
            return Ok(());
        }
        Err(RelocError::PlacementFailed)
    }

    fn impl_key(&self, id: u32) -> Option<(u32, u32)> {
        let row = self.impls.get(u32_to_usize(id))?;
        Some((row.trait_id, row.self_head_key))
    }

    // Repeated borrows can expand a small input beyond the wire limit. Size
    // the exact image before allocating the output or copying any payload.
    fn encoded_len(&self, groups: u32) -> Result<usize, RelocError> {
        let items = narrow(self.items.len())?;
        let mut crates = Crates.table_len(narrow(self.crates.len())?, 0);
        let symbols = Symbols.table_len(items, narrow(self.symbols.len())?);
        let impls = Impls.table_len(narrow(self.impls.len())?, groups);
        let mut heads = Heads.table_len(items, 0);
        let mut bodies = Bodies.table_len(items, 0);
        let mut code = Code.table_len(narrow(self.code.len())?, 0);
        let add = |total: &mut u64, bytes: &[u8]| -> Result<(), RelocError> {
            *total = total.checked_add(u64::from(narrow(bytes.len())?)).ok_or(TooLarge)?;
            Ok(())
        };
        for krate in self.crates {
            add(&mut crates, krate.name)?;
        }
        for item in self.items {
            add(&mut heads, item.head.payload)?;
            if let Some(body) = item.body {
                add(&mut bodies, body)?;
            }
        }
        for entry in self.code {
            add(&mut code, entry.code)?;
            add(&mut code, entry.relocations)?;
        }
        let mut end = u64::from(narrow(HEADER_SIZE)?);
        for len in [crates, symbols, impls, heads, bodies, code] {
            end = end.checked_add(end.wrapping_neg() & 7)
                .and_then(|aligned| aligned.checked_add(len))
                .ok_or(TooLarge)?;
            if end > u64::from(u32::MAX) || isize::try_from(end).is_err() {
                return Err(TooLarge);
            }
        }
        usize::try_from(end).map_err(|_| TooLarge)
    }

    fn write_impls(
        &self,
        out: &mut CapVec<u8>,
        ids: &[u32],
    ) -> Result<(), RelocError> using alloc: Alloc<'_> {
        let start = table(out, self.impls.len(), 16, 8)?;
        for (i, row) in self.impls.iter().enumerate() {
            if u32_to_usize(row.header_off_and_flags >> 6) >= self.items.len() {
                return Err(InvalidTable("impl header"));
            }
            let at = start + 8 + i * 16;
            write_word(out, at, row.impl_id)?;
            write_word(out, at + 4, row.trait_id)?;
            write_word(out, at + 8, row.self_head_key)?;
            write_word(out, at + 12, row.header_off_and_flags)?;
        }
        let mut groups = 0;
        let mut first = 0usize;
        for group in super::key_runs(ids, |&id| self.impl_key(id)) {
            let (tr, head) = self.impl_key(*group.first().ok_or(Bounds)?).ok_or(Bounds)?;
            let at = grow(out, 16)?;
            write_word(out, at, tr)?;
            write_word(out, at + 4, head)?;
            write_word(out, at + 8, narrow(first)?)?;
            write_word(out, at + 12, narrow(group.len())?)?;
            groups += 1;
            first += group.len();
        }
        write_word(out, start + 4, groups)?;
        let at = grow(out, ids.len() * 4)?;
        for (i, &id) in ids.iter().enumerate() {
            write_word(out, at + i * 4, id)?;
        }
        Ok(())
    }

    /// The caller owns the result and must release it with the same allocator.
    pub fn encode(&self, alloc: Alloc<'_>) -> Result<CapVec<u8>, RelocError> {
        let mut out = scratch(CapVec::new(), alloc);
        self.write_to(&mut out, alloc)?;
        Ok(LinearGuard::dismiss(out))
    }

    /// Replace the destination using its original allocator. A failed write leaves no verified image.
    pub fn write_to(&self, out: &mut CapVec<u8>, alloc: Alloc<'_>) -> Result<(), RelocError> {
        with alloc = alloc { self.pack(out, None) }
    }

    /// Supply an Ed25519 signer holding the publisher's private key.
    /// Release the returned bytes with the same allocator.
    pub fn encode_signed(
        &self,
        alloc: Alloc<'_>,
        mut sign: impl FnMut(&[u8; 160]) -> [u8; 64],
    ) -> Result<CapVec<u8>, RelocError> {
        let mut out = scratch(CapVec::new(), alloc);
        with alloc = alloc { self.pack(&mut out, Some(&mut sign)) }?;
        Ok(LinearGuard::dismiss(out))
    }

    fn pack(
        &self,
        out: &mut CapVec<u8>,
        sign: Option<&mut dyn FnMut(&[u8; 160]) -> [u8; 64]>,
    ) -> Result<(), RelocError> using alloc: Alloc<'_> {
        out.clear();
        let count = narrow(self.impls.len())?;
        if Impls.table_len(count, 0) > u64::from(u32::MAX) {
            return Err(TooLarge);
        }
        let mut ids = scratch(CapVec::try_with_capacity(self.impls.len()).map_err(RelocError::Allocation)?, alloc);
        ids.extend_from_iter(0..count);
        ids.sort_unstable_by_key(|&id| (self.impl_key(id), id));
        let groups = super::key_runs(&ids, |&id| self.impl_key(id)).count();
        let len = self.encoded_len(narrow(groups)?)?;
        out.try_reserve_exact(len).map_err(RelocError::Allocation)?;
        out.resize(HEADER_SIZE, 0);
        write_at(out, 0, &MAGIC)?;
        write_word(out, 8, VERSION)?;
        write_at(out, 16, &self.compiler_id)?;
        write_at(out, 48, &self.target_hash)?;
        for (section, _) in SECTIONS {
            let padding = out.len().wrapping_neg() & 7;
            grow(out, padding)?;
            let start = out.len();
            match section {
                Crates => self.write_crates(out)?,
                Symbols => self.write_symbols(out)?,
                Impls => self.write_impls(out, &ids)?,
                Heads | Bodies => self.write_blobs(out, section == Bodies)?,
                Code => self.write_code(out)?,
            }
            let len = narrow(out.len() - start)?;
            write_word(out, section.descriptor(), narrow(start)?)?;
            write_word(out, section.descriptor() + 4, len)?;
        }
        if out.len() != len {
            return Err(InvalidTable("encoded length"));
        }
        let digest = b3::hash(out.get(HEADER_SIZE..).ok_or(Bounds)?);
        write_at(out, 80, &digest)?;
        if let Some(sign) = sign {
            write_word(out, 12, SIGNED)?;
            let signature = sign(&message(out)?);
            write_at(out, 112, &signature)?;
        }
        let root = b3::hash(out.get(..ROOT).ok_or(Bounds)?);
        write_at(out, ROOT, &root)?;
        Ok(())
    }

    fn write_crates(&self, out: &mut CapVec<u8>) -> Result<(), RelocError> using alloc: Alloc<'_> {
        let start = table(out, self.crates.len(), 52, 4)?;
        let mut first = 0u32;
        for (i, krate) in self.crates.iter().enumerate() {
            if krate.first_item != first {
                return Err(InvalidTable("crate item span"));
            }
            first = first.checked_add(krate.item_count).ok_or(TooLarge)?;
            let row = start + 4 + i * 52;
            let off = narrow(out.len() - start)?;
            write_word(out, row, narrow(i)?)?;
            write_word(out, row + 4, off)?;
            write_word(out, row + 8, narrow(krate.name.len())?)?;
            write_at(out, row + 12, &krate.hash.0)?;
            write_word(out, row + 44, krate.first_item)?;
            write_word(out, row + 48, krate.item_count)?;
            append(out, krate.name)?;
        }
        if first != narrow(self.items.len())? {
            return Err(InvalidTable("crate item count"));
        }
        Ok(())
    }

    fn write_blobs(
        &self,
        out: &mut CapVec<u8>,
        bodies: bool,
    ) -> Result<(), RelocError> using alloc: Alloc<'_> {
        let start = table(out, self.items.len(), 4, 8)?;
        let rows = u32_to_usize(word(out, Symbols.descriptor())) + 16;
        for (i, item) in self.items.iter().enumerate() {
            let off = narrow(out.len() - start)?;
            write_word(out, start + 4 + i * 4, off)?;
            let blob = if bodies { item.body } else { Some(item.head.payload) };
            let column = if bodies { 8 } else { 4 };
            write_word(out, rows + i * 12 + column, if blob.is_some() { off } else { BODYLESS })?;
            if let Some(bytes) = blob {
                append(out, bytes)?;
            }
        }
        let end = narrow(out.len() - start)?;
        write_word(out, start + 4 + self.items.len() * 4, end)?;
        Ok(())
    }

    fn write_code(&self, out: &mut CapVec<u8>) -> Result<(), RelocError> using alloc: Alloc<'_> {
        let start = table(out, self.code.len(), 16, 4)?;
        for (i, entry) in self.code.iter().enumerate() {
            let row = start + 4 + i * 16;
            let off = narrow(out.len() - start)?;
            write_word(out, row, off)?;
            write_word(out, row + 4, narrow(entry.code.len())?)?;
            append(out, entry.code)?;
            let reloc = narrow(out.len() - start)?;
            write_word(out, row + 8, reloc)?;
            write_word(out, row + 12, narrow(entry.relocations.len())?)?;
            append(out, entry.relocations)?;
        }
        Ok(())
    }
}

/// Only a fully checked view can issue this proof. The lifetime pins the
/// exact immutable slice, including its header and all internal offsets.
#[derive(Clone, Copy, Debug)]
pub struct PreverifiedRelocBytes<'a>(&'a [u8]);

/// The mapping owner must keep the bytes immutable for the full borrow.
#[derive(Clone, Copy, Debug)]
pub struct VerifiedRelocWorld<'a> {
    bytes: &'a [u8],
}

fn section(bytes: &[u8], kind: Section) -> &[u8] {
    let r = range(bytes, kind.descriptor());
    span(bytes, r.offset, r.len).unwrap_or_default()
}

fn row(bytes: &[u8], id: u32, prefix: usize, width: usize) -> Option<&[u8]> {
    if id >= word(bytes, 0) {
        return None;
    }
    let at = prefix.checked_add(u32_to_usize(id).checked_mul(width)?)?;
    bytes.get(at..at.checked_add(width)?)
}

fn span(bytes: &[u8], off: u32, len: u32) -> Option<&[u8]> {
    bytes.get(u32_to_usize(off)..u32_to_usize(off.checked_add(len)?))
}

fn blob(bytes: &[u8], id: WorldItemId) -> Option<&[u8]> {
    if id.0 >= word(bytes, 0) {
        return None;
    }
    let at = 4 + u32_to_usize(id.0) * 4;
    bytes.get(u32_to_usize(word(bytes, at))..u32_to_usize(word(bytes, at + 4)))
}

impl<'a> VerifiedRelocWorld<'a> {
    /// Integrity only. For untrusted publishers require a signed mount or
    /// compare content_id with a trusted manifest before consuming the view.
    pub fn mount_verified(bytes: &'a [u8]) -> Result<Self, RelocError> {
        let world = Self::directory(bytes)?;
        if word(bytes, 12) != 0 {
            return Err(RelocError::SignatureRequired);
        }
        world.verify()
    }

    /// The verifier captures the trusted Ed25519 public key. Missing signatures
    /// are rejected even when the image otherwise has a valid digest.
    pub fn mount_verified_signed(
        bytes: &'a [u8],
        verify: impl FnOnce(&[u8; 160], &[u8; 64]) -> bool,
    ) -> Result<Self, RelocError> {
        let world = Self::directory(bytes)?;
        if word(bytes, 12) != SIGNED {
            return Err(RelocError::SignatureRequired);
        }
        if !verify(&message(bytes)?, &field(bytes, 112)) {
            return Err(RelocError::BadSignature);
        }
        world.verify()
    }

    pub fn preverified(&self) -> PreverifiedRelocBytes<'a> {
        PreverifiedRelocBytes(self.bytes)
    }

    /// Constant work: six descriptors and fixed table prefixes. The proof
    /// already covers all row invariants, the payload and any signature.
    pub fn mount_preverified(proof: PreverifiedRelocBytes<'a>) -> Result<Self, RelocError> {
        Self::directory(proof.0)
    }

    fn directory(bytes: &'a [u8]) -> Result<Self, RelocError> {
        narrow(bytes.len())?;
        if bytes.len() < HEADER_SIZE {
            return Err(RelocError::TruncatedHeader);
        }
        if !bytes.starts_with(&MAGIC) {
            return Err(RelocError::Magic);
        }
        let version = word(bytes, 8);
        if version != VERSION {
            return Err(RelocError::Version(version));
        }
        let flags = word(bytes, 12);
        if flags > SIGNED || (flags == 0 && bytes.get(112..DIRECTORY).ok_or(Bounds)? != [0; 64]) {
            return Err(RelocError::Flags);
        }
        let mut end = HEADER_SIZE;
        for (kind, minimum) in SECTIONS {
            let r = range(bytes, kind.descriptor());
            let off = usize::try_from(r.offset).map_err(|_| Bounds)?;
            if off % 8 != 0 {
                return Err(RelocError::Misaligned);
            }
            if off < end {
                return Err(RelocError::Overlap);
            }
            let next = usize::try_from(r.offset.checked_add(r.len).ok_or(Bounds)?)
                .map_err(|_| Bounds)?;
            if next > bytes.len() || r.len < minimum {
                return Err(Bounds);
            }
            if off - end >= 8 || bytes.get(end..off).ok_or(Bounds)?.iter().any(|&b| b != 0) {
                return Err(RelocError::Padding);
            }
            end = next;
        }
        if end != bytes.len() {
            return Err(Bounds);
        }
        // Widen before arithmetic so adversarial counts cannot wrap, even on
        // 32-bit hosts. All subsequent ordinal products fit their sections.
        let crates = section(bytes, Crates);
        let symbols = section(bytes, Symbols);
        let impls = section(bytes, Impls);
        let code = section(bytes, Code);
        let items = word(symbols, 0);
        if Crates.table_len(word(crates, 0), 0) > u64::from(narrow(crates.len())?) {
            return Err(InvalidTable("crates"));
        }
        if Symbols.table_len(items, word(symbols, 4)) != u64::from(narrow(symbols.len())?) {
            return Err(InvalidTable("symbols"));
        }
        if Impls.table_len(word(impls, 0), word(impls, 4)) != u64::from(narrow(impls.len())?) {
            return Err(InvalidTable("impls"));
        }
        for i in [Heads, Bodies] {
            let data = section(bytes, i);
            if word(data, 0) != items || i.table_len(items, 0) > u64::from(narrow(data.len())?) {
                return Err(InvalidTable("blob directory"));
            }
        }
        if Code.table_len(word(code, 0), 0) > u64::from(narrow(code.len())?) {
            return Err(InvalidTable("code index"));
        }
        Ok(Self { bytes })
    }

    fn verify(self) -> Result<Self, RelocError> {
        if b3::hash(self.bytes.get(..ROOT).ok_or(Bounds)?) != field::<32>(self.bytes, ROOT) {
            return Err(RelocError::HeaderDigest);
        }
        if b3::hash(self.bytes.get(HEADER_SIZE..).ok_or(Bounds)?) != field::<32>(self.bytes, 80) {
            return Err(RelocError::ContentDigest);
        }
        self.check_rows()?;
        Ok(self)
    }

    fn check_rows(&self) -> Result<(), RelocError> {
        let crates = section(self.bytes, Crates);
        let s = self.symbols();
        let n = word(s, 0);
        let mut name = 4 + word(crates, 0) * 52;
        let mut item = 0u32;
        for i in 0..word(crates, 0) {
            let at = 4 + u32_to_usize(i) * 52;
            if word(crates, at) != i
                || word(crates, at + 4) != name
                || word(crates, at + 44) != item
            {
                return Err(InvalidTable("crate row"));
            }
            name = name.checked_add(word(crates, at + 8)).ok_or(Bounds)?;
            item = item.checked_add(word(crates, at + 48)).ok_or(Bounds)?;
        }
        if name != narrow(crates.len())? || item != n {
            return Err(InvalidTable("crate spans"));
        }
        // Strict key order over n in-range ordinals proves a permutation.
        let mut previous = None;
        let items = u32_to_usize(n);
        for i in 0..items {
            let id = word(s, 16 + items * 44 + i * 4);
            let identity = self.identity(id).ok_or(InvalidTable("key ordinal"))?;
            let key = u128::from_le_bytes(field(identity, 0));
            if previous.map_or(false, |k| k >= key) {
                return Err(InvalidTable("key order"));
            }
            previous = Some(key);
        }
        let pilots = 16 + items * 48;
        let count = word(s, 4);
        let slots = u32_to_usize(count);
        for i in 0..slots {
            let pilot = word(s, pilots + i * 4);
            if pilot & DIRECT != 0 && pilot & !DIRECT >= count {
                return Err(InvalidTable("direct pilot"));
            }
            let at = pilots + slots * 4 + i * 16;
            let ns = u8::try_from(word(s, at + 8)).map_err(|_| InvalidTable("namespace"))?;
            if word(s, at + 12) >= n
                || self.symbol_slot(word(s, at), word(s, at + 4), ns) != Some(at)
            {
                return Err(InvalidTable("symbol slot"));
            }
        }
        self.check_impls(n)?;
        for i in [Heads, Bodies] {
            let data = section(self.bytes, i);
            if word(data, 4) != 8 + 4 * n || word(data, 4 + items * 4) != narrow(data.len())? {
                return Err(InvalidTable("blob bounds"));
            }
            for j in 0..items {
                let start = word(data, 4 + j * 4);
                let end = word(data, 8 + j * 4);
                let off = word(s, 16 + j * 12 + if i == Heads { 4 } else { 8 });
                let absent = i == Bodies && off == BODYLESS;
                if start > end || (absent && start != end) || (!absent && off != start) {
                    return Err(InvalidTable("blob offset"));
                }
            }
        }
        let code = section(self.bytes, Code);
        let mut next = 4 + word(code, 0) * 16;
        for i in 0..word(code, 0) {
            let r = self.code_entry(WorldFnId(i)).ok_or(InvalidTable("code row"))?;
            if r.code_off != next || next.checked_add(r.code_len) != Some(r.reloc_off) {
                return Err(InvalidTable("code offset"));
            }
            next = r.reloc_off.checked_add(r.reloc_len).ok_or(Bounds)?;
        }
        if next != narrow(code.len())? {
            return Err(InvalidTable("code length"));
        }
        Ok(())
    }

    fn check_impls(&self, items: u32) -> Result<(), RelocError> {
        let b = section(self.bytes, Impls);
        let count = word(b, 0);
        let groups = u32_to_usize(word(b, 4));
        let dir = 8 + u32_to_usize(count) * 16;
        let postings = dir + groups * 16;
        let mut previous: Option<(u32, u32)> = None;
        let mut next = 0u32;
        for i in 0..groups {
            let at = dir + i * 16;
            let key = (word(b, at), word(b, at + 4));
            let len = word(b, at + 12);
            if previous.map_or(false, |k| k >= key)
                || word(b, at + 8) != next
                || len == 0
                || len > count - next
            {
                return Err(InvalidTable("impl directory"));
            }
            previous = Some(key);
            let mut last: Option<u32> = None;
            for j in next..next + len {
                let id = word(b, postings + u32_to_usize(j) * 4);
                let r = self.impl_row(id).ok_or(InvalidTable("impl ordinal"))?;
                if last.map_or(false, |k| k >= id)
                    || (r.trait_id, r.self_head_key) != key
                    || r.header_off_and_flags >> 6 >= items
                {
                    return Err(InvalidTable("impl posting"));
                }
                last = Some(id);
            }
            next += len;
        }
        if next != count {
            return Err(InvalidTable("impl coverage"));
        }
        Ok(())
    }

    pub fn as_bytes(&self) -> &'a [u8] {
        self.bytes
    }

    pub fn content_id(&self) -> ContentId {
        ContentId(field(self.bytes, ROOT))
    }

    pub fn header(&self) -> RelocWorldHeader {
        let b = self.bytes;
        RelocWorldHeader {
            magic: MAGIC,
            version: VERSION,
            flags: word(b, 12),
            compiler_id: field(b, 16),
            target_hash: field(b, 48),
            content_digest: field(b, 80),
            signature: field(b, 112),
            crates: range(b, Crates.descriptor()),
            symbols: range(b, Symbols.descriptor()),
            impls: range(b, Impls.descriptor()),
            heads: range(b, Heads.descriptor()),
            bodies: range(b, Bodies.descriptor()),
            code_index: range(b, Code.descriptor()),
            header_digest: self.content_id().0,
        }
    }

    pub fn crate_entry(&self, id: CrateIdx) -> Option<RelocCrate<'a>> {
        let bytes = section(self.bytes, Crates);
        let r = row(bytes, id.0, 4, 52)?;
        Some(RelocCrate {
            name: span(bytes, word(r, 4), word(r, 8))?,
            hash: ContentId(field(r, 12)),
            first_item: word(r, 44),
            item_count: word(r, 48),
        })
    }

    pub fn world_item(&self, krate: CrateIdx, local: LocalItemIdx) -> Option<WorldItemId> {
        let entry = self.crate_entry(krate)?;
        if local.0 >= entry.item_count {
            return None;
        }
        Some(WorldItemId(entry.first_item + local.0))
    }

    pub fn symbols(&self) -> &'a [u8] {
        section(self.bytes, Symbols)
    }

    pub fn item_row(&self, id: WorldItemId) -> Option<ItemIndexRow> {
        let r = row(self.symbols(), id.0, 16, 12)?;
        Some(ItemIndexRow {
            kind_vis_flags: word(r, 0),
            head_off: word(r, 4),
            body_off: word(r, 8),
        })
    }

    fn identity(&self, id: u32) -> Option<&'a [u8]> {
        let s = self.symbols();
        row(s, id, 16 + u32_to_usize(word(s, 0)) * 12, 32)
    }

    pub fn item(&self, id: WorldItemId) -> Option<ShardItem<'a>> {
        let r = self.identity(id.0)?;
        Some(ShardItem {
            key: ItemKey(u128::from_le_bytes(field(r, 0))),
            content_hash: u128::from_le_bytes(field(r, 16)),
            payload: self.head_bytes(id)?,
        })
    }

    pub fn lookup_item(&self, key: ItemKey) -> Option<WorldItemId> {
        let s = self.symbols();
        let n = u32_to_usize(word(s, 0));
        let order = 16 + n * 44;
        let mut lo = 0;
        let mut hi = n;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let id = word(s, order + mid * 4);
            let candidate = u128::from_le_bytes(field(self.identity(id)?, 0));
            match candidate.cmp(&key.0) {
                core::cmp::Ordering::Less => lo = mid + 1,
                core::cmp::Ordering::Greater => hi = mid,
                core::cmp::Ordering::Equal => return Some(WorldItemId(id)),
            }
        }
        None
    }

    fn symbol_slot(&self, parent: u32, name: u32, ns: u8) -> Option<usize> {
        let s = self.symbols();
        let count = word(s, 4);
        if count == 0 {
            return None;
        }
        let hash = symbol_hash(parent, name, ns, u64::from_le_bytes(field(s, 8)));
        let pilots = 16 + u32_to_usize(word(s, 0)) * 48;
        let pilot = word(s, pilots + 4 * bucket(hash, count));
        let index = slot(hash, pilot, count);
        let slots = u32_to_usize(count);
        if index >= slots {
            return None;
        }
        Some(pilots + slots * 4 + index * 16)
    }

    pub fn lookup_symbol(&self, parent: u32, name: u32, ns: u8) -> Option<WorldItemId> {
        let s = self.symbols();
        let at = self.symbol_slot(parent, name, ns)?;
        if (word(s, at), word(s, at + 4), word(s, at + 8)) != (parent, name, u32::from(ns)) {
            return None;
        }
        Some(WorldItemId(word(s, at + 12)))
    }

    pub fn impl_row(&self, id: u32) -> Option<CompactImplRow> {
        let r = row(section(self.bytes, Impls), id, 8, 16)?;
        Some(CompactImplRow {
            impl_id: word(r, 0),
            trait_id: word(r, 4),
            self_head_key: word(r, 8),
            header_off_and_flags: word(r, 12),
        })
    }

    /// LE u32 row ordinals in input order. Query head zero separately
    /// for blanket candidates, as in the type checker's ImplTree.
    pub fn impl_postings(&self, trait_id: u32, self_head_key: u32) -> &'a [u8] {
        let b = section(self.bytes, Impls);
        let dir = 8 + u32_to_usize(word(b, 0)) * 16;
        let count = u32_to_usize(word(b, 4));
        let mut lo = 0;
        let mut hi = count;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let at = dir + mid * 16;
            let key = (word(b, at), word(b, at + 4));
            match key.cmp(&(trait_id, self_head_key)) {
                core::cmp::Ordering::Less => lo = mid + 1,
                core::cmp::Ordering::Greater => hi = mid,
                core::cmp::Ordering::Equal => {
                    let start = dir + count * 16 + u32_to_usize(word(b, at + 8)) * 4;
                    let len = u32_to_usize(word(b, at + 12)) * 4;
                    return b.get(start..start + len).unwrap_or_default();
                }
            }
        }
        &[]
    }

    pub fn head_bytes(&self, id: WorldItemId) -> Option<&'a [u8]> {
        blob(section(self.bytes, Heads), id)
    }

    pub fn body_bytes(&self, id: WorldItemId) -> Option<&'a [u8]> {
        if self.item_row(id)?.body_off == BODYLESS {
            return None;
        }
        blob(section(self.bytes, Bodies), id)
    }

    pub fn code_entry(&self, id: WorldFnId) -> Option<CodeIndexEntry> {
        let r = row(section(self.bytes, Code), id.0, 4, 16)?;
        Some(CodeIndexEntry {
            code_off: word(r, 0),
            code_len: word(r, 4),
            reloc_off: word(r, 8),
            reloc_len: word(r, 12),
        })
    }

    pub fn code(&self, id: WorldFnId) -> Option<RelocCode<'a>> {
        let r = self.code_entry(id)?;
        let b = section(self.bytes, Code);
        Some(RelocCode {
            code: span(b, r.code_off, r.code_len)?,
            relocations: span(b, r.reloc_off, r.reloc_len)?,
        })
    }
}

#[cfg(test)]
fn put(bytes: &mut [u8], at: usize, n: u32) {
    assert_eq!(write_word(bytes, at, n), Ok(()));
}

#[cfg(test)]
pub(super) mod tests {
    use alloc::alloc::Global;

    use super::{
        Alloc, AllocFailure, Bodies, Bounds, CapVec, CodeIndexEntry, CompactImplRow, ContentId,
        CrateIdx, DIRECTORY, HEADER_SIZE, Heads, Impls, InvalidTable, ItemIndexRow, ItemKey,
        LocalItemIdx, ROOT, RelocCode, RelocCrate, RelocError, RelocItem, RelocSymbol,
        RelocWorldWriter, SECTIONS, SEED_COUNT, SIGNED, ShardItem, Symbols, TooLarge,
        VerifiedRelocWorld, WorldFnId, WorldItemId, b3, field, mix, put, range, scratch, table,
        u32_to_usize, word,
    };

    pub(in crate::compiled_world) fn writer() -> RelocWorldWriter<'static> {
        RelocWorldWriter {
            compiler_id: [1; 32],
            target_hash: [2; 32],
            crates: &[RelocCrate {
                name: b"std",
                hash: ContentId([3; 32]),
                first_item: 0,
                item_count: 1,
            }],
            items: &[RelocItem {
                head: ShardItem { key: ItemKey(42), content_hash: 99, payload: b"head" },
                kind_vis_flags: 0x04030201,
                body: Some(b"body!"),
            }],
            symbols: &[RelocSymbol { parent_mod: 1, name_sym: 5, ns: 2, item: WorldItemId(0) }],
            impls: &[CompactImplRow {
                impl_id: 0,
                trait_id: 7,
                self_head_key: 9,
                header_off_and_flags: 3,
            }],
            code: &[RelocCode { code: b"abc", relocations: b"de" }],
        }
    }

    impl RelocWorldWriter<'_> {
        pub(in crate::compiled_world) fn fixture_bytes(&self) -> Result<Vec<u8>, RelocError> {
            let alloc = Alloc::global();
            let bytes = scratch(self.encode(alloc)?, alloc);
            Ok(bytes.to_vec())
        }
    }

    pub(in crate::compiled_world) fn fixture() -> Vec<u8> {
        match writer().fixture_bytes() {
            Ok(bytes) => bytes,
            Err(err) => panic!("failed to encode fixture: {err:?}"),
        }
    }

    #[test]
    fn all_sections_borrow_the_same_unaligned_mapping_on_both_mounts() {
        let bytes = fixture();
        let heap = Alloc::global();
        let mut reused = scratch(CapVec::new(), heap);
        with alloc = heap { reused.resize(bytes.len() + 9, 0xff); }
        assert_eq!(writer().write_to(&mut reused, heap), Ok(()));
        assert_eq!(bytes.as_slice(), reused.as_slice());
        let alloc = blaze_own::testing::FailAt::never(Global);
        let mut moved = Vec::new_in(&alloc);
        moved.push(0);
        moved.extend_from_slice(&bytes);
        let mapped = &moved[1..];
        let before = alloc.seen();
        let world = match VerifiedRelocWorld::mount_verified(mapped) {
            Ok(world) => world,
            Err(err) => panic!("failed to mount unaligned fixture: {err:?}"),
        };
        let remount = match VerifiedRelocWorld::mount_preverified(world.preverified()) {
            Ok(world) => world,
            Err(err) => panic!("failed to remount unaligned fixture: {err:?}"),
        };
        assert_eq!(size_of::<VerifiedRelocWorld<'_>>(), size_of::<&[u8]>());
        for view in [world, remount] {
            assert!(core::ptr::eq(view.as_bytes(), mapped));
            let h = view.header();
            assert_eq!(h.compiler_id, [1; 32]);
            assert_eq!(h.target_hash, [2; 32]);
            assert_eq!(h.content_digest, b3::hash(&mapped[256..]));
            assert_eq!(view.content_id(), ContentId(b3::hash(&mapped[..224])));
            let sections = [h.crates, h.symbols, h.impls, h.heads, h.bodies, h.code_index];
            let mut end = HEADER_SIZE;
            for (r, len) in sections.into_iter().zip([59, 84, 44, 16, 17, 25]) {
                let start = u32_to_usize(r.offset);
                assert_eq!(start, end + (8 - end % 8) % 8);
                assert_eq!(r.len, len);
                assert!(mapped[end..start].iter().all(|&b| b == 0));
                end = u32_to_usize(r.offset + r.len);
            }
            assert_eq!(end, mapped.len());
            let Some(krate) = view.crate_entry(CrateIdx(0)) else {
                panic!("missing fixture crate");
            };
            assert_eq!(krate, writer().crates[0]);
            let Some(id) = view.world_item(CrateIdx(0), LocalItemIdx(0)) else {
                panic!("missing fixture item ID");
            };
            assert_eq!(view.world_item(CrateIdx(0), LocalItemIdx(1)), None);
            assert_eq!(view.lookup_symbol(1, 5, 2), Some(id));
            assert_eq!(view.lookup_symbol(1, 5, 3), None);
            assert_eq!(view.lookup_item(ItemKey(42)), Some(id));
            assert_eq!(
                view.item_row(id),
                Some(ItemIndexRow { kind_vis_flags: 0x04030201, head_off: 12, body_off: 12 })
            );
            assert_eq!(view.impl_row(0), Some(writer().impls[0]));
            assert_eq!(view.impl_postings(7, 9), &0u32.to_le_bytes());
            assert!(view.impl_postings(7, 0).is_empty());
            let Some(head) = view.head_bytes(id) else { panic!("missing fixture head") };
            let Some(body) = view.body_bytes(id) else { panic!("missing fixture body") };
            assert_eq!(head, b"head");
            assert_eq!(body, b"body!");
            assert_eq!(
                view.code_entry(WorldFnId(0)),
                Some(CodeIndexEntry { code_off: 20, code_len: 3, reloc_off: 23, reloc_len: 2 })
            );
            let Some(code) = view.code(WorldFnId(0)) else { panic!("missing fixture code") };
            assert_eq!(code, writer().code[0]);
            let Some(item) = view.item(id) else { panic!("missing fixture item") };
            for (bytes, section, offset) in [
                (krate.name, h.crates, 56),
                (view.symbols(), h.symbols, 0),
                (view.impl_postings(7, 9), h.impls, 40),
                (view.impl_postings(7, 0), h.impls, 0),
                (head, h.heads, 12),
                (item.payload, h.heads, 12),
                (body, h.bodies, 12),
                (code.code, h.code_index, 20),
                (code.relocations, h.code_index, 23),
            ] {
                let start = u32_to_usize(section.offset) + offset;
                assert!(core::ptr::eq(bytes, &mapped[start..start + bytes.len()]));
            }
            assert_eq!(view.crate_entry(CrateIdx(u32::MAX)), None);
            assert_eq!(view.world_item(CrateIdx(0), LocalItemIdx(u32::MAX)), None);
            assert_eq!(view.item_row(WorldItemId(u32::MAX)), None);
            assert_eq!(view.head_bytes(WorldItemId(u32::MAX)), None);
            assert_eq!(view.body_bytes(WorldItemId(u32::MAX)), None);
            assert_eq!(view.impl_row(u32::MAX), None);
            assert_eq!(view.item(WorldItemId(u32::MAX)), None);
            assert_eq!(view.code(WorldFnId(u32::MAX)), None);
        }
        assert_eq!(alloc.seen(), before, "mounts and reads use no backing allocator");
    }

    #[test]
    fn aliases_exact_misses_dense_ordinals_and_ordered_postings() -> Result<(), RelocError> {
        let base = writer();
        let mut names = Vec::new_in(Global);
        for i in 0..257 {
            names.push(RelocSymbol { parent_mod: 4, name_sym: i, ns: 1, item: WorldItemId(i % 3) });
        }
        let mut items = [base.items[0]; 3];
        items[1].head.key = ItemKey(1);
        items[1].body = None;
        items[2].head.key = ItemKey(17);
        items[2].body = Some(b"");
        let mut rows = [base.impls[0]; 3];
        rows[1].self_head_key = 0;
        rows[2].header_off_and_flags = 2 << 6;
        let crates = [
            base.crates[0],
            RelocCrate { name: b"dep", first_item: 1, item_count: 2, hash: ContentId([4; 32]) },
        ];
        let input = RelocWorldWriter {
            items: &items,
            symbols: &names,
            crates: &crates,
            impls: &rows,
            ..base
        };
        let bytes = input.fixture_bytes()?;
        let view = VerifiedRelocWorld::mount_verified(&bytes)?;
        for name in &names {
            assert_eq!(view.lookup_symbol(4, name.name_sym, 1), Some(name.item));
            assert_eq!(view.lookup_symbol(5, name.name_sym, 1), None);
        }
        assert_eq!(view.impl_postings(7, 9), &[0, 0, 0, 0, 2, 0, 0, 0]);
        assert_eq!(view.impl_postings(7, 0), &1u32.to_le_bytes());
        assert_eq!(view.world_item(CrateIdx(1), LocalItemIdx(1)), Some(WorldItemId(2)));
        assert_eq!(view.lookup_item(ItemKey(1)), Some(WorldItemId(1)));
        assert_eq!(view.lookup_item(ItemKey(17)), Some(WorldItemId(2)));
        assert_eq!(view.body_bytes(WorldItemId(1)), None);
        assert_eq!(view.body_bytes(WorldItemId(2)), Some(&b""[..]));
        let mut reversed = names.clone();
        reversed.reverse();
        assert_eq!(RelocWorldWriter { symbols: &reversed, ..input }.fixture_bytes()?, bytes);
        Ok(())
    }

    #[test]
    fn full_hash_collisions_retry_then_fail_at_the_seed_limit() {
        // For each seed, cancel its namespace contribution with the packed
        // parent/name pair. The namespace keeps the two keys distinct.
        let mut names = Vec::new_in(Global);
        for seed in 0..SEED_COUNT {
            for ns in [0, 1] {
                let pair = mix(seed ^ u64::from(ns));
                names.push(RelocSymbol {
                    parent_mod: match u32::try_from(pair >> 32) {
                        Ok(parent) => parent,
                        Err(err) => panic!("upper half of symbol pair exceeds u32: {err:?}"),
                    },
                    name_sym: blaze_own::blaze_int::Cast::<u64, u32>::truncate(pair),
                    ns,
                    item: WorldItemId(0),
                });
            }
        }
        let input = RelocWorldWriter { symbols: &names[..2], ..writer() };
        let bytes = match input.fixture_bytes() {
            Ok(bytes) => bytes,
            Err(err) => panic!("failed to encode colliding symbols: {err:?}"),
        };
        let view = match VerifiedRelocWorld::mount_verified(&bytes) {
            Ok(view) => view,
            Err(err) => panic!("failed to mount colliding symbols: {err:?}"),
        };
        assert_ne!(u64::from_le_bytes(field(view.symbols(), 8)), 0);
        for s in &names[..2] {
            assert_eq!(view.lookup_symbol(s.parent_mod, s.name_sym, s.ns), Some(s.item));
        }
        assert_eq!(
            RelocWorldWriter { symbols: &names, ..writer() }.fixture_bytes(),
            Err(RelocError::PlacementFailed)
        );
        names.push(names[0]);
        assert_eq!(
            RelocWorldWriter { symbols: &names, ..writer() }.fixture_bytes(),
            Err(RelocError::DuplicateSymbol)
        );
    }

    #[test]
    fn signature_hook_binds_identity_directory_and_payload() -> Result<(), RelocError> {
        let mut signed_message = [0; 160];
        let alloc = Alloc::global();
        let bytes = writer().encode_signed(alloc, |m| {
            signed_message = *m;
            [19; 64]
        })?;
        let bytes = scratch(bytes, alloc);
        assert_eq!(&signed_message[..112], &bytes[..112]);
        assert_eq!(&signed_message[112..], &bytes[DIRECTORY..ROOT]);
        assert_eq!(
            VerifiedRelocWorld::mount_verified(&bytes).err(),
            Some(RelocError::SignatureRequired)
        );
        assert_eq!(
            VerifiedRelocWorld::mount_verified_signed(&fixture(), |_, _| true).err(),
            Some(RelocError::SignatureRequired)
        );
        assert_eq!(
            VerifiedRelocWorld::mount_verified_signed(&bytes, |_, _| false).err(),
            Some(RelocError::BadSignature)
        );
        let verify = |m: &[u8; 160], sig: &[u8; 64]| *m == signed_message && *sig == [19; 64];
        let world = VerifiedRelocWorld::mount_verified_signed(&bytes, verify)?;
        assert_eq!(world.header().flags, SIGNED);
        let remounted = VerifiedRelocWorld::mount_preverified(world.preverified())?;
        assert!(core::ptr::eq(remounted.as_bytes(), bytes.as_slice()));
        let mut changed = bytes;
        changed[112] ^= 1;
        reseal(&mut changed);
        assert_eq!(
            VerifiedRelocWorld::mount_verified_signed(&changed, verify).err(),
            Some(RelocError::BadSignature)
        );
        changed[112] ^= 1;
        changed[16] ^= 1;
        reseal(&mut changed);
        assert_eq!(
            VerifiedRelocWorld::mount_verified_signed(&changed, verify).err(),
            Some(RelocError::BadSignature)
        );
        Ok(())
    }

    fn reseal(bytes: &mut [u8]) {
        let digest = b3::hash(&bytes[HEADER_SIZE..]);
        bytes[80..112].copy_from_slice(&digest);
        let root = b3::hash(&bytes[..ROOT]);
        bytes[ROOT..HEADER_SIZE].copy_from_slice(&root);
    }

    #[test]
    fn every_single_bit_change_is_rejected() {
        let mut bytes = fixture();
        for at in 0..bytes.len() {
            for bit in 0..8 {
                bytes[at] ^= 1 << bit;
                assert!(VerifiedRelocWorld::mount_verified(&bytes).is_err(), "byte {at} bit {bit}");
                bytes[at] ^= 1 << bit;
            }
        }
    }

    #[test]
    fn rejects_truncation_corruption_and_invalid_section_geometry() {
        let original = fixture();
        assert_eq!(
            VerifiedRelocWorld::mount_verified(&original[..HEADER_SIZE - 1]).err(),
            Some(RelocError::TruncatedHeader)
        );
        for len in 0..original.len() {
            assert!(VerifiedRelocWorld::mount_verified(&original[..len]).is_err());
        }
        for (kind, _) in SECTIONS {
            let mut bytes = original.clone();
            put(&mut bytes, kind.descriptor() + 4, 0);
            reseal(&mut bytes);
            assert_eq!(VerifiedRelocWorld::mount_verified(&bytes).err(), Some(Bounds));
        }
        for (at, value, error) in [
            (0, 0, RelocError::Magic),
            (8, 2, RelocError::Version(2)),
            (12, 2, RelocError::Flags),
            (DIRECTORY, 257, RelocError::Misaligned),
            (DIRECTORY, 248, RelocError::Overlap),
            (DIRECTORY + 8, 256, RelocError::Overlap),
            (DIRECTORY + 16, 264, RelocError::Overlap),
            (DIRECTORY + 44, u32::MAX, Bounds),
            (DIRECTORY + 44, 26, Bounds),
        ] {
            let mut bytes = original.clone();
            put(&mut bytes, at, value);
            assert_eq!(VerifiedRelocWorld::mount_verified(&bytes).err(), Some(error));
        }
        for (at, error) in [
            (16, RelocError::HeaderDigest),
            (HEADER_SIZE + 59, RelocError::Padding),
            (original.len() - 1, RelocError::ContentDigest),
        ] {
            let mut bytes = original.clone();
            bytes[at] ^= 1;
            assert_eq!(VerifiedRelocWorld::mount_verified(&bytes).err(), Some(error));
        }
    }

    #[test]
    fn valid_digests_do_not_excuse_invalid_counts_spans_or_postings() {
        let original = fixture();
        for (i, off) in [
            (0, 0),
            (0, 4),
            (0, 8),
            (0, 12),
            (0, 48),
            (0, 52),
            (1, 0),
            (1, 4),
            (1, 20),
            (1, 24),
            (1, 60),
            (1, 64),
            (1, 76),
            (1, 80),
            (2, 0),
            (2, 4),
            (2, 20),
            (2, 24),
            (2, 28),
            (2, 32),
            (2, 36),
            (2, 40),
            (3, 0),
            (3, 4),
            (3, 8),
            (4, 0),
            (4, 4),
            (4, 8),
            (5, 0),
            (5, 4),
            (5, 8),
            (5, 12),
            (5, 16),
        ] {
            let mut bytes = original.clone();
            let base = u32_to_usize(word(&bytes, DIRECTORY + i * 8));
            put(&mut bytes, base + off, u32::MAX);
            reseal(&mut bytes);
            assert!(
                matches!(VerifiedRelocWorld::mount_verified(&bytes), Err(InvalidTable(_) | Bounds)),
                "section {i} byte {off}"
            );
        }
    }

    #[test]
    fn resealed_in_range_ordinals_must_preserve_order_and_coverage() -> Result<(), RelocError> {
        let base = writer();
        let mut items = [base.items[0]; 2];
        items[1].head.key = ItemKey(43);
        let crates = [RelocCrate { item_count: 2, ..base.crates[0] }];
        let rows = [base.impls[0]; 2];
        let input = RelocWorldWriter { items: &items, crates: &crates, impls: &rows, ..base };
        let original = input.fixture_bytes()?;
        VerifiedRelocWorld::mount_verified(&original)?;
        for (kind, off, value, why) in [
            (Symbols, 16 + 2 * 44 + 4, 0, "key order"),
            (Impls, 8 + 2 * 16 + 16 + 4, 0, "impl posting"),
            (Impls, 8 + 2 * 16 + 12, 1, "impl coverage"),
            (Impls, 8 + 2 * 16 + 12, 0, "impl directory"),
        ] {
            let mut bytes = original.clone();
            let start = u32_to_usize(word(&bytes, kind.descriptor()));
            put(&mut bytes, start + off, value);
            reseal(&mut bytes);
            assert_eq!(VerifiedRelocWorld::mount_verified(&bytes).err(), Some(InvalidTable(why)));
        }
        for (kind, column) in [(Heads, 4), (Bodies, 8)] {
            let mut bytes = original.clone();
            let data = range(&bytes, kind.descriptor());
            let symbols = u32_to_usize(word(&bytes, Symbols.descriptor()));
            // Keep the redundant row offset consistent, but place it beyond
            // the final sentinel so only the monotonicity check can reject it.
            put(&mut bytes, u32_to_usize(data.offset) + 8, data.len + 1);
            put(&mut bytes, symbols + 16 + 12 + column, data.len + 1);
            reseal(&mut bytes);
            assert_eq!(
                VerifiedRelocWorld::mount_verified(&bytes).err(),
                Some(InvalidTable("blob offset"))
            );
        }
        items[1].head.key = items[0].head.key;
        assert_eq!(
            RelocWorldWriter { items: &items, crates: &crates, ..writer() }.fixture_bytes(),
            Err(InvalidTable("duplicate item key"))
        );
        Ok(())
    }

    #[test]
    fn writer_releases_each_partial_allocation_on_refusal() {
        let events = match blaze_own::testing::every_failure(&Global, |allocator| {
            let erased = blaze_own::Erased::new(allocator);
            let alloc = erased.handle();
            let result = writer().encode(alloc);
            if let Err(error) = &result {
                assert!(matches!(error, RelocError::Allocation(AllocFailure::Refused { .. })));
            }
            let bytes = scratch(result?, alloc);
            VerifiedRelocWorld::mount_verified(&bytes)?;
            Ok::<(), RelocError>(())
        }) {
            Ok(events) => events,
            Err(err) => panic!("writer allocation failure simulation failed: {err:?}"),
        };
        assert!(events > 0);
    }

    #[test]
    fn repeated_slices_overflow_before_output_allocation() {
        const BLOCK: &[u8] = &[0; 65_536];
        let mut code = Vec::new_in(Global);
        code.resize(32_768, RelocCode { code: BLOCK, relocations: BLOCK });
        let input = RelocWorldWriter { code: &code, impls: &[], ..writer() };
        let alloc = blaze_own::testing::FailAt::never(Global);
        let erased = blaze_own::Erased::new(&alloc);
        let mut out = scratch(CapVec::new(), erased.handle());
        assert_eq!(input.write_to(&mut out, erased.handle()), Err(TooLarge));
        assert_eq!(alloc.seen(), 0);
        assert!(out.is_empty());
    }

    #[test]
    fn empty_world_and_writer_limits() -> Result<(), RelocError> {
        let input = RelocWorldWriter {
            crates: &[],
            items: &[],
            symbols: &[],
            impls: &[],
            code: &[],
            ..writer()
        };
        let bytes = input.fixture_bytes()?;
        let world = VerifiedRelocWorld::mount_verified(&bytes)?;
        assert_eq!(world.lookup_symbol(0, 0, 0), None);
        assert_eq!(world.lookup_item(ItemKey(0)), None);
        assert!(world.impl_postings(0, 0).is_empty());
        let dup = [writer().symbols[0]; 2];
        assert_eq!(
            RelocWorldWriter { symbols: &dup, ..writer() }.fixture_bytes(),
            Err(RelocError::DuplicateSymbol)
        );
        let mut buf = scratch(CapVec::new(), Alloc::global());
        let result = with alloc = Alloc::global() { table(&mut buf, crate::u32_to_usize(u32::MAX), 16, 4) };
        assert_eq!(result, Err(TooLarge));
        let mut crates = [writer().crates[0]; 2];
        crates[0].item_count = u32::MAX;
        crates[1].first_item = u32::MAX;
        assert_eq!(RelocWorldWriter { crates: &crates, ..writer() }.fixture_bytes(), Err(TooLarge));
        Ok(())
    }
}
