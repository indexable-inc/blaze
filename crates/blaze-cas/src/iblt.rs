//! Streaming Rateless IBLT set reconciliation over BLAKE3 digests.
//!
//! Yang et al., SIGCOMM 2024 (arXiv:2402.02668). Every digest visits cell zero.
//! Later visits use the integer inverse CDF for rho(i) = 2 / (i + 2).
//! Framing detects damage in transit. A sketch is not an authentication proof.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::fmt;

use blaze_ids::{ContentId, crc32c};
use blaze_int::{Int, Narrowed};
use blaze_own::{Alloc, AllocFailure, BTreeSet, DropWith, Heap4, Vec, cap, replace_linear};

/// A BLAKE3 digest.
pub type Digest = [u8; 32];

/// The byte width of a coded symbol in a batch.
pub const SYMBOL_BYTES: usize = 48;
const HEADER_BYTES: usize = 12;
const CHECKSUM_BYTES: usize = 4;
const MAGIC: &[u8; 4] = b"BRIB";
const VERSION: u32 = 1;

/// An additive count and two XOR accumulators.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
#[repr(C)]
pub struct CodedSymbol {
    pub count: i64,
    pub key_sum: Digest,
    pub hash_sum: u64,
}

const _: () = assert!(core::mem::size_of::<CodedSymbol>() == SYMBOL_BYTES);

impl CodedSymbol {
    fn is_zero(self) -> bool {
        self.count == 0 && self.key_sum == [0; 32] && self.hash_sum == 0
    }

    fn pure(self) -> bool {
        matches!(self.count, -1 | 1) && hash_key(&self.key_sum) == self.hash_sum
    }

    fn combine(self, other: Self, subtract: bool) -> Result<Self, Error> {
        let count = if subtract {
            self.count.checked_sub(other.count)
        } else {
            self.count.checked_add(other.count)
        };
        let mut key_sum = self.key_sum;
        for (byte, rhs) in key_sum.iter_mut().zip(other.key_sum) {
            *byte ^= rhs;
        }
        Ok(Self {
            count: count.ok_or(Error::Corrupt)?,
            key_sum,
            hash_sum: self.hash_sum ^ other.hash_sum,
        })
    }

    fn from_wire(bytes: &[u8; SYMBOL_BYTES]) -> Self {
        let [count, a, b, c, d, hash]: &[[u8; 8]; 6] = blaze_own::pod::cast_ref(bytes);
        Self {
            count: i64::from_le_bytes(*count),
            key_sum: *blaze_own::pod::cast_ref(&[*a, *b, *c, *d]),
            hash_sum: u64::from_le_bytes(*hash),
        }
    }
}

fn word(bytes: &Digest) -> u64 {
    let [first, ..]: &[[u8; 8]; 4] = blaze_own::pod::cast_ref(bytes);
    u64::from_le_bytes(*first)
}

/// An independently domain-separated 64-bit purity check.
pub fn hash_key(key: &Digest) -> u64 {
    if *key == [0; 32] {
        return 0;
    }
    word(&ContentId::of("blaze rateless IBLT purity 1", key).0)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Error {
    /// Magic, version, length, count, or checksum did not match.
    Frame,
    /// A cell is impossible, or peels contradict a previous peel or the local set.
    Corrupt,
    /// The input ended before all cells cleared.
    Incomplete,
    /// The index or frame size could not hold more data.
    Capacity,
    Allocation(AllocFailure),
    Narrow(Narrowed),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Frame => f.write_str("invalid rateless IBLT batch"),
            Self::Corrupt => f.write_str("inconsistent rateless IBLT symbols"),
            Self::Incomplete => f.write_str("rateless IBLT stream ended before reconciliation"),
            Self::Narrow(cause) => fmt::Display::fmt(cause, f),
            Self::Allocation(cause) => fmt::Display::fmt(cause, f),
            Self::Capacity => f.write_str("rateless IBLT capacity exceeded"),
        }
    }
}

impl core::error::Error for Error {}

/// Size of a nonempty frame holding this many symbols.
pub fn batch_len(symbols: usize) -> Result<usize, Error> {
    if symbols == 0 || u32::try_from(symbols).is_err() {
        return Err(Error::Frame);
    }
    symbols.checked_mul(SYMBOL_BYTES)
        .and_then(|len| len.checked_add(HEADER_BYTES + CHECKSUM_BYTES))
        .ok_or(Error::Capacity)
}

/// Append an LE frame directly to the caller's buffer.
pub fn encode_batch(symbols: &[CodedSymbol], out: &mut Vec<u8, Alloc<'_>>) -> Result<(), Error> {
    let len = batch_len(symbols.len())?;
    let count = symbols.len().narrow::<u32>().map_err(Error::Narrow)?;
    out.try_reserve(len).map_err(Error::Allocation)?;
    let start = out.len();
    out.extend_from_slice(MAGIC);
    out.extend_from_slice(&VERSION.to_le_bytes());
    out.extend_from_slice(&count.to_le_bytes());
    for symbol in symbols {
        out.extend_from_slice(&symbol.count.to_le_bytes());
        out.extend_from_slice(&symbol.key_sum);
        out.extend_from_slice(&symbol.hash_sum.to_le_bytes());
    }
    let crc = crc32c::crc32c(out.get(start..).ok_or(Error::Frame)?);
    out.extend_from_slice(&crc.to_le_bytes());
    Ok(())
}

/// A frame checked in place. Iteration decodes only one 48-byte symbol at a time.
#[derive(Debug)]
pub struct Batch<'a> {
    body: &'a [u8],
}

impl<'a> Batch<'a> {
    pub fn decode(bytes: &'a [u8], max_symbols: usize) -> Result<Self, Error> {
        let header = crate::prefix::<HEADER_BYTES>(bytes).ok_or(Error::Frame)?;
        let [magic, version, count]: &[[u8; 4]; 3] = blaze_own::pod::cast_ref(header);
        if magic != MAGIC || u32::from_le_bytes(*version) != VERSION {
            return Err(Error::Frame);
        }
        let count = blaze_int::idx(u32::from_le_bytes(*count));
        if count > max_symbols || batch_len(count)? != bytes.len() {
            return Err(Error::Frame);
        }
        let end = bytes.len() - CHECKSUM_BYTES;
        let (frame, checksum) = bytes.split_at(end);
        let checksum = crate::prefix::<CHECKSUM_BYTES>(checksum).ok_or(Error::Frame)?;
        if crc32c::crc32c(frame) != u32::from_le_bytes(*checksum) {
            return Err(Error::Frame);
        }
        Ok(Self { body: frame.get(HEADER_BYTES..).ok_or(Error::Frame)? })
    }

    pub fn symbols(&self) -> impl ExactSizeIterator<Item = CodedSymbol> + '_ {
        crate::byte_rows::<SYMBOL_BYTES>(self.body).0.iter().map(CodedSymbol::from_wire)
    }
}

/// A digest's strictly increasing sequence of coded-cell indices.
#[derive(Clone, Copy, Debug)]
pub struct RandomMapping {
    prng: u64,
    last_idx: u64,
}

impl RandomMapping {
    pub fn new(key: &Digest) -> Self {
        let seed = ContentId::of("blaze rateless IBLT mapping 1", key);
        Self { prng: word(&seed.0) | 1, last_idx: 0 }
    }

    pub fn index(&self) -> u64 {
        self.last_idx
    }

    /// Advance to the next visit, or return `None` beyond the representable index range.
    pub fn advance(&mut self) -> Option<u64> {
        let r = self.prng.wrapping_mul(0xda942042e4dd58b5);
        self.prng = r;
        let radicand = (u128::from(r) + 1) << 62;
        // Integer Newton steps descend from above to the floor root. The
        // radicand is in [2^62, 2^126], so the seed is at most 2^64.
        let mut s = 1u128 << crate::ceil_ratio_u32(u128::BITS - radicand.leading_zeros(), 2);
        loop {
            let next = (s + radicand / s) / 2;
            if next >= s {
                break;
            }
            s = next;
        }
        let last = u128::from(self.last_idx);
        let numerator = (2 * last + 3) * ((1u128 << 63) - s);
        let diff = crate::ceil_ratio_u128(numerator, 2 * s).max(1);
        let next = match (last + diff).narrow::<u64>() {
            Ok(next) => Some(next),
            Err(Narrowed { .. }) => None,
        };
        self.last_idx = next.unwrap_or(u64::MAX);
        next
    }
}

/// A queue of items keyed by their next visit. The signed contribution of the
/// entire queue is supplied by its caller.
struct Schedule<'a> {
    alloc: Alloc<'a>,
    items: cap::Vec<CodedSymbol>,
    mapping: cap::Vec<RandomMapping>,
    next: Heap4<(u64, usize), Alloc<'a>>,
}

impl Drop for Schedule<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.items, cap::Vec::new()).drop_with(self.alloc);
        replace_linear(&mut self.mapping, cap::Vec::new()).drop_with(self.alloc);
    }
}

impl<'a> Schedule<'a> {
    fn new(capacity: usize, alloc: Alloc<'a>) -> Result<Self, Error> {
        let mut schedule = Self {
            alloc,
            items: cap::Vec::new(),
            mapping: cap::Vec::new(),
            next: Heap4::try_with_capacity_in(capacity, alloc).map_err(Error::Allocation)?,
        };
        with alloc = alloc {
            schedule.items.try_reserve_exact(capacity).map_err(Error::Allocation)?;
            schedule.mapping.try_reserve_exact(capacity).map_err(Error::Allocation)?;
        }
        Ok(schedule)
    }

    fn add(&mut self, symbol: CodedSymbol, mapping: RandomMapping) -> Result<(), Error> {
        let item = self.items.len();
        with alloc = self.alloc { self.items.try_push(symbol) }.map_err(|error| Error::Allocation(error.why))?;
        with alloc = self.alloc { self.mapping.try_push(mapping) }.map_err(|error| Error::Allocation(error.why))?;
        self.next.try_push((mapping.index(), item)).map_err(|error| Error::Allocation(error.why))
    }

    fn apply(&mut self, index: u64, mut cell: CodedSymbol, subtract: bool) -> Result<CodedSymbol, Error> {
        while let Some(&(next, item)) = self.next.peek() {
            if next != index {
                break;
            }
            cell = cell.combine(*self.items.get(item).ok_or(Error::Corrupt)?, subtract)?;
            if let Some(next) = self.mapping.get_mut(item).ok_or(Error::Corrupt)?.advance() {
                self.next.push_pop((next, item));
            } else {
                self.next.pop().ok_or(Error::Corrupt)?;
            }
        }
        Ok(cell)
    }
}

/// Encodes successive cells of a digest set. Duplicate inputs are coalesced.
pub struct Encoder<'a> {
    schedule: Schedule<'a>,
    index: u64,
}

impl<'a> Encoder<'a> {
    pub fn new(keys: &[Digest], alloc: Alloc<'a>) -> Result<Self, Error> {
        with alloc = alloc { Self::from_keys(keys) }
    }

    fn from_keys(keys: &[Digest]) -> Result<Self, Error> using alloc: Alloc<'a> {
        let mut sorted = match cap::Vec::try_from_slice(keys) {
            Ok(sorted) => sorted,
            Err(cause) => return Err(Error::Allocation(cause)),
        };
        sorted.sort_unstable();
        sorted.dedup();
        let mut schedule = Schedule::new(sorted.len(), alloc)?;
        for &key in sorted.iter() {
            schedule.add(CodedSymbol { count: 1, key_sum: key, hash_sum: hash_key(&key) }, RandomMapping::new(&key))?;
        }
        Ok(Self { schedule, index: 0 })
    }

    pub fn next_symbol(&mut self) -> Result<CodedSymbol, Error> {
        let next = self.index.checked_add(1).ok_or(Error::Capacity)?;
        let symbol = self.schedule.apply(self.index, CodedSymbol::default(), false)?;
        self.index = next;
        Ok(symbol)
    }

    fn contains(&self, key: &Digest) -> bool {
        self.schedule.items.binary_search_by(|symbol| symbol.key_sum.cmp(key)).is_ok()
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Metrics {
    pub symbols_exchanged: usize,
    pub local_only_count: usize,
    pub remote_only_count: usize,
}

#[derive(Debug)]
pub struct Difference<'a> {
    pub local_only: Vec<Digest, Alloc<'a>>,
    pub remote_only: Vec<Digest, Alloc<'a>>,
    pub metrics: Metrics,
}

/// Decodes successive local-minus-remote cells. Each successful peel removes
/// the item from past cells and schedules its removal from future cells.
pub struct Decoder<'a> {
    local: Schedule<'a>,
    remote: Schedule<'a>,
    cells: cap::Vec<CodedSymbol>,
    work: cap::Vec<usize>,
    peeled: BTreeSet<Digest, Alloc<'a>>,
    nonzero: usize,
    error: Option<Error>,
}

impl Drop for Decoder<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.cells, cap::Vec::new()).drop_with(self.local.alloc);
        replace_linear(&mut self.work, cap::Vec::new()).drop_with(self.local.alloc);
    }
}

impl<'a> Decoder<'a> {
    pub fn new(alloc: Alloc<'a>) -> Result<Self, Error> {
        Ok(Self {
            local: Schedule::new(0, alloc)?,
            remote: Schedule::new(0, alloc)?,
            cells: cap::Vec::new(),
            work: cap::Vec::new(),
            peeled: BTreeSet::new_in(alloc),
            nonzero: 0,
            error: None,
        })
    }

    pub fn push(&mut self, difference: CodedSymbol) -> Result<(), Error> {
        if let Some(error) = self.error {
            return Err(error);
        }
        let result = self.accept(difference);
        if let Err(error) = result {
            self.error = Some(error);
        }
        result
    }

    fn accept(&mut self, difference: CodedSymbol) -> Result<(), Error> {
        let index = self.cells.len();
        let wire_index = index.widen_to::<u64>();
        let cell = self.local.apply(wire_index, difference, true)?;
        let cell = self.remote.apply(wire_index, cell, true)?;
        if self.is_complete() && !cell.is_zero() {
            return Err(Error::Corrupt);
        }
        with alloc = self.local.alloc { self.cells.try_push(CodedSymbol::default()) }.map_err(|error| Error::Allocation(error.why))?;
        self.replace(index, cell)?;
        while let Some(index) = self.work.pop() {
            let pure = *self.cells.get(index).ok_or(Error::Corrupt)?;
            // Previous peels may already have cleared this candidate.
            if pure.pure() {
                self.peel(index, pure)?;
                if self.cells.first().ok_or(Error::Corrupt)?.is_zero() && self.nonzero != 0 {
                    return Err(Error::Corrupt);
                }
            }
        }
        Ok(())
    }

    fn replace(&mut self, index: usize, after: CodedSymbol) -> Result<(), Error> {
        let cell = self.cells.get_mut(index).ok_or(Error::Corrupt)?;
        if !cell.is_zero() {
            self.nonzero -= 1;
        }
        if !after.is_zero() {
            self.nonzero += 1;
            if after.pure() {
                with alloc = self.local.alloc { self.work.try_push(index) }.map_err(|error| Error::Allocation(error.why))?;
            }
        }
        *cell = after;
        Ok(())
    }

    fn peel(&mut self, index: usize, pure: CodedSymbol) -> Result<(), Error> {
        if !self.peeled.try_insert(pure.key_sum).map_err(|error| Error::Allocation(error.why))? {
            return Err(Error::Corrupt);
        }
        let mut mapping = RandomMapping::new(&pure.key_sum);
        let mut found = false;
        let end = self.cells.len().widen_to::<u64>();
        while mapping.index() < end {
            let visit = mapping.index().narrow::<usize>().map_err(Error::Narrow)?;
            found |= visit == index;
            let residual = self.cells.get(visit).ok_or(Error::Corrupt)?.combine(pure, true)?;
            self.replace(visit, residual)?;
            if mapping.advance().is_none() {
                break;
            }
        }
        if !found {
            return Err(Error::Corrupt);
        }
        if pure.count > 0 {
            self.local.add(pure, mapping)
        } else {
            self.remote.add(pure, mapping)
        }
    }

    pub fn is_complete(&self) -> bool {
        self.error.is_none() && !self.cells.is_empty() && self.nonzero == 0
    }

    pub fn finish(self) -> Result<Difference<'a>, Error> {
        if let Some(error) = self.error {
            return Err(error);
        }
        if !self.is_complete() {
            return Err(Error::Incomplete);
        }
        let local_only = sorted_digests(&self.local)?;
        let remote_only = sorted_digests(&self.remote)?;
        let metrics = Metrics {
            symbols_exchanged: self.cells.len(),
            local_only_count: local_only.len(),
            remote_only_count: remote_only.len(),
        };
        Ok(Difference { local_only, remote_only, metrics })
    }
}

fn sorted_digests<'a>(schedule: &Schedule<'a>) -> Result<Vec<Digest, Alloc<'a>>, Error> {
    let mut out = Vec::try_with_capacity_in(schedule.items.len(), schedule.alloc).map_err(Error::Allocation)?;
    for symbol in schedule.items.iter() {
        out.push(symbol.key_sum);
    }
    out.sort_unstable();
    Ok(out)
}

/// Pairs a local encoder with a remote symbol stream.
pub struct Reconciler<'a> {
    local: Encoder<'a>,
    decoder: Decoder<'a>,
    remote_count: Option<i64>,
}

impl<'a> Reconciler<'a> {
    pub fn new(keys: &[Digest], alloc: Alloc<'a>) -> Result<Self, Error> {
        Ok(Self { local: Encoder::new(keys, alloc)?, decoder: Decoder::new(alloc)?, remote_count: None })
    }

    /// Accepts every received symbol, including surplus symbols in a final batch.
    pub fn push(&mut self, remote: CodedSymbol) -> Result<(), Error> {
        if let Some(error) = self.decoder.error {
            return Err(error);
        }
        let result = self.accept(remote);
        if let Err(error) = result {
            self.decoder.error = Some(error);
        }
        result
    }

    fn accept(&mut self, remote: CodedSymbol) -> Result<(), Error> {
        let count = *self.remote_count.get_or_insert(remote.count);
        if remote.count < 0 || remote.count > count || (remote.count == 0 && !remote.is_zero()) {
            return Err(Error::Corrupt);
        }
        self.decoder.push(self.local.next_symbol()?.combine(remote, true)?)
    }

    pub fn is_complete(&self) -> bool {
        self.decoder.is_complete()
    }

    pub fn finish(self) -> Result<Difference<'a>, Error> {
        let diff = self.decoder.finish()?;
        if diff.local_only.iter().any(|key| !self.local.contains(key)) || diff.remote_only.iter().any(|key| self.local.contains(key)) {
            return Err(Error::Corrupt);
        }
        Ok(diff)
    }
}

#[cfg(test)]
#[path = "iblt_tests.rs"]
mod tests;
