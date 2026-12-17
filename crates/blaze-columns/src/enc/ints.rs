//! An integer column: its values (`u64`; a narrower column widens) in blocks of [`BLOCK`],
//! each block in the scheme the chooser picked for it, behind a directory of where each block
//! starts; or a dictionary: its distinct values in order of first use as one such column, and
//! each row's code into them as another (Abadi, Madden and Ferreira, SIGMOD 2006, for
//! compression a column store reads without decompressing; BtrBlocks, Kuschewski et al.,
//! SIGMOD 2023, for choosing per block and cascading the codes into a second scheme).
//!
//! # Layout
//!
//! A column of blocks: kind 0 (1 byte), `len` (`u32`), the directory (an [`ENTRY`] of 24
//! bytes a block: its scheme, parameters and body's start, [`block`]'s table), the bodies end
//! to end, [`PAD`] zero bytes. A
//! dictionary: kind 1, `len`, the bytes of its values column (`u32`), the values column, the
//! codes column (each a column of blocks). A dictionary's columns are never dictionaries, so
//! nothing recurses.
//!
//! # Choosing
//!
//! A block's scheme is chosen by its exact size: every scheme within the policy's `get` bound
//! sizes the block in one pass of arithmetic, no bytes written, and the smallest wins, a tie
//! going to the cheaper `get` ([`Scheme::ALL`]'s order). The dictionary is chosen the same way
//! against the column of blocks: built (hashing each value once, blaze-kit's [`Dict`]), sized,
//! kept only when strictly smaller. For blocks of 1,024 an exact plan is a handful of passes
//! over 8 KiB, cheaper than sampling would be; sampling is where a trial is dear (FSST's
//! table, in [`super::strs`]).

use blaze_int::Int;
use blaze_kit::Dict;
use blaze_own::{Alloc, LinearGuard, cap::Vec};

use super::bits::{BLOCK, PAD};
use super::block::{self, ENTRY, Entry, GetCost, Plan, Scheme};
use super::plant::{self, Plant};
use super::{EncError, Output, len32, patch32, read8, read32};

const KIND_BLOCKS: u8 = 0;
const KIND_DICT: u8 = 1;

/// Whether a column is written as a dictionary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DictUse {
    Never,
    /// When it is strictly smaller than the column of blocks.
    Try,
    Always,
}

/// How an integer column is chosen.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntPolicy {
    /// The dearest `get` a block may cost.
    pub max_get: GetCost,
    pub dict: DictUse,
    /// Every block in this scheme (the cost example's rows), else the chooser's pick.
    pub only: Option<Scheme>,
}

impl IntPolicy {
    /// What a record's column takes: a `get` of at most a binary search over a block's runs.
    pub const RECORD: IntPolicy = IntPolicy { max_get: GetCost::Log, dict: DictUse::Try, only: None };
    /// One load a `get`, no dictionary: a string column's offsets.
    pub const CONSTANT: IntPolicy = IntPolicy { max_get: GetCost::Constant, dict: DictUse::Never, only: None };
}

/// What the chooser wrote.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntChoice {
    pub dict: bool,
    /// Blocks in each scheme of [`Scheme::ALL`] (of the codes column, for a dictionary).
    pub blocks: [usize; 5],
    pub bytes: usize,
}

/// The plan of one block under `policy`.
fn choose(values: &[u64], policy: IntPolicy) -> Plan {
    if let Some(only) = policy.only {
        return Plan::of(only, values);
    }
    let n = values.len();
    let mut best = Plan::of(Scheme::For, values);
    let mut best_size = best.size(n);
    for scheme in Scheme::ALL {
        if scheme == Scheme::For || scheme.cost() > policy.max_get {
            continue;
        }
        let plan = Plan::of(scheme, values);
        let size = plan.size(n);
        if size < best_size {
            (best, best_size) = (plan, size);
        }
    }
    best
}

/// Bytes the column of blocks of `values` takes under `policy` (each plan's size holds its
/// directory entry).
/// Even two columns of u32::MAX rows fit u64, including both RLE streams.
fn blocks_size(values: &[u64], policy: IntPolicy) -> u64 {
    let blocks: u64 = values.chunks(BLOCK).map(|chunk| choose(chunk, policy).size(chunk.len()).widen_to::<u64>()).sum();
    5 + blocks + PAD.widen_to::<u64>()
}

/// Appends the column of blocks of `values`; the blocks in each scheme.
fn write_blocks(
    values: &[u64],
    policy: IntPolicy,
    #[blaze::consumes] out: &mut Vec<u8>,
) -> Result<[usize; 5], EncError>
using alloc: Alloc<'_> {
    let len = len32(values.len(), "an integer column")?;
    let blocks = super::groups(values.len(), BLOCK);
    out.put(&[KIND_BLOCKS])?;
    out.put(&len.to_le_bytes())?;
    let dir = out.len();
    let _ = out.zeros(ENTRY * blocks)?;
    let bodies = out.len();
    let mut counts = [0usize; 5];
    for (b, chunk) in values.chunks(BLOCK).enumerate() {
        let plan = choose(chunk, policy);
        let start = len32(out.len() - bodies, "an integer column's bytes")?;
        plan.write_body(chunk, out.zeros(plan.size(chunk.len()) - ENTRY)?)?;
        let at = dir + ENTRY * b;
        let slot = out.get_mut(at..at + ENTRY).ok_or(EncError::Corrupt {
            what: "a missing block directory entry", at,
        })?;
        plan.write_entry(start, slot);
        let count = Scheme::ALL.iter().zip(counts.iter_mut())
            .find_map(|(&s, count)| (s == plan.scheme()).then_some(count))
            .ok_or(EncError::Corrupt { what: "an unlisted block scheme", at })?;
        *count += 1;
    }
    out.put(&[0; PAD])?;
    Ok(counts)
}

/// The dictionary of `values`: its distinct values in first-use order, and each row's code
/// widened to the `u64` a column holds.
fn dictionary<'a>(values: &[u64]) -> Result<(
    LinearGuard<Vec<u64>, impl FnOnce(Vec<u64>)>,
    LinearGuard<Vec<u64>, impl FnOnce(Vec<u64>)>,
), EncError> using alloc: Alloc<'a> {
    let mut dict = Dict::<u32, u64, Alloc<'a>>::new_in(alloc);
    for &v in values {
        let _ = dict.try_push(v).map_err(|refused| EncError::Alloc(refused.why))?;
    }
    let mut distinct = super::scratch(dict.distinct())?;
    distinct.extend_from_slice(dict.values());
    let mut codes = super::scratch(values.len())?;
    for (row, &code) in dict.codes().iter().enumerate() {
        let code = u64::from(code);
        codes.push(if plant::on(Plant::DictCodePlusOne) && row > 0 { code + 1 } else { code });
    }
    Ok((distinct, codes))
}

/// Appends `values` as a column under `policy`. Supply the allocator of `out` for both
/// growth and scratch. On refusal the original prefix is intact but a partial column may follow.
pub fn encode_ints(
    values: &[u64],
    policy: IntPolicy,
    #[blaze::consumes] out: &mut Vec<u8>,
) -> Result<IntChoice, EncError>
using alloc: Alloc<'_> {
    let len = len32(values.len(), "an integer column")?;
    let start = out.len();
    let dict = match policy.dict {
        DictUse::Never => None,
        DictUse::Try | DictUse::Always => {
            let (distinct, codes) = dictionary(values)?;
            let size = 9 + blocks_size(&distinct, policy) + blocks_size(&codes, policy);
            let keep = policy.dict == DictUse::Always || size < blocks_size(values, policy);
            keep.then_some((distinct, codes))
        }
    };
    let (is_dict, blocks) = match dict {
        None => (false, write_blocks(values, policy, out)?),
        Some((distinct, codes)) => {
            out.put(&[KIND_DICT])?;
            out.put(&len.to_le_bytes())?;
            let size_at = out.len();
            out.put(&[0; 4])?;
            let values_at = out.len();
            let _ = write_blocks(&distinct, policy, out)?;
            let size = len32(out.len() - values_at, "a dictionary's values")?;
            patch32(out, size_at, size)?;
            (true, write_blocks(&codes, policy, out)?)
        }
    };
    Ok(IntChoice { dict: is_dict, blocks, bytes: out.len() - start })
}

/// Bytes [`encode_ints`] would write, planned without writing them.
pub fn ints_size(values: &[u64], policy: IntPolicy, alloc: Alloc<'_>) -> Result<usize, EncError> {
    let _ = len32(values.len(), "an integer column")?;
    let plain = blocks_size(values, policy);
    let size = match policy.dict {
        DictUse::Never => plain,
        DictUse::Try | DictUse::Always => {
            let (distinct, codes) = with alloc = alloc { dictionary(values) }?;
            let dict = 9 + blocks_size(&distinct, policy) + blocks_size(&codes, policy);
            if policy.dict == DictUse::Always || dict < plain { dict } else { plain }
        }
    };
    let Ok(bytes) = usize::try_from(size) else {
        return Err(EncError::AddressSpace { what: "an integer column's bytes", size });
    };
    Ok(bytes)
}

/// A column of blocks, checked by [`Blocks::open`].
#[derive(Clone, Copy, Debug)]
pub struct Blocks<'a> {
    /// The directory: an [`ENTRY`] a block.
    dir: &'a [u8],
    /// The blocks' bodies end to end, then the padding.
    bodies: &'a [u8],
    len: usize,
}

impl<'a> Blocks<'a> {
    /// The column of blocks at the start of `bytes`, every block's entry checked; the bytes
    /// it takes. `at` is its place, for errors.
    fn open(bytes: &'a [u8], at: usize) -> Result<(Blocks<'a>, usize), EncError> {
        let corrupt = |what, off: usize| EncError::Corrupt { what, at: at.saturating_add(off) };
        if read8(bytes, 0, "a column's kind")? != KIND_BLOCKS {
            return Err(corrupt("not a column of blocks", 0));
        }
        let len = blaze_int::idx(read32(bytes, 1, "a column's length")?);
        let blocks = super::groups(len, BLOCK);
        let data = 5 + ENTRY * blocks;
        let (Some(dir), Some(rest)) = (bytes.get(5..data), bytes.get(data..)) else {
            return Err(corrupt("a directory past the column's end", 5));
        };
        let mut end = 0usize;
        for (b, raw) in dir.chunks_exact(ENTRY).enumerate() {
            let place = 5 + ENTRY * b;
            let raw = super::array_at::<ENTRY>(raw, 0).ok_or(corrupt("a truncated directory entry", place))?;
            if raw[ENTRY - 1] != 0 {
                return Err(corrupt("an entry whose last byte is not zero", place));
            }
            let e = Entry::read(raw);
            if e.at != end {
                return Err(corrupt("a block that does not start where the one before ends", place));
            }
            let n = (len - b * BLOCK).min(BLOCK);
            end = e.at + block::check(&e, rest, n, at.saturating_add(place))?;
        }
        let size = data + end + PAD;
        let bodies = bytes.get(data..size).ok_or(corrupt("a column without its padding", data + end))?;
        if bodies.iter().skip(end).any(|&byte| byte != 0) {
            return Err(corrupt("a column without its padding", data + end));
        }
        Ok((Blocks { dir, bodies, len }, size))
    }

    pub fn len(&self) -> usize {
        self.len
    }

    /// Block `b`'s entry, `b` below the blocks.
    #[inline(always)]
    fn entry(&self, b: usize) -> Option<Entry> {
        super::array_at::<ENTRY>(self.dir, b.checked_mul(ENTRY)?).map(Entry::read)
    }

    /// Value `i`, below `len`: block `i / BLOCK`'s entry, then, for `For` and `Linear`, one
    /// load of the packed value. Returns zero outside the column, which is
    /// also a valid value. Check `i < len()` to distinguish missing rows.
    #[inline(always)]
    pub fn get(&self, i: usize) -> u64 {
        if i >= self.len {
            return 0;
        }
        self.entry(i / BLOCK).map_or(0, |e| block::get(&e, self.bodies, i % BLOCK))
    }

    /// The number of values in block `b`.
    pub fn block_len(&self, b: usize) -> usize {
        self.len.saturating_sub(b.saturating_mul(BLOCK)).min(BLOCK)
    }

    /// Returns the number written, or zero for a missing block or a short buffer.
    pub fn decode_block(&self, b: usize, out: &mut [u64], vector: bool) -> usize {
        let n = self.block_len(b);
        let Some(dst) = out.get_mut(..n) else { return 0 };
        let Some(entry) = self.entry(b) else { return 0 };
        block::decode(&entry, self.bodies, dst, vector);
        n
    }
}

/// An integer column, checked once by [`IntView::open`]: reads through it check nothing again.
#[derive(Clone, Copy, Debug)]
pub enum IntView<'a> {
    Blocks(Blocks<'a>),
    Dict { values: Blocks<'a>, codes: Blocks<'a> },
}

impl<'a> IntView<'a> {
    /// The column at the start of `bytes`, and the bytes it takes; `at` is its place in a
    /// larger column, for errors.
    pub fn open_at(bytes: &'a [u8], at: usize) -> Result<(IntView<'a>, usize), EncError> {
        match read8(bytes, 0, "a column's kind")? {
            KIND_BLOCKS => {
                let (blocks, size) = Blocks::open(bytes, at)?;
                Ok((IntView::Blocks(blocks), size))
            }
            KIND_DICT => {
                let len = blaze_int::idx(read32(bytes, 1, "a column's length")?);
                let values_size = blaze_int::idx(read32(bytes, 5, "a dictionary's values size")?);
                let values_at = at.saturating_add(9);
                let rest = bytes.get(9..).ok_or(EncError::Corrupt { what: "missing dictionary values", at: values_at })?;
                let (values, size) = Blocks::open(rest, values_at)?;
                if size != values_size {
                    return Err(EncError::Corrupt { what: "a dictionary's values of another size", at: at.saturating_add(5) });
                }
                let codes_at = values_at.saturating_add(size);
                let encoded = rest.get(size..).ok_or(EncError::Corrupt { what: "missing dictionary codes", at: codes_at })?;
                let (codes, codes_size) = Blocks::open(encoded, codes_at)?;
                if codes.len != len || (values.len == 0 && len > 0) {
                    return Err(EncError::Corrupt { what: "a dictionary's codes of another length", at: at.saturating_add(1) });
                }
                Ok((IntView::Dict { values, codes }, 9 + size + codes_size))
            }
            _ => Err(EncError::Corrupt { what: "an unknown column kind", at }),
        }
    }

    /// The column that is all of `bytes`.
    pub fn open(bytes: &'a [u8]) -> Result<IntView<'a>, EncError> {
        let (view, size) = IntView::open_at(bytes, 0)?;
        if size != bytes.len() {
            return Err(EncError::Corrupt { what: "bytes after the column", at: size });
        }
        Ok(view)
    }

    pub fn len(&self) -> usize {
        match self {
            IntView::Blocks(blocks) => blocks.len,
            // Public variants can pair independently opened blocks. Without
            // any values, even a nonempty codes column has no readable rows.
            IntView::Dict { values, codes } => if values.len == 0 { 0 } else { codes.len },
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Value `i`, or zero outside the column. Zero is also a valid value,
    /// so check `i < len()` first to distinguish missing rows.
    #[inline(always)]
    pub fn get(&self, i: usize) -> u64 {
        match self {
            IntView::Blocks(blocks) => blocks.get(i),
            IntView::Dict { values, codes } => {
                if i >= codes.len { return 0; }
                values.get(code_index(codes.get(i), values.len))
            }
        }
    }

    /// Adjacent string offsets usually share a directory entry. Columns opened
    /// from other writers may use any scheme, including a dictionary.
    #[inline(always)]
    pub(super) fn offsets(&self, i: usize) -> (u64, u64) {
        if i >= self.len().saturating_sub(1) {
            return (0, 0);
        }
        if let IntView::Blocks(blocks) = self {
            let j = i % BLOCK;
            if j != BLOCK - 1 {
                let Some(e) = blocks.entry(i / BLOCK) else { return (0, 0) };
                return (block::get(&e, blocks.bodies, j), block::get(&e, blocks.bodies, j + 1));
            }
        }
        let end = self.get(i + 1);
        (self.get(i), end)
    }

    pub fn blocks(&self) -> usize {
        super::groups(self.len(), BLOCK)
    }

    /// Fills `out` (at least [`BLOCK`] long) with block `b`'s values, unpacked by vector;
    /// returns zero without writing for a missing block or a short buffer.
    pub fn decode_block(&self, b: usize, out: &mut [u64]) -> usize {
        self.decode_block_as(b, out, true)
    }

    /// [`IntView::decode_block`] by the scalar unpack: its twin.
    pub fn decode_block_scalar(&self, b: usize, out: &mut [u64]) -> usize {
        self.decode_block_as(b, out, false)
    }

    fn decode_block_as(&self, b: usize, out: &mut [u64], vector: bool) -> usize {
        match self {
            IntView::Blocks(blocks) => blocks.decode_block(b, out, vector),
            IntView::Dict { values, codes } => {
                if values.len == 0 {
                    return 0;
                }
                let n = codes.decode_block(b, out, vector);
                for v in out.iter_mut().take(n) {
                    *v = values.get(code_index(*v, values.len));
                }
                n
            }
        }
    }
}

/// A code as an index into `len` values, clamped: a code past them is a corrupt column the
/// record's digest refuses, never a read past the values.
#[inline(always)]
fn code_index(code: u64, len: usize) -> usize {
    usize::try_from(code).unwrap_or(usize::MAX).min(len.saturating_sub(1))
}
