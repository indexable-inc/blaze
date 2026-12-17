//! blaze's store: the plain store ([`plain`]), content-keyed records in a few immutable segment
//! files under a two-slot head, read in place with no lock; and the [`Key`] a value is kept
//! under, the BLAKE3 hash of exactly what it was made from (the source, cfg, features, target,
//! toolchain, the layout facts read, the schema and code of what made it). A key that misses an
//! input is a bug.
//!
//! The content-addressed store of packs that was here (its index, pool, pump, collector and
//! remote tier) is deleted: nothing live reached it once the plain store was the only form a
//! root opens.

#![feature(allocator_api)]
// `#![blaze::sans_io]` marks a sans-IO core for `blaze::sans_io_core` (the plain store's core,
// format, probe, image and proofs).
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
// errors-must-be-handled.md: the proof crate; a new discard is an error here.
#![deny(blaze::discarded_error)]

// Round unsigned sizes up without overflowing the numerator, including in const layouts.
const fn ceil_ratio(size: usize, unit: usize) -> usize {
    size / unit + if size % unit == 0 { 0 } else { 1 }
}

const fn ceil_ratio_u32(size: u32, unit: u32) -> u32 {
    size / unit + if size % unit == 0 { 0 } else { 1 }
}

const fn ceil_ratio_u64(size: u64, unit: u64) -> u64 {
    size / unit + if size % unit == 0 { 0 } else { 1 }
}

const fn ceil_ratio_u128(size: u128, unit: u128) -> u128 {
    size / unit + if size % unit == 0 { 0 } else { 1 }
}

const fn round_up(size: usize, unit: usize) -> usize {
    ceil_ratio(size, unit) * unit
}

const fn round_up_u64(size: u64, unit: u64) -> u64 {
    ceil_ratio_u64(size, unit) * unit
}

/// Keep scratch storage paired with the allocator used for growth, including on early returns.
fn scratch_vec<'a, T>(
    capacity: usize,
    alloc: blaze_own::Alloc<'a>,
) -> blaze_own::LinearGuard<blaze_own::cap::Vec<T>, impl FnOnce(blaze_own::cap::Vec<T>) + 'a> {
    use blaze_own::{DropWith, LinearGuard, cap::Vec};
    let values = with (alloc = alloc) { Vec::with_capacity(capacity) };
    LinearGuard::new(values, move |v| v.drop_with(alloc))
}

fn prefix<const N: usize>(bytes: &[u8]) -> Option<&[u8; N]> {
    Some(blaze_own::pod::must_from_bytes(bytes.get(..N)?))
}

fn split_prefix<const N: usize>(bytes: &[u8]) -> Option<(&[u8; N], &[u8])> {
    Some((prefix(bytes)?, bytes.get(N..)?))
}

fn byte_rows<const N: usize>(bytes: &[u8]) -> (&[[u8; N]], &[u8]) {
    let (rows, tail) = bytes.split_at(bytes.len() - bytes.len() % N);
    (blaze_own::pod::must_cast_slice(rows), tail)
}

pub mod elias_fano;
pub mod iblt;
pub mod lthash;
pub mod machine;
pub mod plain;
pub mod ptrhash;
pub mod re_pgm;
pub mod rans;
pub mod ribbon;

pub use re_pgm::{RePgm, RePgmView};

#[cfg(test)]
mod frontier_tests;

#[cfg(test)]
#[track_caller]
pub(crate) fn must_ok<T, E: core::fmt::Debug>(result: Result<T, E>, msg: &str) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("{msg}: {error:?}"),
    }
}

#[cfg(test)]
#[track_caller]
pub(crate) fn must_err<T: core::fmt::Debug, E>(result: Result<T, E>, msg: &str) -> E {
    match result {
        Err(error) => error,
        Ok(value) => panic!("{msg}: unexpected success {value:?}"),
    }
}

#[cfg(test)]
#[track_caller]
pub(crate) fn must_some<T>(value: Option<T>, msg: &str) -> T {
    match value {
        Some(value) => value,
        None => panic!("{msg}"),
    }
}

use core::fmt;

use blaze_core::FileName;
use blaze_format::SchemaHash;
use blaze_ids::{ContentId, Hasher};
use blaze_int::Int;

/// Split byte counters into exact halves so only the final sum rounds to binary64.
#[cfg(test)]
fn metric_count(count: u64) -> f64 {
    let high = (count >> 32).truncate_to::<u32>();
    let low = count.truncate_to::<u32>();
    f64::from(high) * 4_294_967_296.0 + f64::from(low)
}

/// What a value was made from, hashed.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Key(pub ContentId);

fn splitmix64(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

/// Persisted by Ribbon and PtrHash. Change both format tags when this changes.
/// The four independent products fold high bits down before combining lanes.
/// An odd multiply alone preserves bit-63 flips, which cancel in pairwise sums.
#[inline]
fn index_words(key: &[u8; 32], seed: u64) -> [u64; 3] {
    let &[a, b, c, d]: &[[u8; 8]; 4] = blaze_own::pod::cast_ref(key);
    let lane = |bytes, multiplier, shift: u32| {
        let x = u64::from_le_bytes(bytes);
        let product = (x ^ (x >> 32)).wrapping_mul(multiplier);
        product ^ (product >> shift)
    };
    let a = lane(a, 0xa076_1d64_78bd_642f, 29);
    let b = lane(b, 0xe703_7ed1_a0b4_28db, 31);
    let c = lane(c, 0x8ebc_6af0_9c88_c6e3, 27);
    let d = lane(d, 0x5899_65cc_7537_4cc3, 33);
    let next = seed.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let last = next.wrapping_add(0x9e37_79b9_7f4a_7c15);
    [
        splitmix64(a.wrapping_add(b.rotate_left(11)).rotate_left(17) ^ c.wrapping_add(d) ^ seed),
        splitmix64(a.wrapping_add(c).rotate_left(31) ^ b.wrapping_add(d) ^ next),
        splitmix64(a.wrapping_add(d).rotate_left(47) ^ b.wrapping_add(c.rotate_left(23)) ^ last),
    ]
}

impl Key {
    /// The key of what `producer` makes from `inputs` (#1439): `schema` is the schema of the
    /// value made, `producer` the content ID of the code that made it (the code in its own
    /// dependency closure, never a hash of all of blaze's sources), `inputs` the content ID of
    /// every input it read, in the order it read them. An input left out is a bug: the value
    /// would be reused for inputs it was not made from.
    pub fn of(schema: SchemaHash, producer: ContentId, inputs: &[ContentId]) -> Key {
        let mut hasher = Hasher::new("blaze v2 store key 1");
        hasher.id(&schema.0).id(&producer).update(&inputs.len().widen_to::<u64>().to_le_bytes());
        for input in inputs {
            hasher.id(input);
        }
        Key(hasher.finish())
    }
}

/// A value whose bytes are not what the store recorded.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Corrupt {
    pub key: Key,
    pub pack: FileName,
    pub what: CorruptWhy,
}

/// What is wrong with a [`Corrupt`] value, by kind: no text is made until it is shown.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CorruptWhy {
    /// Its index entry does not decode: what is wrong with the entry.
    Entry(&'static str),
    /// Its `len` bytes at `at` fail their CRC-32C `crc`: they changed on the disk after the
    /// segment was proved.
    Crc { len: u32, at: u64, crc: u32 },
}

impl fmt::Display for CorruptWhy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CorruptWhy::Entry(what) => f.write_str(what),
            CorruptWhy::Crc { len, at, crc } => write!(f, "its {len} bytes at {at} fail their CRC-32C {crc:08x}: changed on the disk after the segment was proved"),
        }
    }
}

impl fmt::Display for Corrupt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "the value of {:?} in {} is corrupt: {}", self.key.0, self.pack, self.what)
    }
}
