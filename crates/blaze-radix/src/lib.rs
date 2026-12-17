//! Stable LSD radix sort over integer keys (docs/plan.md, "Sorting and
//! ordering"): addresses, offsets, IDs and ranks are sorted here, not by comparison.
//!
//! - Digits are 8 bits, or 11 bits from [`WIDE`] elements where that saves a pass.
//! - A digit every key shares is skipped: the bits some two keys differ in are the OR of all
//!   keys XOR their AND, read in one pass that also stops on input already in order.
//! - Up to [`SMALL`] elements it is an insertion sort.
//! - From [`PARALLEL`] elements each pass counts and scatters by chunks on several workers
//!   (as mold sorts): those given to [`on`] (or, deprecated, those of the pool the calling
//!   thread works for, named by the process-wide hook [`set_ambient`]). A stable
//!   sort's output is one permutation whatever the chunking, so it is the same on any number of
//!   threads.
//!
//! Cost: a pass reads and writes each element once, plus a prefix sum of 256 or 2048 counters
//! per chunk; the scratch is one buffer the size of the input (for [`sort_by_key`], of
//! `(key, index)` pairs, then one swap per misplaced item), the caller's with
//! [`sort_copy_by_key_in`]. A serial sort keeps its counters on the stack.
//!
//! Worker methods, [`sort`] and [`sort_pairs`] report reservation and incomplete pass errors.
//! The three ambient key projection functions panic on these errors. A failed pass leaves
//! the items a permutation. Panics escaping worker or key callbacks still unwind.
//!
//! Grouping by a key below a known bound (a node, a row, a shard) is [`csr`]'s counting sort
//! into compressed sparse rows, the same sort with one digit as wide as the bound.
//!
//! A leaf crate with no dependencies: `blaze-core`, which the model checker `blaze-check`
//! depends on, uses it, so it can depend on nothing that takes `blaze-check`
//! (docs/plan/design/model-checker.md). `blaze-ids` re-exports it as `blaze_ids::radix`.

#![feature(allocator_ext)]
// `#![blaze::trust]` below names blaze's tool; inert under rustc.
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::trust(
    unsafe,
    reason = "a parallel scatter: jobs write disjoint ranges of one buffer at once (`Parts`), which the `unsafe trait Workers` promises run exactly once each before `run` returns; and a CSR's items set to their length once every place is written"
)]
#![expect(
    unsafe_code,
    reason = "Workers provide disjoint parallel writes and join before scratch publication"
)]

// Not yet `#![no_std]`: the scratch of `sort`, `sort_pairs`, `sort_by_key` and the parallel
// counters are `Vec`s on the global heap (`Vec::new()`, `try_reserve_exact`), the public scratch
// is a `Vec<T>` (`sort_copy_by_key_in`), a parallel pass catches a job's panic to free its
// buffers first (`catch_unwind`, std's), and the deprecated `set_ambient` keeps its `OnceLock`.
// Each goes as one port with this crate's thirteen users (wave-1124-sansio, W1 group a's
// report).
use core::{ops::Range, panic::AssertUnwindSafe};
use core::sync::atomic::{AtomicBool, Ordering};
use std::{
    panic::{catch_unwind, resume_unwind},
    sync::OnceLock,
};

pub mod csr;
#[cfg(test)]
mod tests;

pub use csr::Csr;

/// Failure to allocate temporary storage or complete a radix pass.
#[derive(Debug)]
pub enum RadixError {
    Reserve(std::collections::TryReserveError),
    IncompleteSurvey,
    IncompleteCount,
    IncompleteScatter,
}

/// Up to this many elements, an insertion sort.
pub const SMALL: usize = 64;
/// From this many elements, 11-bit digits where they take fewer passes than 8-bit ones: below
/// it, the 2048 counters of a pass cost more than the pass they save.
pub const WIDE: usize = 1 << 15;
/// From this many elements, the passes run on several workers.
pub const PARALLEL: usize = 100_000;
/// The fewest elements a parallel job takes.
const MIN_CHUNK: usize = 1 << 14;
/// The most jobs a parallel pass is cut into: their counters stay a small part of the pass.
const MAX_JOBS: usize = 64;
/// The most digits in one plan: a `u128` of 8-bit digits.
const MAX_DIGITS: usize = 16;

/// An unsigned integer sorted by its value.
pub trait Key: Copy + Ord + Send + Sync + 'static {
    const BITS: u32;
    const ZERO: Self;
    fn and(self, other: Self) -> Self;
    fn or(self, other: Self) -> Self;
    fn xor(self, other: Self) -> Self;
    /// `(self >> shift) & mask`, for `shift < Self::BITS`.
    fn digit(self, shift: u32, mask: usize) -> usize;
}

/// Copy the low word, zero-extending keys narrower than a pointer.
#[inline(always)]
fn low_word<const N: usize>(bytes: [u8; N]) -> usize {
    let mut word = [0; size_of::<usize>()];
    for (dst, src) in word.iter_mut().zip(bytes) {
        *dst = src;
    }
    usize::from_le_bytes(word)
}

impl Key for u8 {
    const BITS: u32 = u8::BITS;
    const ZERO: Self = 0;

    #[inline(always)]
    fn and(self, other: Self) -> Self {
        self & other
    }
    #[inline(always)]
    fn or(self, other: Self) -> Self {
        self | other
    }
    #[inline(always)]
    fn xor(self, other: Self) -> Self {
        self ^ other
    }
    #[inline(always)]
    fn digit(self, shift: u32, mask: usize) -> usize {
        low_word(self.checked_shr(shift).unwrap_or(0).to_le_bytes()) & mask
    }
}

impl Key for u16 {
    const BITS: u32 = u16::BITS;
    const ZERO: Self = 0;

    #[inline(always)]
    fn and(self, other: Self) -> Self {
        self & other
    }
    #[inline(always)]
    fn or(self, other: Self) -> Self {
        self | other
    }
    #[inline(always)]
    fn xor(self, other: Self) -> Self {
        self ^ other
    }
    #[inline(always)]
    fn digit(self, shift: u32, mask: usize) -> usize {
        low_word(self.checked_shr(shift).unwrap_or(0).to_le_bytes()) & mask
    }
}

impl Key for u32 {
    const BITS: u32 = u32::BITS;
    const ZERO: Self = 0;

    #[inline(always)]
    fn and(self, other: Self) -> Self {
        self & other
    }
    #[inline(always)]
    fn or(self, other: Self) -> Self {
        self | other
    }
    #[inline(always)]
    fn xor(self, other: Self) -> Self {
        self ^ other
    }
    #[inline(always)]
    fn digit(self, shift: u32, mask: usize) -> usize {
        low_word(self.checked_shr(shift).unwrap_or(0).to_le_bytes()) & mask
    }
}

impl Key for u64 {
    const BITS: u32 = u64::BITS;
    const ZERO: Self = 0;

    #[inline(always)]
    fn and(self, other: Self) -> Self {
        self & other
    }
    #[inline(always)]
    fn or(self, other: Self) -> Self {
        self | other
    }
    #[inline(always)]
    fn xor(self, other: Self) -> Self {
        self ^ other
    }
    #[inline(always)]
    fn digit(self, shift: u32, mask: usize) -> usize {
        low_word(self.checked_shr(shift).unwrap_or(0).to_le_bytes()) & mask
    }
}

impl Key for u128 {
    const BITS: u32 = u128::BITS;
    const ZERO: Self = 0;

    #[inline(always)]
    fn and(self, other: Self) -> Self {
        self & other
    }
    #[inline(always)]
    fn or(self, other: Self) -> Self {
        self | other
    }
    #[inline(always)]
    fn xor(self, other: Self) -> Self {
        self ^ other
    }
    #[inline(always)]
    fn digit(self, shift: u32, mask: usize) -> usize {
        low_word(self.checked_shr(shift).unwrap_or(0).to_le_bytes()) & mask
    }
}

impl Key for usize {
    const BITS: u32 = usize::BITS;
    const ZERO: Self = 0;

    #[inline(always)]
    fn and(self, other: Self) -> Self {
        self & other
    }
    #[inline(always)]
    fn or(self, other: Self) -> Self {
        self | other
    }
    #[inline(always)]
    fn xor(self, other: Self) -> Self {
        self ^ other
    }
    #[inline(always)]
    fn digit(self, shift: u32, mask: usize) -> usize {
        low_word(self.checked_shr(shift).unwrap_or(0).to_le_bytes()) & mask
    }
}

/// An `i32` as a `u32` of the same order.
pub const fn signed_32(value: i32) -> u32 {
    u32::from_ne_bytes(value.to_ne_bytes()) ^ (1 << 31)
}

/// An `i64` as a `u64` of the same order.
pub const fn signed_64(value: i64) -> u64 {
    u64::from_ne_bytes(value.to_ne_bytes()) ^ (1 << 63)
}

/// `(high, low)` as one `u64` of the same order as the pair.
pub const fn pack_32(high: u32, low: u32) -> u64 {
    let [a, b, c, d] = high.to_be_bytes();
    let [e, f, g, h] = low.to_be_bytes();
    u64::from_be_bytes([a, b, c, d, e, f, g, h])
}

/// `(high, low)` as one `u128` of the same order as the pair.
pub const fn pack_64(high: u64, low: u64) -> u128 {
    let [a, b, c, d, e, f, g, h] = high.to_be_bytes();
    let [i, j, k, l, m, n, o, p] = low.to_be_bytes();
    u128::from_be_bytes([a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p])
}

/// Threads a parallel sort runs its jobs on.
///
/// # Safety
///
/// [`Workers::run`] must invoke only indices in `0..jobs`, at most once each, and all of
/// them on normal return. It may catch job panics. It must publish the caller's preceding
/// writes to each job and join all started jobs (including their writes) before returning
/// or unwinding. The caller may immediately read or free the buffers the jobs used.
pub unsafe trait Workers: Sync {
    /// How many jobs run at once.
    fn threads(&self) -> usize;
    // A pool hands each job to its threads type-erased, so a generic `job` would only be erased
    // there, after a copy of the pool's `run` per closure.
    // dyn: one call per job, a chunk of at least `MIN_CHUNK` items.
    fn run(&self, jobs: usize, job: &(dyn Fn(usize) + Sync));
}

/// The calling thread alone, each job in turn.
pub struct Serial;

// SAFETY: each job runs once, in turn, before `run` returns; a panic leaves at once, with no
// job running.
unsafe impl Workers for Serial {
    fn threads(&self) -> usize {
        1
    }

    // dyn: the trait's signature, see `Workers::run`.
    fn run(&self, jobs: usize, job: &(dyn Fn(usize) + Sync)) {
        (0..jobs).for_each(job);
    }
}

/// Gives `with` the workers of the pool the calling thread works for, and says whether there
/// was one (it does not call `with` when not).
///
/// Deprecated with [`set_ambient`].
// dyn: this crate is below the pool's and can't name it; asked once per sort from `PARALLEL` items.
pub type Ambient = fn(with: &mut dyn FnMut(&dyn Workers)) -> bool;

/// The hook [`set_ambient`] installs: process state (rule 75), kept only for the deprecated
/// ambient sorts, and gone with their last caller.
static HOOK: OnceLock<Ambient> = OnceLock::new();

/// Installs the hook a sort from [`PARALLEL`] elements asks for its thread's workers. The first
/// hook installed stays.
///
/// Deprecated: a process-wide hook (rule 75); the caller names its workers with [`on`] (or
/// [`Radix::SERIAL`]). Goes with its last caller, blaze-graph's pool.rs:982, once the ambient
/// sorts' callers name their workers.
pub fn set_ambient(hook: Ambient) {
    // Installation is idempotent. Keep the first hook on later calls.
    let _installed = HOOK.get_or_init(|| hook);
}

/// Sorts with the given workers, or the calling thread's ([`Radix::AMBIENT`]).
#[derive(Clone, Copy)]
pub struct Radix<'a> {
    // dyn: as `Ambient`'s, which gives the same; used once per sort from `PARALLEL` items.
    workers: Option<&'a dyn Workers>,
}

impl Radix<'static> {
    /// Sorts with the workers of the pool the calling thread works for, if it does.
    ///
    /// Deprecated: asks the process-wide hook (rule 75); use [`on`] with the caller's workers or
    /// [`Radix::SERIAL`]. Goes with the free sorts below, its callers.
    pub const AMBIENT: Radix<'static> = Radix { workers: None };

    /// Sorts on the calling thread alone ([`Serial`]), at any size.
    pub const SERIAL: Radix<'static> = Radix { workers: Some(&Serial) };
}

/// Sorts on `workers` from [`PARALLEL`] elements.
// dyn: see `Radix::workers`.
pub fn on(workers: &dyn Workers) -> Radix<'_> {
    Radix { workers: Some(workers) }
}

/// Sorts `keys` ascending.
///
/// Deprecated, as each free sort here is: sorts with [`Radix::AMBIENT`]'s hook; use
/// `radix::on(workers).sort(..)` or `Radix::SERIAL.sort(..)`. The free sorts go with their last
/// callers (blaze-v2-proof, blaze-core's uring, blaze-manifest,
/// syntax-tree, blaze-ids, blaze-graph, syntax; listed in wave-1124-sansio, W1 group a's report).
pub fn sort<K: Key>(keys: &mut [K]) -> Result<(), RadixError> {
    Radix::AMBIENT.sort(keys)
}

/// Sorts `pairs` by key, stably: pairs of one key keep their order. Deprecated as [`sort`] is.
pub fn sort_pairs<K: Key>(pairs: &mut [(K, u32)]) -> Result<(), RadixError> {
    Radix::AMBIENT.sort_pairs(pairs)
}

/// Sorts `items` by `key` stably, calling `key` once per item (as `slice::sort_by_cached_key`).
/// Deprecated as [`sort`] is.
pub fn sort_by_key<T, K: Key>(items: &mut [T], key: impl FnMut(&T) -> K) {
    if let Err(error) = Radix::AMBIENT.sort_by_key(items, key) {
        panic!("ambient radix sort failed: {error:?}");
    }
}

/// Sorts `items` by `key` stably, calling `key` once per item and pass: for small `Copy` items
/// whose key is a field or a cheap packing of fields. Deprecated as [`sort`] is.
pub fn sort_copy_by_key<T: Copy + Send + Sync, K: Key>(
    items: &mut [T],
    key: impl Fn(&T) -> K + Sync,
) {
    if let Err(error) = Radix::AMBIENT.sort_copy_by_key(items, key) {
        panic!("ambient radix sort failed: {error:?}");
    }
}

/// [`sort_copy_by_key`] in the caller's `scratch`, whose contents after are unspecified: below
/// [`PARALLEL`] items (or with no workers) and 2^32 items, a sort whose `scratch` has the
/// capacity for `items` allocates nothing, its counters being on the stack. Deprecated as
/// [`sort`] is.
pub fn sort_copy_by_key_in<T: Copy + Send + Sync, K: Key>(
    items: &mut [T],
    key: impl Fn(&T) -> K + Sync,
    scratch: &mut Vec<T>,
) {
    if let Err(error) = Radix::AMBIENT.sort_copy_by_key_in(items, key, scratch) {
        panic!("ambient radix sort failed: {error:?}");
    }
}

impl Radix<'_> {
    pub fn sort<K: Key>(self, keys: &mut [K]) -> Result<(), RadixError> {
        self.run(keys, &|it: &K| *it, &mut Vec::new())
    }

    pub fn sort_pairs<K: Key>(self, pairs: &mut [(K, u32)]) -> Result<(), RadixError> {
        self.run(pairs, &|it: &(K, u32)| it.0, &mut Vec::new())
    }

    /// Cache exactly one key per item.
    pub fn sort_by_key<T, K: Key>(
        self,
        items: &mut [T],
        mut key: impl FnMut(&T) -> K,
    ) -> Result<(), RadixError> {
        let n = items.len();
        if n < 2 || core::mem::size_of::<T>() == 0 {
            for item in items.iter() {
                let _ = key(item);
            }
            return Ok(());
        }
        if n <= SMALL && core::mem::size_of::<(K, u32)>() <= 32 {
            return small_cached(items, key);
        }
        if u32::try_from(n - 1).is_ok() {
            self.cached::<_, _, u32>(items, key)
        } else {
            self.cached::<_, _, usize>(items, key)
        }
    }

    fn cached<T, K: Key, I: Count + Send + Sync>(
        self,
        items: &mut [T],
        mut key: impl FnMut(&T) -> K,
    ) -> Result<(), RadixError> {
        // Pairs may be wider than the input. Validate their entire allocation
        // before calling a stateful key, which cannot be replayed on failure.
        let mut pairs = Vec::<(K, I)>::new();
        pairs.try_reserve_exact(items.len()).map_err(RadixError::Reserve)?;
        for (at, item) in items.iter().enumerate() {
            pairs.push((key(item), I::of(at)?));
        }
        self.run(&mut pairs, &|it: &(K, I)| it.0, &mut Vec::new())?;
        permute(items, &mut pairs)
    }

    pub fn sort_copy_by_key<T: Copy + Send + Sync, K: Key>(
        self,
        items: &mut [T],
        key: impl Fn(&T) -> K + Sync,
    ) -> Result<(), RadixError> {
        self.run(items, &key, &mut Vec::new())
    }

    /// [`Radix::sort_copy_by_key`] in the caller's `scratch`, as [`sort_copy_by_key_in`].
    pub fn sort_copy_by_key_in<T: Copy + Send + Sync, K: Key>(
        self,
        items: &mut [T],
        key: impl Fn(&T) -> K + Sync,
        scratch: &mut Vec<T>,
    ) -> Result<(), RadixError> {
        self.run(items, &key, scratch)
    }

    fn run<E: Copy + Send + Sync, K: Key>(
        self,
        items: &mut [E],
        key: &(impl Fn(&E) -> K + Sync),
        scratch: &mut Vec<E>,
    ) -> Result<(), RadixError> {
        let n = items.len();
        if core::mem::size_of::<E>() == 0 {
            return Ok(());
        }
        if n <= SMALL {
            return insertion(items, key);
        }
        // Custom keys can exceed the fixed plan. Stable byte sorts compose
        // least significant first, reusing the same scratch and workers.
        if K::BITS > u128::BITS {
            let Some(all) = survey(items, key) else { return Ok(()) };
            if all.sorted {
                return Ok(());
            }
            let diff = all.and.xor(all.or);
            let mut shift = 0;
            while shift < K::BITS {
                if diff.digit(shift, 255) != 0 {
                    self.run_plan(items, &|item| key(item).digit(shift, 255), scratch)?;
                }
                shift = next_shift(shift, 8);
            }
            return Ok(());
        }
        self.run_plan(items, key, scratch)
    }

    fn run_plan<E: Copy + Send + Sync, K: Key>(
        self,
        items: &mut [E],
        key: &(impl Fn(&E) -> K + Sync),
        scratch: &mut Vec<E>,
    ) -> Result<(), RadixError> {
        if items.len() >= PARALLEL {
            let mut outcome = None;
            // dyn: see `Radix::workers`.
            let mut go = |workers: &dyn Workers| {
                if workers.threads() > 1 && outcome.is_none() {
                    outcome = Some(parallel(items, key, workers, &mut *scratch));
                }
            };
            match self.workers {
                Some(workers) => go(workers),
                None => {
                    if let Some(hook) = HOOK.get() {
                        let _has_pool = hook(&mut go);
                    }
                }
            }
            if let Some(result) = outcome {
                return result;
            }
        }
        serial(items, key, scratch)
    }
}

// Keep the array out of the caller's frame. Only tuples up to 32 bytes use this path.
#[inline(never)]
fn small_cached<T, K: Key>(
    items: &mut [T],
    mut key: impl FnMut(&T) -> K,
) -> Result<(), RadixError> {
    let mut small = [(K::ZERO, 0u32); SMALL];
    // sort_by_key checks items.len() <= SMALL before selecting this path.
    let small = small.get_mut(..items.len()).ok_or(RadixError::IncompleteCount)?;
    for (at, (slot, item)) in small.iter_mut().zip(items.iter()).enumerate() {
        *slot = (key(item), u32::of(at)?);
    }
    insertion(small, &|it: &(K, u32)| it.0)?;
    permute(items, small)
}

/// Stable: an item moves left only past greater keys. Each place is found before anything
/// moves, so a panicking key leaves a permutation.
fn insertion<E, K: Key>(
    items: &mut [E],
    mut key: impl FnMut(&E) -> K,
) -> Result<(), RadixError> {
    for at in 1..items.len() {
        let prefix = items.get_mut(..=at).ok_or(RadixError::IncompleteCount)?;
        let (last, earlier) = prefix.split_last().ok_or(RadixError::IncompleteCount)?;
        let mine = key(last);
        let to = earlier.iter().rposition(|item| key(item) <= mine).map_or(0, |i| i + 1);
        if to < at {
            prefix.get_mut(to..).ok_or(RadixError::IncompleteScatter)?.rotate_right(1);
        }
    }
    Ok(())
}

/// Puts the item at `order[at].1` at `at`, for each `at`, by following each cycle of the
/// permutation once; `order`'s indices are spent as it goes (each set to its own place).
fn permute<T, K, I: Count>(
    items: &mut [T],
    order: &mut [(K, I)],
) -> Result<(), RadixError> {
    for start in 0..items.len() {
        let mut at = start;
        loop {
            // Both cached paths enumerate items once. The sort only permutes
            // those indices, and every replacement is another in-range index.
            let (_, index) = order.get_mut(at).ok_or(RadixError::IncompleteScatter)?;
            let from = index.get();
            *index = I::of(at)?;
            if from == start {
                break;
            }
            items.swap(at, from);
            at = from;
        }
    }
    Ok(())
}

/// What one read of some keys says: the bits they all have and any has, their first and last,
/// and whether they are in order.
#[derive(Clone, Copy)]
struct Survey<K> {
    and: K,
    or: K,
    first: K,
    last: K,
    sorted: bool,
}

fn survey<E, K: Key>(items: &[E], key: &impl Fn(&E) -> K) -> Option<Survey<K>> {
    let (head, rest) = items.split_first()?;
    let first = key(head);
    let mut it = Survey { and: first, or: first, first, last: first, sorted: true };
    for item in rest {
        let mine = key(item);
        it.and = it.and.and(mine);
        it.or = it.or.or(mine);
        it.sorted &= it.last <= mine;
        it.last = mine;
    }
    Some(it)
}

/// The survey of `a`'s keys followed by `b`'s.
fn merge<K: Key>(a: Option<Survey<K>>, b: Option<Survey<K>>) -> Option<Survey<K>> {
    match (a, b) {
        (Some(a), Some(b)) => Some(Survey {
            and: a.and.and(b.and),
            or: a.or.or(b.or),
            first: a.first,
            last: b.last,
            sorted: a.sorted && b.sorted && a.last <= b.first,
        }),
        (a, None) => a,
        (None, b) => b,
    }
}

/// The digits a sort takes, lowest first.
#[derive(Debug, PartialEq, Eq)]
struct Plan {
    shifts: [u32; MAX_DIGITS],
    len: usize,
    mask: usize,
}

impl Plan {
    // A safe, external Key implementation can return bits outside the requested mask.
    #[inline]
    fn bucket<K: Key>(&self, key: K, shift: u32) -> usize {
        key.digit(shift, self.mask) & self.mask
    }

    fn shifts(&self) -> impl Iterator<Item = &u32> {
        self.shifts.iter().take(self.len)
    }

    fn buckets(&self) -> usize {
        self.mask + 1
    }
}

/// A user-defined Key may declare up to u32::MAX bits. At the last
/// partial digit, stop at that limit instead of wrapping to a low bit.
fn next_shift(shift: u32, bits: u32) -> u32 {
    shift.saturating_add(bits)
}

/// The digits of `n` keys whose differing bits are `diff`: those where some keys differ. 11-bit
/// digits only where their counters, a row per pass and one of ends, fit in `counters`.
fn plan<K: Key>(diff: K, n: usize, counters: usize) -> Plan {
    let digits = |bits: u32| {
        let mask = (1usize << bits) - 1;
        let mut plan = Plan { shifts: [0; MAX_DIGITS], len: 0, mask };
        // run() splits wider keys first. At most 128 bits in groups
        // of at least eight require no more than MAX_DIGITS slots.
        let varying = core::iter::successors(Some(0u32), |&shift| shift.checked_add(bits))
            .take_while(|&shift| shift < K::BITS)
            .filter(|&shift| diff.digit(shift, mask) != 0);
        for (slot, shift) in plan.shifts.iter_mut().zip(varying) {
            *slot = shift;
            plan.len += 1;
        }
        plan
    };
    let narrow = digits(8);
    if n >= WIDE {
        let wide = digits(11);
        if wide.len < narrow.len && (wide.len + 1) * wide.buckets() <= counters {
            return wide;
        }
    }
    narrow
}

/// The counters a serial sort keeps on the stack (56 KiB): every 8-bit plan, and 11-bit plans
/// of up to 6 passes (a `u64` key) with their ends.
const STACK_COUNTERS: usize = 7 << 11;

/// A pass's counter: `u32` on the stack, `usize` past 2^32 items.
trait Count: Copy {
    fn of(n: usize) -> Result<Self, RadixError>;
    fn get(self) -> usize;
}

impl Count for u32 {
    #[inline(always)]
    fn of(n: usize) -> Result<u32, RadixError> {
        let Ok(count) = u32::try_from(n) else {
            return Err(RadixError::IncompleteCount);
        };
        Ok(count)
    }
    #[inline(always)]
    fn get(self) -> usize {
        low_word(self.to_le_bytes())
    }
}

impl Count for usize {
    #[inline(always)]
    fn of(n: usize) -> Result<usize, RadixError> {
        Ok(n)
    }
    #[inline(always)]
    fn get(self) -> usize {
        self
    }
}

fn counters(len: usize) -> Result<Vec<usize>, RadixError> {
    let mut counts = Vec::new();
    counts.try_reserve_exact(len).map_err(RadixError::Reserve)?;
    counts.resize(len, 0);
    Ok(counts)
}

fn serial<E: Copy, K: Key>(
    items: &mut [E],
    key: &impl Fn(&E) -> K,
    scratch: &mut Vec<E>,
) -> Result<(), RadixError> {
    let n = items.len();
    let Some(all) = survey(items, key) else { return Ok(()) };
    if all.sorted {
        return Ok(());
    }
    let diff = all.and.xor(all.or);
    if u32::try_from(n).is_err() {
        let plan = plan(diff, n, usize::MAX);
        if plan.len == 0 {
            return Ok(());
        }
        // alloc: past 2^32 items a `u32` counter overflows; this is one allocation per sort of
        // that size, beside its 2^32-item scratch.
        let mut counters = counters((plan.len + 1) * plan.buckets())?;
        return passes(items, key, &plan, &mut counters, scratch);
    }
    let plan = plan(diff, n, STACK_COUNTERS);
    if plan.len == 0 {
        return Ok(());
    }
    let used = (plan.len + 1) * plan.buckets();
    // Keep short, narrow sorts from having to clear the full wide counter array.
    if used <= 5 * 256 {
        passes(items, key, &plan, &mut [0u32; 5 * 256], scratch)
    } else {
        passes(items, key, &plan, &mut [0u32; STACK_COUNTERS], scratch)
    }
}

/// The passes of a serial sort: `counters` is `plan.len` rows of `plan.buckets()` zeros, then
/// one row of ends; `scratch` is filled with a copy of `items`, which it holds some permutation
/// of after.
fn passes<E: Copy, K: Key, C: Count>(
    items: &mut [E],
    key: &impl Fn(&E) -> K,
    plan: &Plan,
    counters: &mut [C],
    scratch: &mut Vec<E>,
) -> Result<(), RadixError> {
    let buckets = plan.buckets();
    // plan() admits only plans that fit, including one row of ends.
    let (counts, ends) = counters.split_at_mut(plan.len * buckets);
    // Every pass's counts at once: the keys, and so their digits' counts, are the same in
    // every pass.
    for item in items.iter() {
        let mine = key(item);
        for (row, &shift) in counts.chunks_exact_mut(buckets).zip(plan.shifts()) {
            // The masked digit is below buckets, the exact row width.
            let at = row.get_mut(plan.bucket(mine, shift)).ok_or(RadixError::IncompleteCount)?;
            *at = C::of(at.get() + 1)?;
        }
    }
    scratch.clear();
    scratch.try_reserve_exact(items.len()).map_err(RadixError::Reserve)?;
    scratch.extend_from_slice(items);
    let (mut src, mut dst) = (&mut *items, scratch.as_mut_slice());
    for (pass, (starts, &shift)) in counts.chunks_exact_mut(buckets).zip(plan.shifts()).enumerate()
    {
        let mut sum = 0;
        for (start, end) in starts.iter_mut().zip(ends.iter_mut()) {
            let count = start.get();
            *start = C::of(sum)?;
            sum += count;
            *end = C::of(sum)?;
        }
        let scattered = catch_unwind(AssertUnwindSafe(|| {
            for item in src.iter() {
                let digit = plan.bucket(key(item), shift);
                // Both rows hold at least buckets entries. Their prefix sums
                // end at src.len() == dst.len(), even for inconsistent keys.
                let start = starts.get_mut(digit).ok_or(RadixError::IncompleteScatter)?;
                let end = ends.get(digit).ok_or(RadixError::IncompleteScatter)?;
                let at = start.get();
                if at >= end.get() {
                    return Err(RadixError::IncompleteScatter);
                }
                *dst.get_mut(at).ok_or(RadixError::IncompleteScatter)? = *item;
                *start = C::of(at + 1)?;
            }
            Ok(())
        }));
        if !matches!(scattered, Ok(Ok(()))) {
            if pass % 2 == 1 {
                dst.copy_from_slice(src);
            }
            return match scattered {
                Err(panic) => resume_unwind(panic),
                Ok(result) => result,
            };
        }
        core::mem::swap(&mut src, &mut dst);
    }
    if plan.len % 2 == 1 {
        items.copy_from_slice(scratch);
    }
    Ok(())
}

/// A buffer jobs write disjoint parts of at once.
struct Parts<T> {
    at: *mut T,
    len: usize,
}

// SAFETY: safe methods only form raw pointers. Dereferences require exclusive
// access to disjoint elements, and `Send` permits transferring those elements.
unsafe impl<T: Copy + Send> Sync for Parts<T> {}

impl<T: Copy> Parts<T> {
    fn new(of: &mut [T]) -> Parts<T> {
        Parts { len: of.len(), at: of.as_mut_ptr() }
    }

    fn part(&self, range: Range<usize>) -> Option<*mut [T]> {
        if range.end > self.len {
            return None;
        }
        let len = range.end.checked_sub(range.start)?;
        let start = self.at.wrapping_add(range.start);
        Some(core::ptr::slice_from_raw_parts_mut(start, len))
    }

    /// # Safety
    ///
    /// The original buffer must still be live and exclusively writable through
    /// this pointer at index `at`, with no concurrent access to that element.
    unsafe fn write(&self, at: usize, value: T) -> bool {
        if at >= self.len {
            return false;
        }
        let slot = self.at.wrapping_add(at);
        // SAFETY: the checked index selects a live, aligned slot (also for ZSTs)
        // exclusively owned by this job per the caller. Copy values need no drop.
        unsafe { slot.write(value) };
        true
    }
}

fn chunk_range(n: usize, chunk: usize, job: usize) -> Range<usize> {
    // A ZST slice may have usize::MAX elements. Rounding the chunk size up
    // can put the last boundary past even that.
    let start = job.saturating_mul(chunk).min(n);
    start..start.saturating_add(chunk).min(n)
}

fn parallel<E: Copy + Send + Sync, K: Key>(
    items: &mut [E],
    key: &(impl Fn(&E) -> K + Sync),
    // dyn: see `Radix::workers`; `run` once per pass.
    workers: &dyn Workers,
    scratch: &mut Vec<E>,
) -> Result<(), RadixError> {
    let n = items.len();
    let jobs = workers.threads().min(n / MIN_CHUNK).clamp(1, MAX_JOBS);
    let chunk = n / jobs + usize::from(n % jobs != 0);
    let range = move |job: usize| chunk_range(n, chunk, job);

    let mut surveys: Vec<OnceLock<Survey<K>>> = Vec::new();
    surveys.try_reserve_exact(jobs).map_err(RadixError::Reserve)?;
    surveys.resize_with(jobs, || OnceLock::<Survey<K>>::new());
    // Workers guarantees job < jobs, and chunk_range clamps both ends to n.
    workers.run(jobs, &|job| {
        if let (Some(chunk), Some(slot)) = (items.get(range(job)), surveys.get(job)) {
            if let Some(it) = survey(chunk, key) {
                let _survey = slot.get_or_init(|| it);
            }
        }
    });
    // Each chunk is nonempty: rounding up costs fewer than MAX_JOBS
    // elements of the last chunk, which has at least MIN_CHUNK before rounding.
    if surveys.iter().any(|it| it.get().is_none()) {
        return Err(RadixError::IncompleteSurvey);
    }
    let Some(all) = surveys.into_iter().map(|slot| slot.get().copied()).fold(None, merge) else {
        return Err(RadixError::IncompleteSurvey);
    };
    if all.sorted {
        return Ok(());
    }
    let plan = plan(all.and.xor(all.or), n, usize::MAX);
    if plan.len == 0 {
        return Ok(());
    }
    let buckets = plan.buckets();
    let mut starts = counters(jobs * buckets)?;
    let mut ends = counters(jobs * buckets)?;
    scratch.clear();
    scratch.try_reserve_exact(n).map_err(RadixError::Reserve)?;
    for (pass, &shift) in plan.shifts().enumerate() {
        let (src, to) = if pass % 2 == 0 {
            (&*items, scratch.as_mut_ptr())
        } else {
            (scratch.as_slice(), items.as_mut_ptr())
        };
        let to = Parts { at: to, len: n };
        {
            let counts = Parts::new(&mut starts);
            workers.run(jobs, &|job| {
                let Some(row) = counts.part(job * buckets..(job + 1) * buckets) else {
                    return;
                };
                // SAFETY: row `job` of `starts` is this job's alone and initialized, and
                // `starts` outlives the run.
                let row = unsafe { &mut *row };
                row.fill(0);
                // An early return leaves the joined count short of n.
                let Some(chunk) = src.get(range(job)) else { return };
                for item in chunk {
                    let Some(count) = row.get_mut(plan.bucket(key(item), shift)) else {
                        return;
                    };
                    *count += 1;
                }
            });
        }
        // Bucket by bucket, chunk by chunk: each chunk's items of a digit go after the earlier
        // chunks', so the pass is stable.
        let mut sum = 0;
        for bucket in 0..buckets {
            for (start, end) in starts.iter_mut().skip(bucket).step_by(buckets)
                .zip(ends.iter_mut().skip(bucket).step_by(buckets))
            {
                let count = *start;
                *start = sum;
                sum += count;
                *end = sum;
            }
        }
        // A pool can join a panicked job without resuming its panic. Require
        // both complete counts and complete writes before publishing scratch.
        if sum != n {
            return Err(RadixError::IncompleteCount);
        }
        let scattered = catch_unwind(AssertUnwindSafe(|| {
            {
                let rows = Parts::new(&mut starts);
                workers.run(jobs, &|job| {
                    let row = job * buckets..(job + 1) * buckets;
                    let Some(starts) = rows.part(row.clone()) else { return };
                    let Some(ends) = ends.get(row) else { return };
                    let Some(chunk) = src.get(range(job)) else { return };
                    // SAFETY: the prefix sum initialized this row. Each job owns
                    // its row exclusively until the pool joins, before starts is reused.
                    let starts = unsafe { &mut *starts };
                    for item in chunk {
                        let digit = plan.bucket(key(item), shift);
                        let Some(start) = starts.get_mut(digit) else { return };
                        let Some(&end) = ends.get(digit) else { return };
                        let at = *start;
                        if at >= end {
                            return;
                        }
                        // SAFETY: `at` is in `starts[digit]..ends[digit]` as the prefix sum set
                        // them, a range of this job's alone (the sums give each job and bucket its
                        // own) within `0..n`, the length of `to`'s buffer, which outlives the run
                        // and which nothing reads this pass.
                        if !unsafe { to.write(at, *item) } {
                            return;
                        }
                        *start = at + 1;
                    }
                });
            }
        }));
        if scattered.is_err() || starts != ends {
            // Every job has stopped (`run`'s promise); an odd pass was writing `items`, which
            // gets back the permutation `scratch` holds.
            if pass % 2 == 1 {
                items.copy_from_slice(scratch);
            }
            if let Err(panic) = scattered {
                resume_unwind(panic);
            }
            return Err(RadixError::IncompleteScatter);
        }
        if pass == 0 {
            // SAFETY: the first pass wrote every element of `scratch`'s first `n` (it was
            // cleared and has room for `n`):
            // each job wrote each item of its chunk once, at a distinct place of its own
            // ranges. The checked sum covers `0..n` and each cursor reached its end.
            unsafe { scratch.set_len(n) };
        }
    }
    if plan.len % 2 == 1 {
        let (out, src) = (Parts::new(items), scratch.as_slice());
        // Workers::run joins every job before the flag is read.
        let invalid = AtomicBool::new(false);
        let copied = catch_unwind(AssertUnwindSafe(|| {
            workers.run(jobs, &|job| {
                let range = range(job);
                let (Some(dst), Some(chunk)) = (out.part(range.clone()), src.get(range)) else {
                    invalid.store(true, Ordering::Relaxed);
                    return;
                };
                // SAFETY: these chunks partition initialized `items`. Each job
                // gets its own chunk once, with no other access until join.
                unsafe { &mut *dst }.copy_from_slice(chunk);
            });
        }));
        if let Err(panic) = copied {
            // A pool may fail after copying only some chunks. All jobs have
            // stopped, so restore the complete permutation before unwinding.
            items.copy_from_slice(src);
            resume_unwind(panic);
        }
        if invalid.load(Ordering::Relaxed) {
            items.copy_from_slice(src);
            return Err(RadixError::IncompleteScatter);
        }
    }
    Ok(())
}
