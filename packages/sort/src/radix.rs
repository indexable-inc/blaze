//! The radix kernels: a key's image as a machine word ([`Word`]), the one pass that finds
//! input already in order ([`run`]), the one that finds the digits on which keys differ
//! ([`varying`]), the stable least-significant-digit sort into scratch ([`lsd`]) and the
//! in-place most-significant-digit sort ([`msd`]), with their forms for keys wider than 16
//! bytes, read a byte at a time ([`lsd_bytes`]).
//!
//! Digits are 8 bits. A key moves whole (`E: Copy`); its image is computed from it again in
//! each pass, which for every key here is a few register instructions.

#![blaze::sans_io]

use core::ops::{BitAnd, BitOr, BitXor};
use core::ptr;

use blaze_own::Int;

use crate::key::RadixKey;
use crate::plant::{self, Plant};

/// An unsigned machine word a key's image fits in: `u32`, `u64` or `u128`, chosen by the
/// key's width so a `u32` key is sorted in 32-bit registers.
pub(crate) trait Word:
    RadixKey + Ord + BitAnd<Output = Self> + BitOr<Output = Self> + BitXor<Output = Self>
{
    const ZERO: Self;
    const ONES: Self;
    /// The low bits of `image`, which hold all of it for a key of at most `BYTES` bytes.
    fn of(image: u128) -> Self;
}

impl Word for u32 {
    const ZERO: Self = 0;
    const ONES: Self = Self::MAX;

    #[inline(always)]
    fn of(image: u128) -> Self {
        image.truncate_to::<u32>()
    }
}

impl Word for u64 {
    const ZERO: Self = 0;
    const ONES: Self = Self::MAX;

    #[inline(always)]
    fn of(image: u128) -> Self {
        image.truncate_to::<u64>()
    }
}

impl Word for u128 {
    const ZERO: Self = 0;
    const ONES: Self = Self::MAX;

    #[inline(always)]
    fn of(image: u128) -> Self {
        image
    }
}

/// A key's image in the word `W`.
#[inline(always)]
pub(crate) fn image<T: RadixKey, W: Word>(key: &T) -> W {
    W::of(key.image())
}

/// The digit positions on which some two keys differ, least significant first.
#[derive(Clone, Copy)]
pub(crate) struct Digits {
    at: [u8; 16],
    len: usize,
}

impl Digits {
    pub(crate) fn as_slice(&self) -> &[u8] {
        // varying appends at most once per byte of a word (at most 16).
        self.at.split_at(self.len).0
    }
}

/// The digits on which some two of `v`'s keys differ: the bits set in some key and clear in
/// another are the OR of all keys XOR their AND, read in one pass the compiler vectorizes.
/// A digit every key shares moves nothing, so a sort skips it: ids below `2^20` in a `u64`
/// take three passes, not eight.
#[inline]
pub(crate) fn varying<E, W: Word>(v: &[E], key: impl Fn(&E) -> W) -> Digits {
    let (mut or, mut and) = (W::ZERO, W::ONES);
    for e in v {
        let k = key(e);
        or = or | k;
        and = and & k;
    }
    let differ = or ^ and;
    let mut digits = Digits { at: [0; 16], len: 0 };
    // The supported words have 4, 8 or 16 bytes. Before each append len <= at.
    let varying = (0u8..16).take(W::BYTES).filter(|&at| differ.byte(usize::from(at)) != 0);
    for (slot, at) in digits.at.iter_mut().zip(varying) {
        *slot = at;
        digits.len += 1;
    }
    if plant::on(Plant::SkipVaryingDigit) && digits.len > 0 {
        digits.at.copy_within(1..digits.len, 0);
        digits.len -= 1;
    }
    digits
}

/// Whether a slice is in order already, either way.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Run {
    /// Non-decreasing: sorted.
    Ascending,
    /// Non-increasing and not all equal: sorted once reversed. Equal keys are one value, so
    /// reversing a run of them changes nothing.
    Descending,
    Neither,
}

/// One pass over `v` (at least two keys) that stops at the first key out of order both ways:
/// on random input after a few keys.
#[inline]
pub(crate) fn run<E, W: Word>(v: &[E], key: impl Fn(&E) -> W) -> Run {
    let (mut up, mut down) = (true, true);
    let Some((first, rest)) = v.split_first() else { return Run::Ascending };
    let mut last = key(first);
    for e in rest {
        let k = key(e);
        up &= last <= k;
        down &= last >= k;
        if !(up | down) {
            return Run::Neither;
        }
        last = k;
    }
    if up { Run::Ascending } else { Run::Descending }
}

/// Insertion sort by `key`, for a few keys: stable, no allocation, moves by copy.
#[inline]
pub(crate) fn insertion<E: Copy, W: Word>(v: &mut [E], key: impl Fn(&E) -> W) {
    for i in 1..v.len() {
        let (before, rest) = v.split_at(i);
        let Some(x) = rest.first() else { break };
        let k = key(x);
        let shift = before.iter().rev().take_while(|item| key(*item) > k).count();
        // Finish every fallible image lookup before opening a gap.
        if shift > 0 {
            let (_, tail) = v.split_at_mut(i - shift);
            tail.split_at_mut(shift + 1).0.rotate_right(1);
        }
    }
}

/// Exclusive prefix sums of `counts`: where each digit's run starts.
#[inline(always)]
fn starts(counts: &[usize; 256]) -> [usize; 256] {
    let mut starts = [0usize; 256];
    let mut sum = 0;
    for (start, &count) in starts.iter_mut().zip(counts) {
        *start = sum;
        sum += count;
    }
    starts
}

/// Keep the last complete pass until the next pass finishes. If a key lookup
/// panics while overwriting the input, scratch still holds a full permutation.
struct Scatter<E: Copy> {
    home: *mut E,
    len: usize,
    src: *mut E,
    dst: *mut E,
}

impl<E: Copy> Scatter<E> {
    /// # Safety
    /// `scratch` is aligned and writable for `input.len()` elements, disjoint from `input`,
    /// and both buffers are exclusively available until the scatter is dropped.
    unsafe fn new(input: &mut [E], scratch: *mut E) -> Self {
        let len = input.len();
        let home = input.as_mut_ptr();
        Self { home, len, src: home, dst: scratch }
    }

    #[inline]
    fn source(&self) -> &[E] {
        // SAFETY: src starts as the input and changes only after a full pass
        // initialized all len slots. Only the disjoint dst is written while
        // this borrow lasts, and swapping the buffers requires it to end.
        unsafe { core::slice::from_raw_parts(self.src, self.len) }
    }
}

impl<E: Copy> Drop for Scatter<E> {
    fn drop(&mut self) {
        if self.src != self.home {
            // SAFETY: the pointers trade places only after every destination
            // slot is written. The source here is the disjoint scratch.
            unsafe { ptr::copy_nonoverlapping(self.src, self.home, self.len) };
        }
    }
}

/// Stable least-significant-digit radix sort of `v` by `key`, one scatter pass per digit of
/// `digits` (least significant first), between `v` and `scratch`; the result ends in `v`.
/// The count of each pass's digit is made during the pass before, so a sort of `k` digits
/// reads the keys `k + 1` times and writes them `k` times (`k + 1` when `k` is odd: the
/// result is copied back).
///
/// # Safety
///
/// `scratch` is non-null, aligned and exclusively available for `v.len()` values
/// of `E`, disjoint from `v` and `digits`. For each position `at`, the whole
/// computation `key(e).byte(at)` (including `RadixKey::byte`) must return the
/// same digit for a value and all its copies. Each run then receives exactly
/// as many keys as counted, keeping every write inside `scratch` or `v`.
pub(crate) unsafe fn lsd<E: Copy, W: Word>(
    v: &mut [E],
    scratch: *mut E,
    digits: &[u8],
    key: impl Fn(&E) -> W,
) {
    let Some(&first) = digits.first() else { return };
    if v.len() < 2 || size_of::<E>() == 0 {
        return;
    }
    let mut counts = [0usize; 256];
    for e in v.iter() {
        if let Some(count) = counts.get_mut(usize::from(key(e).byte(usize::from(first)))) {
            *count += 1;
        }
    }
    // SAFETY: the scratch contract above.
    let mut pass_buf = unsafe { Scatter::new(v, scratch) };
    for (pass, &at) in digits.iter().enumerate() {
        let dst = pass_buf.dst;
        let src = pass_buf.source();
        let at = usize::from(at);
        let mut next = starts(&counts);
        let mut following = [0usize; 256];
        match digits.get(pass + 1) {
            Some(&then) => {
                let then = usize::from(then);
                for &e in src {
                    let k = key(&e);
                    let Some(slot) = next.get_mut(usize::from(k.byte(at))) else { return };
                    // SAFETY: `next[d]` is below the end of digit `d`'s run, inside `dst`'s
                    // `n` slots: the run's length is the count of the keys with digit `d`,
                    // and `key` is pure (the function's contract).
                    unsafe { dst.wrapping_add(*slot).write(e) };
                    *slot += 1;
                    if let Some(count) = following.get_mut(usize::from(k.byte(then))) {
                        *count += 1;
                    }
                }
            }
            None => {
                for &e in src {
                    let Some(slot) = next.get_mut(usize::from(key(&e).byte(at))) else { return };
                    // SAFETY: the pure key gives the same digit as counted,
                    // so this slot is in d's run in the disjoint destination.
                    unsafe { dst.wrapping_add(*slot).write(e) };
                    *slot += 1;
                }
            }
        }
        counts = following;
        core::mem::swap(&mut pass_buf.src, &mut pass_buf.dst);
    }
}

/// [`lsd`] for keys wider than a word, read a byte at a time: each of the `bytes` digits is
/// counted in a pass of its own and skipped when every key shares it.
///
/// # Safety
///
/// `scratch` is non-null, aligned and exclusively available for `v.len()` values
/// of `E`, disjoint from `v`. For each position, `byte` returns the same digit
/// for a value and all its copies during counting and scattering.
pub(crate) unsafe fn lsd_bytes<E: Copy>(
    v: &mut [E],
    scratch: *mut E,
    bytes: usize,
    byte: impl Fn(&E, usize) -> u8,
) {
    let n = v.len();
    if n < 2 || size_of::<E>() == 0 {
        return;
    }
    // SAFETY: the scratch contract above.
    let mut pass_buf = unsafe { Scatter::new(v, scratch) };
    let mut skipped_one = false;
    for at in 0..bytes {
        let dst = pass_buf.dst;
        let src = pass_buf.source();
        let mut counts = [0usize; 256];
        for e in src {
            if let Some(count) = counts.get_mut(usize::from(byte(e, at))) {
                *count += 1;
            }
        }
        if counts.contains(&n) {
            continue;
        }
        if plant::on(Plant::SkipVaryingDigit) && !skipped_one {
            skipped_one = true;
            continue;
        }
        let mut next = starts(&counts);
        for e in src {
            let Some(slot) = next.get_mut(usize::from(byte(e, at))) else { return };
            // SAFETY: byte agrees with the count, so next[d] is in d's run.
            // The destination is disjoint from the entire source slice.
            unsafe { ptr::copy_nonoverlapping(e, dst.wrapping_add(*slot), 1) };
            *slot += 1;
        }
        core::mem::swap(&mut pass_buf.src, &mut pass_buf.dst);
    }
}

/// Buckets of the in-place sort at most this long are sorted by core's unstable sort on their
/// images. Measured (`examples/cost.rs`, `threshold`): see the crate's notes.
pub(crate) const MSD_SMALL: usize = 64;

/// One open level of the in-place sort: a range cut into its 256 buckets, and the next bucket
/// to descend into.
struct Frame {
    /// Where the range starts in the whole slice.
    start: usize,
    /// Where each bucket ends, relative to `start`.
    ends: [usize; 256],
    /// The next bucket to visit.
    next: usize,
    /// The index into the most-significant-first digits this range was cut by.
    level: usize,
}

impl Frame {
    const EMPTY: Frame = Frame { start: 0, ends: [0; 256], next: 256, level: 0 };
}

/// Cuts `v` by the first digit from `level` on (of `msb`, most significant first) on which
/// its keys differ: counts it, then moves each key to its bucket by cycles (American flag
/// sort). Returns that level and the buckets' ends, or `None` when the keys agree on every
/// digit left (all one value).
fn partition<T: Copy, W: Word>(
    v: &mut [T],
    msb: &[u8],
    mut level: usize,
    key: &impl Fn(&T) -> W,
) -> Option<(usize, [usize; 256])> {
    let n = v.len();
    loop {
        let at = usize::from(*msb.get(level)?);
        let mut counts = [0usize; 256];
        for e in v.iter() {
            *counts.get_mut(usize::from(key(e).byte(at)))? += 1;
        }
        if counts.contains(&n) {
            level += 1;
            continue;
        }
        let mut heads = starts(&counts);
        let mut ends = [0usize; 256];
        for (end, (&head, &count)) in ends.iter_mut().zip(heads.iter().zip(&counts)) {
            *end = head + count;
        }
        // Every digit is a byte. The prefix sums end at n, and a displaced
        // key for d means at least one slot remains in that digit's run.
        for (b, &end) in ends.iter().enumerate() {
            let mut head = *heads.get(b)?;
            while head < end {
                // Keep the displaced element in the slice across key calls,
                // including a panic partway through a cycle.
                let d = usize::from(key(v.get(head)?).byte(at));
                if d == b {
                    head += 1;
                } else {
                    let dest = heads.get_mut(d)?;
                    v.swap(head, *dest);
                    *dest += 1;
                }
            }
            *heads.get_mut(b)? = head;
        }
        return Some((level, ends));
    }
}

/// In-place most-significant-digit radix sort of `v` by `key`, over the digits `digits`
/// (least significant first, as [`varying`] gives them). Unstable: for a `RadixKey`, where
/// equal keys are one value, that is not observable. No allocation: an explicit stack of at
/// most `LEVELS` frames (2 KiB each) on the call's stack, `LEVELS` the word's bytes.
pub(crate) fn msd<T: Copy, W: Word, const LEVELS: usize>(
    v: &mut [T],
    digits: &[u8],
    key: impl Fn(&T) -> W,
) {
    let mut msb = [0u8; 16];
    let levels = digits.len();
    if levels == 0 {
        return;
    }
    assert!(levels <= msb.len() && levels <= LEVELS, "radix digits exceed MSD stack depth");
    for (to, &at) in msb.iter_mut().zip(digits.iter().rev()) {
        *to = at;
    }
    let msb = msb.split_at(levels).0;
    let mut stack = [const { Frame::EMPTY }; LEVELS];
    let mut depth = 0;
    if let Some((level, ends)) = partition(v, msb, 0, &key) {
        let Some(first) = stack.first_mut() else { return };
        *first = Frame { start: 0, ends, next: 0, level };
        depth = 1;
    }
    while depth > 0 {
        let Some(top) = stack.get_mut(depth - 1) else { break };
        if top.next == 256 {
            depth -= 1;
            continue;
        }
        // next starts at zero and is popped at 256. Partition ends are monotone
        // and bounded by the parent range, so both offsets lie inside v.
        let b = top.next;
        top.next += 1;
        let (past, rest) = top.ends.split_at(b);
        let lo = top.start + past.last().copied().unwrap_or(0);
        let Some(&end) = rest.first() else { break };
        let hi = top.start + end;
        let level = top.level + 1;
        if hi - lo < 2 || level == levels {
            continue;
        }
        let Some(bucket) = v.get_mut(lo..hi) else { break };
        if bucket.len() <= MSD_SMALL {
            bucket.sort_unstable_by_key(&key);
            continue;
        }
        // A child's level is above its parent's, so the frame at depth `d` has a level of at
        // least `d`, below `levels <= LEVELS`.
        if let Some((level, ends)) = partition(bucket, msb, level, &key) {
            let Some(child) = stack.get_mut(depth) else { break };
            *child = Frame { start: lo, ends, next: 0, level };
            depth += 1;
        }
    }
}
