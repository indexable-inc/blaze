//! Algebraic monoid reductions ([`Monoid`], [`reduce_tree`], [`reduce_seq`]), bounded `#![no_std]`
//! sans-IO persistent wavefront worklists ([`Worklist`], [`run_worklist`]), and a zero-allocation
//! fused online-softmax FlashAttention reference oracle ([`flash_attention_f32`] vs
//! [`naive_attention_f32`]).
//!
//! Strictly `#![no_std]`, zero heap allocations, and zero `unsafe`.

#![forbid(unsafe_code)]

use crate::math::exp;

/// Associative binary operation with an identity element, enabling deterministic parallel
/// binary-tree reductions across GPU warps and SIMD lanes.
pub trait Monoid {
    /// Identity element satisfying `combine(identity(), x) == x == combine(x, identity())`.
    fn identity() -> Self;
    /// Associative combination operator.
    fn combine(a: Self, b: Self) -> Self;
}

/// Additive `f32` monoid (`0.0`, `+`).
#[repr(transparent)]
#[derive(Copy, Clone, Debug, Default, PartialEq)]
pub struct AddF32(pub f32);

impl Monoid for AddF32 {
    #[inline]
    fn identity() -> Self {
        Self(0.0)
    }

    #[inline]
    fn combine(a: Self, b: Self) -> Self {
        Self(a.0 + b.0)
    }
}

/// Minimum `f32` monoid (`+inf`, `min`).
#[repr(transparent)]
#[derive(Copy, Clone, Debug, PartialEq)]
pub struct MinF32(pub f32);

impl Monoid for MinF32 {
    #[inline]
    fn identity() -> Self {
        Self(f32::INFINITY)
    }

    #[inline]
    fn combine(a: Self, b: Self) -> Self {
        Self(a.0.min(b.0))
    }
}

/// Maximum `f32` monoid (`-inf`, `max`).
#[repr(transparent)]
#[derive(Copy, Clone, Debug, PartialEq)]
pub struct MaxF32(pub f32);

impl Monoid for MaxF32 {
    #[inline]
    fn identity() -> Self {
        Self(f32::NEG_INFINITY)
    }

    #[inline]
    fn combine(a: Self, b: Self) -> Self {
        Self(a.0.max(b.0))
    }
}

/// Wrapping additive `u32` monoid (`0`, `wrapping_add`).
#[repr(transparent)]
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct AddU32(pub u32);

impl Monoid for AddU32 {
    #[inline]
    fn identity() -> Self {
        Self(0)
    }

    #[inline]
    fn combine(a: Self, b: Self) -> Self {
        Self(a.0.wrapping_add(b.0))
    }
}

/// Sequential left-to-right monoid reduction reference.
pub fn reduce_seq<M: Monoid + Copy>(xs: &[M]) -> M {
    let mut acc = M::identity();
    for &x in xs {
        acc = M::combine(acc, x);
    }
    acc
}

/// Pairwise bottom-up binary-tree monoid reduction matching parallel GPU/SIMD reduction order,
/// using a fixed O(1) carry stack (zero heap allocations, zero recursion).
pub fn reduce_tree<M: Monoid + Copy>(xs: &[M]) -> M {
    reduce_tree_iter(xs.iter().copied())
}

pub(crate) fn reduce_tree_iter<M: Monoid + Copy>(xs: impl ExactSizeIterator<Item = M>) -> M {
    // Each occupied level represents a set bit of the number of inputs consumed.
    // An exact-size iterator fits in usize, including for zero-sized elements.
    let mut stack = [None; crate::usize_from_u32(usize::BITS)];
    for x in xs {
        let mut acc = x;
        for slot in &mut stack {
            match slot.take() {
                Some(left) => acc = M::combine(left, acc),
                None => {
                    *slot = Some(acc);
                    break;
                }
            }
        }
    }

    // Fold remaining subtrees from right (lowest bit) to left (highest bit) while preserving
    // original left-to-right operand ordering: `combine(left_subtree, right_acc)`.
    stack.into_iter().flatten().reduce(|right, left| M::combine(left, right))
        .unwrap_or_else(M::identity)
}

/// Error returned when pushing onto a [`Worklist`] at full capacity.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct WorklistFull;

/// Bounded `#![no_std]` sans-IO worklist with fixed capacity `CAP` (zero heap allocations).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Worklist<T: Copy, const CAP: usize> {
    items: [Option<T>; CAP],
    len: usize,
}

impl<T: Copy, const CAP: usize> Default for Worklist<T, CAP> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<T: Copy, const CAP: usize> Worklist<T, CAP> {
    /// Creates an empty worklist of capacity `CAP`.
    #[inline]
    pub const fn new() -> Self {
        Self { items: [None; CAP], len: 0 }
    }

    /// Maximum number of items this worklist can hold.
    #[inline]
    pub const fn capacity(&self) -> usize {
        CAP
    }

    /// Current number of active items.
    #[inline]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` when the worklist contains no items.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Remaining free slots before [`WorklistFull`].
    #[inline]
    pub const fn remaining(&self) -> usize {
        CAP - self.len
    }

    /// Pushes `item` onto the back of the worklist, returning `Err(WorklistFull)` if at capacity.
    #[inline]
    pub fn push(&mut self, item: T) -> Result<(), WorklistFull> {
        let slot = self.items.get_mut(self.len).ok_or(WorklistFull)?;
        *slot = Some(item);
        self.len += 1;
        Ok(())
    }

    /// Pops the last item from the worklist, returning `None` if empty.
    #[inline]
    pub fn pop(&mut self) -> Option<T> {
        self.len = self.len.checked_sub(1)?;
        self.items.get_mut(self.len)?.take()
    }

    /// Reads the item at `index` if `index < self.len()`.
    #[inline]
    pub const fn get(&self, index: usize) -> Option<T> {
        if index < self.len {
            match crate::layout::const_get(&self.items, index) {
                Some(&item) => item,
                None => None,
            }
        } else {
            None
        }
    }

    /// Removes all items from the worklist.
    #[inline]
    pub fn clear(&mut self) {
        for slot in self.items.iter_mut().take(self.len) {
            *slot = None;
        }
        self.len = 0;
    }

    /// Stable in-place stream compaction: retains only items where `keep(item)` returns `true`,
    /// returning the new compacted length.
    pub fn compact_in_place<P>(&mut self, mut keep: P) -> usize
    where
        P: FnMut(T) -> bool,
    {
        let mut write = 0usize;
        for read in 0..self.len {
            if let Some(item) = self.get(read) {
                if keep(item) {
                    if let Some(slot) = self.items.get_mut(write) {
                        *slot = Some(item);
                        write += 1;
                    }
                }
            }
        }
        for slot in self.items.iter_mut().take(self.len).skip(write) {
            *slot = None;
        }
        self.len = write;
        write
    }
}

/// Execution telemetry recorded by [`run_worklist`].
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct WorklistStats {
    /// Total work items processed across all waves.
    pub processed: u32,
    /// Total child items successfully enqueued into subsequent waves.
    pub spawned: u32,
    /// Number of wavefront iterations executed (bounded by `max_waves`).
    pub waves: u32,
    /// Items dropped because the bounded worklist reached capacity `CAP`.
    pub dropped_on_cap: u32,
}

/// Deterministic wave-by-wave persistent GPU wavefront execution oracle.
///
/// Seeds wave 0 from `initial` (counting any overflow above `CAP` in `dropped_on_cap`), then
/// executes up to `max_waves` compacted waves. Each item may spawn children into the next wave via
/// the provided callback (which returns `true` if accepted and `false` if dropped on capacity).
pub fn run_worklist<T: Copy, const CAP: usize, F>(initial: &[T], max_waves: u32, mut step: F) -> WorklistStats
where
    F: FnMut(T, &mut dyn FnMut(T) -> bool),
{
    // Swap references between waves. Moving both arrays would cost O(CAP)
    // per wave even for a single active item.
    let mut first = Worklist::<T, CAP>::new();
    let mut second = Worklist::<T, CAP>::new();
    let mut current = &mut first;
    let mut next = &mut second;
    let mut stats = WorklistStats::default();

    for &item in initial {
        if current.push(item).is_err() {
            stats.dropped_on_cap = stats.dropped_on_cap.saturating_add(1);
        }
    }

    while !current.is_empty() && stats.waves < max_waves {
        stats.waves = stats.waves.saturating_add(1);
        let wave_len = current.len();
        let mut i = 0usize;
        while i < wave_len {
            if let Some(item) = current.get(i) {
                stats.processed = stats.processed.saturating_add(1);
                let mut spawn = |child: T| -> bool {
                    if next.push(child).is_ok() {
                        stats.spawned = stats.spawned.saturating_add(1);
                        true
                    } else {
                        stats.dropped_on_cap = stats.dropped_on_cap.saturating_add(1);
                        false
                    }
                };
                step(item, &mut spawn);
            }
            i += 1;
        }
        current.clear();
        core::mem::swap(&mut current, &mut next);
    }

    stats
}

#[test]
fn sparse_waves_reuse_both_buffers_without_replaying_items() {
    let mut expected = 0;
    let stats = run_worklist::<u32, 256, _>(&[0], 256, |item, spawn| {
        assert_eq!(item, expected);
        expected += 1;
        if item < 254 {
            assert!(spawn(item + 1));
        }
    });
    assert_eq!(stats.waves, 255);
    assert_eq!(stats.processed, 255);
    assert_eq!(stats.spawned, 254);
}

/// Validation errors for [`naive_attention_f32`] and [`flash_attention_f32`].
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum AttentionError {
    ZeroTileSize,
    BufferTooSmall { name: &'static str, required: usize, actual: usize },
}

fn check_attention_buffers(
    q: &[f32],
    k: &[f32],
    v: &[f32],
    out: &[f32],
    seq_q: usize,
    seq_kv: usize,
    head_dim: usize,
) -> Result<(), AttentionError> {
    let q_req = seq_q.saturating_mul(head_dim);
    let kv_req = seq_kv.saturating_mul(head_dim);
    if q.len() < q_req {
        return Err(AttentionError::BufferTooSmall { name: "q", required: q_req, actual: q.len() });
    }
    if k.len() < kv_req {
        return Err(AttentionError::BufferTooSmall { name: "k", required: kv_req, actual: k.len() });
    }
    if v.len() < kv_req {
        return Err(AttentionError::BufferTooSmall { name: "v", required: kv_req, actual: v.len() });
    }
    if out.len() < q_req {
        return Err(AttentionError::BufferTooSmall { name: "out", required: q_req, actual: out.len() });
    }
    Ok(())
}

#[inline]
fn dot_slice(a: &[f32], b: &[f32]) -> f32 {
    let mut acc = 0.0f32;
    for (&x, &y) in a.iter().zip(b.iter()) {
        acc += x * y;
    }
    acc
}

// A negative infinity masks a key, even when it occupies the entire first tile.
// Equal positive infinities share mass. NaNs still propagate through exp.
#[inline]
fn softmax_weight(score: f32, maximum: f32) -> f32 {
    if score == f32::NEG_INFINITY {
        0.0
    } else if score == maximum {
        1.0
    } else {
        exp(score - maximum)
    }
}

/// Reference two-pass scaled dot-product attention `softmax((Q K^T) * scale) V` operating purely
/// on caller-provided slices (zero heap allocations, `#![no_std]`).
///
/// Shapes (row-major): `q: [seq_q, head_dim]`, `k: [seq_kv, head_dim]`, `v: [seq_kv, head_dim]`,
/// `out: [seq_q, head_dim]`. When `causal` is `true`, keys with `j > i` are masked out.
/// Negative-infinite scores have zero weight and positive-infinite maxima share mass.
pub fn naive_attention_f32(
    q: &[f32],
    k: &[f32],
    v: &[f32],
    out: &mut [f32],
    seq_q: usize,
    seq_kv: usize,
    head_dim: usize,
    scale: f32,
    causal: bool,
) -> Result<(), AttentionError> {
    check_attention_buffers(q, k, v, out, seq_q, seq_kv, head_dim)?;
    if head_dim == 0 {
        return Ok(());
    }

    let queries = q.chunks_exact(head_dim).zip(out.chunks_exact_mut(head_dim)).take(seq_q);
    for (i, (q_row, out_row)) in queries.enumerate() {
        out_row.fill(0.0);

        let kv_limit = if causal { (i + 1).min(seq_kv) } else { seq_kv };
        if kv_limit == 0 {
            continue;
        }

        // Pass 1: numerical-stability row max across all active keys.
        let mut m_max = f32::NEG_INFINITY;
        let keys = k.chunks_exact(head_dim).take(kv_limit);
        for k_row in keys.clone() {
            let s = dot_slice(q_row, k_row) * scale;
            if s > m_max {
                m_max = s;
            }
        }

        // Pass 2: accumulate unnormalized softmax weights and weighted value vectors.
        let mut denom = 0.0f32;
        for (k_row, v_row) in keys.zip(v.chunks_exact(head_dim)) {
            let p = softmax_weight(dot_slice(q_row, k_row) * scale, m_max);
            denom += p;
            if p != 0.0 {
                for (o, &vj) in out_row.iter_mut().zip(v_row.iter()) {
                    *o += p * vj;
                }
            }
        }

        if denom > 0.0 {
            let inv_denom = 1.0 / denom;
            for o in out_row.iter_mut() {
                *o *= inv_denom;
            }
        }
    }
    Ok(())
}

/// Tiled fused online-softmax FlashAttention-2 reference oracle with KV tile size `bc`, operating
/// purely on caller-provided slices (zero heap allocations, `#![no_std]`).
///
/// Maintains only running `(m_i, l_i, O_i)` per query row across tiles of `bc` keys/values and
/// rescales prior accumulators by `exp(m_old - m_new)` without ever materializing the `seq_q ×
/// seq_kv` score matrix.
pub fn flash_attention_f32(
    q: &[f32],
    k: &[f32],
    v: &[f32],
    out: &mut [f32],
    seq_q: usize,
    seq_kv: usize,
    head_dim: usize,
    scale: f32,
    causal: bool,
    bc: usize,
) -> Result<(), AttentionError> {
    if bc == 0 {
        return Err(AttentionError::ZeroTileSize);
    }
    check_attention_buffers(q, k, v, out, seq_q, seq_kv, head_dim)?;
    if head_dim == 0 {
        return Ok(());
    }

    let queries = q.chunks_exact(head_dim).zip(out.chunks_exact_mut(head_dim)).take(seq_q);
    for (i, (q_row, out_row)) in queries.enumerate() {
        out_row.fill(0.0);

        let mut m_i = f32::NEG_INFINITY;
        let mut l_i = 0.0f32;

        let kv_limit = if causal { (i + 1).min(seq_kv) } else { seq_kv };
        let mut keys = k.chunks_exact(head_dim).take(kv_limit);
        let mut values = v.chunks_exact(head_dim);
        while keys.len() != 0 {
            // 1. Local tile maximum `m_tile`.
            let mut m_tile = f32::NEG_INFINITY;
            for k_row in keys.clone().take(bc) {
                let s = dot_slice(q_row, k_row) * scale;
                if s > m_tile {
                    m_tile = s;
                }
            }

            // 2. Online-softmax rescaling of previous running statistics.
            let m_new = if m_i > m_tile { m_i } else { m_tile };
            let alpha = softmax_weight(m_i, m_new);
            l_i *= alpha;
            // Discard prior values when their mass vanishes. Multiplying
            // infinity by zero would poison the new tile with NaNs.
            if alpha == 0.0 && !l_i.is_nan() {
                out_row.fill(0.0);
            } else {
                for o in out_row.iter_mut() {
                    *o *= alpha;
                }
            }

            // 3. Fused tile `P_tile @ V_tile` accumulation under `m_new`.
            for (k_row, v_row) in keys.by_ref().take(bc).zip(&mut values) {
                let p = softmax_weight(dot_slice(q_row, k_row) * scale, m_new);
                l_i += p;
                if p != 0.0 {
                    for (o, &vj) in out_row.iter_mut().zip(v_row.iter()) {
                        *o += p * vj;
                    }
                }
            }
            m_i = m_new;
        }

        // Single final normalization pass (FlashAttention-2).
        if l_i > 0.0 {
            let inv_l = 1.0 / l_i;
            for o in out_row.iter_mut() {
                *o *= inv_l;
            }
        }
    }
    Ok(())
}

#[test]
fn infinite_scores_agree_across_tile_boundaries() -> Result<(), AttentionError> {
    let inf = f32::INFINITY;
    let keys = [-inf, 0.0, inf];
    let values = [f32::NAN, inf, 5.0];
    let mut out = [0.0];
    naive_attention_f32(&[1.0], &keys, &values, &mut out, 1, 3, 1, 1.0, false)?;
    assert_eq!(out, [5.0]);
    for bc in 1..=3 {
        flash_attention_f32(&[1.0], &keys, &values, &mut out, 1, 3, 1, 1.0, false, bc)?;
        assert_eq!(out, [5.0]);
    }
    for (keys, expected) in [([-inf, 1.0, -inf], 4.0), ([inf, 0.0, inf], 3.0), ([-inf; 3], 0.0)] {
        let values = [1.0, 4.0, 5.0];
        let mut out = [0.0];
        naive_attention_f32(&[1.0], &keys, &values, &mut out, 1, 3, 1, 1.0, false)?;
        assert_eq!(out, [expected]);
        for bc in 1..=3 {
            flash_attention_f32(&[1.0], &keys, &values, &mut out, 1, 3, 1, 1.0, false, bc)?;
            assert_eq!(out, [expected]);
        }
    }
    Ok(())
}
