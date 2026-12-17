//! One-home zero-recursion binary-tree parallel fanout helper for `blaze-cli` (Rule 30, Rule 54).
//!
//! Why binary-tree splitting instead of spawning `W` monolithic loops from the coordinator:
//! `bstd::task::idle::Idle::wake_one_bitmap` wakes at most one searcher per outside spawn burst,
//! and a worker woken via `Woke::Itself` (`searching == false`) does not re-notify idle siblings.
//! Binary splitting wakes all workers in `O(log W)` hops as each worker spawns its own subtrees,
//! balances skewed work via bounded leaf chunks, and writes results directly into exact disjoint
//! output slices in deterministic order (Rule 25).
//!
//! Depth is unrolled statically (`split_d0`..`split_d10`, up to `2^10 = 1024` leaf tasks) with
//! zero direct self-recursion so `tools/ratchets/recursion.txt` stays flat.

use core::convert::Infallible;
use core::num::NonZeroU32;
use core::ops::Range;

use bstd::cx::Cx;
use bstd::task::{Class, Scope, TaskError};

/// Shared immutable dispatch parameters for bounded-depth binary-tree range splitting.
struct RangeCtx<'a, 's, I, L> {
    cx: &'a Cx,
    scope: &'a Scope<'s>,
    workers: NonZeroU32,
    span: &'static str,
    frame_bytes: usize,
    grain: usize,
    init: &'a I,
    leaf: &'a L,
}

type RangeStep<S, E, I, L> = for<'a, 'b, 's, 'st> fn(
    &'a RangeCtx<'b, 's, I, L>,
    Range<usize>,
    &'st mut S,
) -> Result<(), E>;

fn range_one_level<S, E, I, L>(
    ctx: &RangeCtx<'_, '_, I, L>,
    range: Range<usize>,
    state: &mut S,
    next: RangeStep<S, E, I, L>,
) -> Result<(), E>
where
    E: From<TaskError> + Send,
    I: Fn() -> Result<S, E> + Sync,
    L: Fn(&Cx, Range<usize>, &mut S) -> Result<(), E> + Sync,
{
    let len = range.end.saturating_sub(range.start);
    if len <= ctx.grain {
        return (ctx.leaf)(ctx.cx, range, state);
    }
    let mid = range.start + len / 2;
    let left = range.start..mid;
    let right = mid..range.end;
    let cx = ctx.cx;
    let scope = ctx.scope;
    let workers = ctx.workers;
    let span = ctx.span;
    let frame_bytes = ctx.frame_bytes;
    let grain = ctx.grain;
    let init = ctx.init;
    let leaf = ctx.leaf;
    let shared_inputs = crate::multi_target::active();
    let task = scope.may_overlap(
        span,
        frame_bytes,
        move |wcx: &Cx| -> Result<Result<(), E>, Infallible> {
            let _input_guard = crate::multi_target::Binding::enter(shared_inputs);
            let inner = wcx.scope();
            inner.narrow_workers(workers, Class::Foreground);
            let sub_ctx = RangeCtx { cx: wcx, scope: &inner, workers, span, frame_bytes, grain, init, leaf };
            let res = match init() {
                Ok(mut sub_state) => {
                    let ran = next(&sub_ctx, left, &mut sub_state);
                    drop(sub_state);
                    ran
                }
                Err(error) => Err(error),
            };
            let join_res = inner.join(wcx).map_err(E::from);
            Ok(match (res, join_res) {
                (Err(error), _) => Err(error),
                (Ok(()), Err(error)) => Err(error),
                (Ok(()), Ok(())) => Ok(()),
            })
        },
    );
    let right_res = next(ctx, right, state);
    let left_res = match task.join(cx) {
        Ok(res) => res,
        Err(error) => Err(E::from(error)),
    };
    left_res?;
    right_res
}

fn range_d0<S, E, I, L>(ctx: &RangeCtx<'_, '_, I, L>, range: Range<usize>, state: &mut S) -> Result<(), E>
where
    E: From<TaskError> + Send,
    I: Fn() -> Result<S, E> + Sync,
    L: Fn(&Cx, Range<usize>, &mut S) -> Result<(), E> + Sync,
{
    (ctx.leaf)(ctx.cx, range, state)
}

fn range_d1<S, E: From<TaskError> + Send, I: Fn() -> Result<S, E> + Sync, L: Fn(&Cx, Range<usize>, &mut S) -> Result<(), E> + Sync>(ctx: &RangeCtx<'_, '_, I, L>, r: Range<usize>, s: &mut S) -> Result<(), E> { range_one_level(ctx, r, s, range_d0) }
fn range_d2<S, E: From<TaskError> + Send, I: Fn() -> Result<S, E> + Sync, L: Fn(&Cx, Range<usize>, &mut S) -> Result<(), E> + Sync>(ctx: &RangeCtx<'_, '_, I, L>, r: Range<usize>, s: &mut S) -> Result<(), E> { range_one_level(ctx, r, s, range_d1) }
fn range_d3<S, E: From<TaskError> + Send, I: Fn() -> Result<S, E> + Sync, L: Fn(&Cx, Range<usize>, &mut S) -> Result<(), E> + Sync>(ctx: &RangeCtx<'_, '_, I, L>, r: Range<usize>, s: &mut S) -> Result<(), E> { range_one_level(ctx, r, s, range_d2) }
fn range_d4<S, E: From<TaskError> + Send, I: Fn() -> Result<S, E> + Sync, L: Fn(&Cx, Range<usize>, &mut S) -> Result<(), E> + Sync>(ctx: &RangeCtx<'_, '_, I, L>, r: Range<usize>, s: &mut S) -> Result<(), E> { range_one_level(ctx, r, s, range_d3) }
fn range_d5<S, E: From<TaskError> + Send, I: Fn() -> Result<S, E> + Sync, L: Fn(&Cx, Range<usize>, &mut S) -> Result<(), E> + Sync>(ctx: &RangeCtx<'_, '_, I, L>, r: Range<usize>, s: &mut S) -> Result<(), E> { range_one_level(ctx, r, s, range_d4) }
fn range_d6<S, E: From<TaskError> + Send, I: Fn() -> Result<S, E> + Sync, L: Fn(&Cx, Range<usize>, &mut S) -> Result<(), E> + Sync>(ctx: &RangeCtx<'_, '_, I, L>, r: Range<usize>, s: &mut S) -> Result<(), E> { range_one_level(ctx, r, s, range_d5) }
fn range_d7<S, E: From<TaskError> + Send, I: Fn() -> Result<S, E> + Sync, L: Fn(&Cx, Range<usize>, &mut S) -> Result<(), E> + Sync>(ctx: &RangeCtx<'_, '_, I, L>, r: Range<usize>, s: &mut S) -> Result<(), E> { range_one_level(ctx, r, s, range_d6) }
fn range_d8<S, E: From<TaskError> + Send, I: Fn() -> Result<S, E> + Sync, L: Fn(&Cx, Range<usize>, &mut S) -> Result<(), E> + Sync>(ctx: &RangeCtx<'_, '_, I, L>, r: Range<usize>, s: &mut S) -> Result<(), E> { range_one_level(ctx, r, s, range_d7) }
fn range_d9<S, E: From<TaskError> + Send, I: Fn() -> Result<S, E> + Sync, L: Fn(&Cx, Range<usize>, &mut S) -> Result<(), E> + Sync>(ctx: &RangeCtx<'_, '_, I, L>, r: Range<usize>, s: &mut S) -> Result<(), E> { range_one_level(ctx, r, s, range_d8) }
fn range_d10<S, E: From<TaskError> + Send, I: Fn() -> Result<S, E> + Sync, L: Fn(&Cx, Range<usize>, &mut S) -> Result<(), E> + Sync>(ctx: &RangeCtx<'_, '_, I, L>, r: Range<usize>, s: &mut S) -> Result<(), E> { range_one_level(ctx, r, s, range_d9) }

/// Runs `work` over contiguous subranges of `0..len` in parallel via bounded-depth binary-tree
/// splitting, or inline on the caller when `len <= grain` or `workers <= 1`.
#[expect(clippy::too_many_arguments, reason = "parallel splitter entry: each argument one scheduling parameter")]
pub fn for_each_range<E, F>(
    cx: &Cx,
    workers: NonZeroU32,
    len: usize,
    grain: usize,
    span: &'static str,
    frame_bytes: usize,
    work: F,
) -> Result<(), E>
where
    E: From<TaskError> + Send,
    F: Fn(&Cx, Range<usize>) -> Result<(), E> + Sync,
{
    for_each_range_with(
        cx,
        workers,
        len,
        grain,
        span,
        frame_bytes,
        || Ok(()),
        |wcx, range, (): &mut ()| work(wcx, range),
    )
}

/// Like [`for_each_range`], initializing per-worker reusable state `S` via `init` (dropped when
/// each worker subtree finishes).
#[expect(clippy::too_many_arguments, reason = "parallel splitter entry: each argument one scheduling parameter")]
pub fn for_each_range_with<S, E, I, F>(
    cx: &Cx,
    workers: NonZeroU32,
    len: usize,
    grain: usize,
    span: &'static str,
    frame_bytes: usize,
    init: I,
    work: F,
) -> Result<(), E>
where
    E: From<TaskError> + Send,
    I: Fn() -> Result<S, E> + Sync,
    F: Fn(&Cx, Range<usize>, &mut S) -> Result<(), E> + Sync,
{
    if len == 0 {
        return Ok(());
    }
    let grain = grain.max(1);
    if len <= grain || workers.get() <= 1 {
        let mut state = init()?;
        return work(cx, 0..len, &mut state);
    }
    let mut state = init()?;
    let scope = cx.scope();
    scope.narrow_workers(workers, Class::Foreground);
    let ctx = RangeCtx { cx, scope: &scope, workers, span, frame_bytes, grain, init: &init, leaf: &work };
    let res = range_d10(&ctx, 0..len, &mut state);
    drop(state);
    let join_res = scope.join(cx).map_err(E::from);
    res?;
    join_res
}

/// Shared immutable dispatch parameters for bounded-depth binary-tree mutable-slice splitting.
struct MutCtx<'a, 's, I, L> {
    cx: &'a Cx,
    scope: &'a Scope<'s>,
    workers: NonZeroU32,
    span: &'static str,
    frame_bytes: usize,
    grain: usize,
    init: &'a I,
    leaf: &'a L,
}

type MutStep<T, S, E, I, L> = for<'a, 'b, 's, 'o, 'st> fn(
    &'a MutCtx<'b, 's, I, L>,
    usize,
    &'o mut [T],
    &'st mut S,
) -> Result<(), E>;

fn mut_one_level<T, S, E, I, L>(
    ctx: &MutCtx<'_, '_, I, L>,
    base: usize,
    items: &mut [T],
    state: &mut S,
    next: MutStep<T, S, E, I, L>,
) -> Result<(), E>
where
    T: Send,
    E: From<TaskError> + Send,
    I: Fn() -> Result<S, E> + Sync,
    L: Fn(&Cx, usize, &mut [T], &mut S) -> Result<(), E> + Sync,
{
    if items.len() <= ctx.grain {
        return (ctx.leaf)(ctx.cx, base, items, state);
    }
    let mid = items.len() / 2;
    let (left, right) = items.split_at_mut(mid);
    let cx = ctx.cx;
    let scope = ctx.scope;
    let workers = ctx.workers;
    let span = ctx.span;
    let frame_bytes = ctx.frame_bytes;
    let grain = ctx.grain;
    let init = ctx.init;
    let leaf = ctx.leaf;
    let shared_inputs = crate::multi_target::active();
    let task = scope.may_overlap(
        span,
        frame_bytes,
        move |wcx: &Cx| -> Result<Result<(), E>, Infallible> {
            let _input_guard = crate::multi_target::Binding::enter(shared_inputs);
            let inner = wcx.scope();
            inner.narrow_workers(workers, Class::Foreground);
            let sub_ctx = MutCtx { cx: wcx, scope: &inner, workers, span, frame_bytes, grain, init, leaf };
            let res = match init() {
                Ok(mut sub_state) => {
                    let ran = next(&sub_ctx, base, left, &mut sub_state);
                    drop(sub_state);
                    ran
                }
                Err(error) => Err(error),
            };
            let join_res = inner.join(wcx).map_err(E::from);
            Ok(match (res, join_res) {
                (Err(error), _) => Err(error),
                (Ok(()), Err(error)) => Err(error),
                (Ok(()), Ok(())) => Ok(()),
            })
        },
    );
    let right_res = next(ctx, base + mid, right, state);
    let left_res = match task.join(cx) {
        Ok(res) => res,
        Err(error) => Err(E::from(error)),
    };
    left_res?;
    right_res
}

fn mut_d0<T, S, E, I, L>(ctx: &MutCtx<'_, '_, I, L>, base: usize, items: &mut [T], state: &mut S) -> Result<(), E>
where
    T: Send,
    E: From<TaskError> + Send,
    I: Fn() -> Result<S, E> + Sync,
    L: Fn(&Cx, usize, &mut [T], &mut S) -> Result<(), E> + Sync,
{
    (ctx.leaf)(ctx.cx, base, items, state)
}

fn mut_d1<T: Send, S, E: From<TaskError> + Send, I: Fn() -> Result<S, E> + Sync, L: Fn(&Cx, usize, &mut [T], &mut S) -> Result<(), E> + Sync>(ctx: &MutCtx<'_, '_, I, L>, b: usize, x: &mut [T], s: &mut S) -> Result<(), E> { mut_one_level(ctx, b, x, s, mut_d0) }
fn mut_d2<T: Send, S, E: From<TaskError> + Send, I: Fn() -> Result<S, E> + Sync, L: Fn(&Cx, usize, &mut [T], &mut S) -> Result<(), E> + Sync>(ctx: &MutCtx<'_, '_, I, L>, b: usize, x: &mut [T], s: &mut S) -> Result<(), E> { mut_one_level(ctx, b, x, s, mut_d1) }
fn mut_d3<T: Send, S, E: From<TaskError> + Send, I: Fn() -> Result<S, E> + Sync, L: Fn(&Cx, usize, &mut [T], &mut S) -> Result<(), E> + Sync>(ctx: &MutCtx<'_, '_, I, L>, b: usize, x: &mut [T], s: &mut S) -> Result<(), E> { mut_one_level(ctx, b, x, s, mut_d2) }
fn mut_d4<T: Send, S, E: From<TaskError> + Send, I: Fn() -> Result<S, E> + Sync, L: Fn(&Cx, usize, &mut [T], &mut S) -> Result<(), E> + Sync>(ctx: &MutCtx<'_, '_, I, L>, b: usize, x: &mut [T], s: &mut S) -> Result<(), E> { mut_one_level(ctx, b, x, s, mut_d3) }
fn mut_d5<T: Send, S, E: From<TaskError> + Send, I: Fn() -> Result<S, E> + Sync, L: Fn(&Cx, usize, &mut [T], &mut S) -> Result<(), E> + Sync>(ctx: &MutCtx<'_, '_, I, L>, b: usize, x: &mut [T], s: &mut S) -> Result<(), E> { mut_one_level(ctx, b, x, s, mut_d4) }
fn mut_d6<T: Send, S, E: From<TaskError> + Send, I: Fn() -> Result<S, E> + Sync, L: Fn(&Cx, usize, &mut [T], &mut S) -> Result<(), E> + Sync>(ctx: &MutCtx<'_, '_, I, L>, b: usize, x: &mut [T], s: &mut S) -> Result<(), E> { mut_one_level(ctx, b, x, s, mut_d5) }
fn mut_d7<T: Send, S, E: From<TaskError> + Send, I: Fn() -> Result<S, E> + Sync, L: Fn(&Cx, usize, &mut [T], &mut S) -> Result<(), E> + Sync>(ctx: &MutCtx<'_, '_, I, L>, b: usize, x: &mut [T], s: &mut S) -> Result<(), E> { mut_one_level(ctx, b, x, s, mut_d6) }
fn mut_d8<T: Send, S, E: From<TaskError> + Send, I: Fn() -> Result<S, E> + Sync, L: Fn(&Cx, usize, &mut [T], &mut S) -> Result<(), E> + Sync>(ctx: &MutCtx<'_, '_, I, L>, b: usize, x: &mut [T], s: &mut S) -> Result<(), E> { mut_one_level(ctx, b, x, s, mut_d7) }
fn mut_d9<T: Send, S, E: From<TaskError> + Send, I: Fn() -> Result<S, E> + Sync, L: Fn(&Cx, usize, &mut [T], &mut S) -> Result<(), E> + Sync>(ctx: &MutCtx<'_, '_, I, L>, b: usize, x: &mut [T], s: &mut S) -> Result<(), E> { mut_one_level(ctx, b, x, s, mut_d8) }
fn mut_d10<T: Send, S, E: From<TaskError> + Send, I: Fn() -> Result<S, E> + Sync, L: Fn(&Cx, usize, &mut [T], &mut S) -> Result<(), E> + Sync>(ctx: &MutCtx<'_, '_, I, L>, b: usize, x: &mut [T], s: &mut S) -> Result<(), E> { mut_one_level(ctx, b, x, s, mut_d9) }

/// Runs `work` over disjoint `&mut [T]` sub-slices in parallel via bounded-depth binary-tree
/// splitting, passing each sub-slice's starting index `base`. Runs inline when `items.len() <= grain`
/// or `workers <= 1`.
#[expect(clippy::too_many_arguments, reason = "parallel splitter entry: each argument one scheduling parameter")]
pub fn for_each_mut<T, E, F>(
    cx: &Cx,
    workers: NonZeroU32,
    #[blaze::consumes] items: &mut [T],
    grain: usize,
    span: &'static str,
    frame_bytes: usize,
    work: F,
) -> Result<(), E>
where
    T: Send,
    E: From<TaskError> + Send,
    F: Fn(&Cx, usize, &mut [T]) -> Result<(), E> + Sync,
{
    for_each_mut_with(
        cx,
        workers,
        items,
        grain,
        span,
        frame_bytes,
        || Ok(()),
        |wcx, base, slice, (): &mut ()| work(wcx, base, slice),
    )
}

/// Like [`for_each_mut`], initializing per-worker reusable state `S` via `init`.
#[expect(clippy::too_many_arguments, reason = "parallel splitter entry: each argument one scheduling parameter")]
pub fn for_each_mut_with<T, S, E, I, F>(
    cx: &Cx,
    workers: NonZeroU32,
    #[blaze::consumes] items: &mut [T],
    grain: usize,
    span: &'static str,
    frame_bytes: usize,
    init: I,
    work: F,
) -> Result<(), E>
where
    T: Send,
    E: From<TaskError> + Send,
    I: Fn() -> Result<S, E> + Sync,
    F: Fn(&Cx, usize, &mut [T], &mut S) -> Result<(), E> + Sync,
{
    if items.is_empty() {
        return Ok(());
    }
    let grain = grain.max(1);
    if items.len() <= grain || workers.get() <= 1 {
        let mut state = init()?;
        return work(cx, 0, items, &mut state);
    }
    let mut state = init()?;
    let scope = cx.scope();
    scope.narrow_workers(workers, Class::Foreground);
    let ctx = MutCtx { cx, scope: &scope, workers, span, frame_bytes, grain, init: &init, leaf: &work };
    let res = mut_d10(&ctx, 0, items, &mut state);
    drop(state);
    let join_res = scope.join(cx).map_err(E::from);
    res?;
    join_res
}

/// Balanced leaf grain for `len` items across `workers` (targets ~4 leaves per worker for load
/// balancing while capping total leaves under `1024`).
pub fn balanced_grain(len: usize, workers: NonZeroU32, min_grain: usize) -> usize {
    let w = usize::try_from(workers.get()).unwrap_or(1).max(1);
    let target_leaves = w.saturating_mul(4).min(512).max(1);
    let grain = len / target_leaves + usize::from(len % target_leaves != 0);
    grain.max(min_grain.max(1))
}

#[cfg(test)]
mod tests {
    use core::sync::atomic::{AtomicUsize, Ordering};

    use super::{NonZeroU32, TaskError, for_each_mut, for_each_range};

    #[test]
    fn for_each_range_and_mut_cover_every_index_once() {
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(23, bstd::io::Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, 4 << 20).expect("root cx");
        let heap = blaze_own::testing::heap();
        for (len, workers, grain) in [(0usize, 4u32, 1usize), (1, 4, 1), (7, 4, 2), (65, 8, 4), (513, 8, 8)] {
            let w = NonZeroU32::new(workers).expect("nonzero");
            let sum = AtomicUsize::new(0);
            for_each_range::<TaskError, _>(&cx, w, len, grain, "par_split range test", 64 << 10, |_wcx, range| {
                for i in range {
                    sum.fetch_add(i + 1, Ordering::Relaxed);
                }
                Ok(())
            })
            .expect("for_each_range");
            assert_eq!(sum.load(Ordering::Relaxed), len * (len + 1) / 2);

            let mut slots = blaze_run::guarded::GuardedVec::with_capacity_in(len, heap.alloc());
            slots.resize(len, 0usize);
            for_each_mut::<usize, TaskError, _>(&cx, w, slots.as_mut_slice(), grain, "par_split mut test", 64 << 10, |_wcx, base, slice| {
                for (offset, slot) in slice.iter_mut().enumerate() {
                    *slot = (base + offset) * 3 + 1;
                }
                Ok(())
            })
            .expect("for_each_mut");
            for (i, &val) in slots.iter().enumerate() {
                assert_eq!(val, i * 3 + 1);
            }
        }
    }
}
