//! Overlap of kept slots (ASYNC.md D-A6; the design's D8; a child of [`super`], the coroutine
//! pass, so it reads the pass's own tables).
//!
//! Without overlap a state is the SUM of every slot it ever keeps: an `async fn` awaiting `k`
//! futures one after another, each awaiting `k` more, `d` levels deep, holds `k^d` leaves,
//! where the Reference's "Await expressions" (a future is "roughly equivalent to an enum with
//! one variant per await point") gives the largest of them. `#[tokio::main]` and
//! `#[tokio::test]` put the root future on the calling thread's stack, so the sum does not fit.
//!
//! **The rule.** Two kept slots may share bytes when no program point of the body has both
//! storage-live. Storage-live is the pass's own may-analysis (the module's first rule, in
//! [`addressed`]): made by `slot_live` or `slot_addr`, ended by `slot_dead`; an address taken
//! keeps a slot live to its `slot_dead`. It runs over every block `poll` or `drop` holds, across
//! suspends' resume and cancel edges and invokes' unwind edges, so a slot live on any path into
//! a point counts there. Sound because a slot's bytes are reached only through an address its
//! `slot_addr` made: between its `slot_dead` and its next `slot_live` or `slot_addr` nothing
//! reads them, and another slot's bytes written meanwhile are bytes this one no longer has.
//!
//! **The conflicts** ([`conflicts`]) are a bit matrix over the kept slots, in slot order: row
//! `i` holds `j` when some point has both live. Walking each held block forward from the slots
//! live where it starts: every pair live at its start conflicts, and a slot that becomes live
//! conflicts with every slot live there.
//!
//! **The placement** ([`offsets`]) is greedy, by falling size then slot index (a total key,
//! so the same bytes on any machine): each slot at the lowest offset of its alignment, from the
//! first byte past the upvars, that overlaps no conflicting slot already placed. Values stay
//! one field each, past the slots (a value is stored once where it is made and loaded at each
//! use; its own life is not tracked by markers).

use alloc::vec::Vec;
use core::alloc::Allocator;
use core::cmp::Reverse;

use super::{Body, CoroutineError, Plant, align_up, filled, index_word, successors, zero_words};
use super::CoroutineError::TooLarge;
use crate::{Block, Op, func::NONE};

/// Per held block, the slots whose address may have been taken (or whose storage begun) and
/// whose storage not ended, where the block starts and where it ends: one bit per slot of the
/// body, `words` words per block.
pub(super) struct Addressed<A: Allocator> {
    pub(super) words: usize,
    pub(super) at_start: Vec<u64, A>,
    pub(super) at_end: Vec<u64, A>,
}

/// The pass's may-analysis of slot storage (the module's first rule): the one place it is
/// computed, read by `kept_slots` (which slots a suspend sees) and by [`conflicts`] (which
/// pairs share a point).
pub(super) fn addressed<A: Allocator + Copy>(body: &Body<'_, A>, alloc: &A) -> Result<Addressed<A>, CoroutineError> {
    let view = &body.view;
    let (blocks, slots) = (view.blocks(), view.slots.len());
    let words = crate::arith::ceil_div_usize(slots, 64);
    if body.in_poll.len() != blocks || body.in_drop.len() != blocks {
        return Err(TooLarge);
    }
    let held = body.in_poll.iter().zip(body.in_drop.iter()).enumerate()
        .filter_map(|(b, (&poll, &drop))| (poll || drop).then_some(b));
    // Per block: the slots whose last marker in it is an address or a `slot_live` (`made`),
    // or a `slot_dead` (`ended`); the slots that may be addressed where it starts and ends.
    let mut made = zero_words(blocks, words, alloc)?;
    let mut ended = zero_words(blocks, words, alloc)?;
    let mut at_start = zero_words(blocks, words, alloc)?;
    let mut at_end = zero_words(blocks, words, alloc)?;
    for b in held.clone() {
        for at in view.block(Block(index_word(b)?)) {
            let op = view.op(at);
            if !matches!(op, Op::SlotAddr | Op::SlotLive | Op::SlotDead) {
                continue;
            }
            let slot = usize::try_from(*view.data.get(at).ok_or(TooLarge)?).map_err(|_| TooLarge)?;
            if slot >= slots {
                return Err(TooLarge);
            }
            let (word, bit) = (b * words + slot / 64, 1u64 << (slot % 64));
            let made = made.get_mut(word).ok_or(TooLarge)?;
            let ended = ended.get_mut(word).ok_or(TooLarge)?;
            if op == Op::SlotDead {
                *made &= !bit;
                *ended |= bit;
            } else {
                *made |= bit;
                *ended &= !bit;
            }
        }
    }
    // The least fixed point, by a work list: a block is done again when its start grew.
    let mut queued = filled(blocks, false, alloc);
    let mut work = Vec::new_in(*alloc);
    work.try_reserve_exact(blocks).map_err(|_| TooLarge)?;
    for b in held.rev() {
        *queued.get_mut(b).ok_or(TooLarge)? = true;
        work.push(index_word(b)?);
    }
    while let Some(block) = work.pop() {
        let b = Block(block).index();
        *queued.get_mut(b).ok_or(TooLarge)? = false;
        let base = b * words;
        let output = at_end.get_mut(base..base + words).ok_or(TooLarge)?;
        for (w, out) in output.iter_mut().enumerate() {
            let i = base + w;
            *out = *made.get(i).ok_or(TooLarge)?
                | (*at_start.get(i).ok_or(TooLarge)? & !*ended.get(i).ok_or(TooLarge)?);
        }
        let mut valid = Some(());
        successors(view, view.terminator(Block(block)), |to, _| {
            valid = valid.and_then(|()| {
                let pending = queued.get_mut(to.index())?;
                let first = to.index() * words;
                let input = at_start.get_mut(first..first + words)?;
                let mut grew = false;
                for (start, &out) in input.iter_mut().zip(output.iter()) {
                    grew |= out & !*start != 0;
                    *start |= out;
                }
                if grew && !*pending {
                    *pending = true;
                    work.push(to.0);
                }
                Some(())
            });
        })?;
        valid.ok_or(TooLarge)?;
    }
    Ok(Addressed { words, at_start, at_end })
}

/// Calls `f` with the index of each bit set in `bits`, rising.
fn each_bit(
    bits: &[u64],
    mut f: impl FnMut(usize) -> Result<(), CoroutineError>,
) -> Result<(), CoroutineError> {
    for (w, &word) in bits.iter().enumerate() {
        let mut rest = word;
        while rest != 0 {
            let bit = usize::try_from(rest.trailing_zeros()).map_err(|_| TooLarge)?;
            f(w * 64 + bit)?;
            rest &= rest - 1;
        }
    }
    Ok(())
}

/// The conflict matrix of the kept slots (those `kept` marks, numbered by rising slot): row
/// `i` (`ceil(kept_count / 64)` words) holds bit `j` when some instruction of a held block
/// has both storage-live. A row may hold its own bit; [`offsets`] ignores it.
pub(super) fn conflicts<A: Allocator + Copy>(
    body: &Body<'_, A>,
    live: &Addressed<A>,
    kept: &[bool],
    plant: Plant,
    alloc: &A,
) -> Result<Vec<u64, A>, CoroutineError> {
    let view = &body.view;
    let mut ordinal = filled(kept.len(), NONE, alloc);
    let mut n = 0usize;
    for (slot, &keep) in ordinal.iter_mut().zip(kept) {
        if keep {
            *slot = index_word(n)?;
            n += 1;
        }
    }
    let rw = crate::arith::ceil_div_usize(n, 64);
    let mut matrix = zero_words(n, rw, alloc)?;
    // Planted (test builds only): every pair conflicts, so no two kept slots share bytes.
    if cfg!(test) && plant == Plant::NoOverlap {
        for i in 0..n {
            for j in 0..n {
                *matrix.get_mut(i * rw + j / 64).ok_or(TooLarge)? |= 1u64 << (j % 64);
            }
        }
        return Ok(matrix);
    }
    // Planted (test builds only): no pair conflicts, so every kept slot starts at one offset.
    if cfg!(test) && plant == Plant::OverlapConflicting {
        return Ok(matrix);
    }
    if n == 0 {
        return Ok(matrix);
    }
    let words = live.words;
    let mut cur = zero_words(1, rw, alloc)?;
    for b in 0..view.blocks() {
        if !*body.in_poll.get(b).ok_or(TooLarge)? && !*body.in_drop.get(b).ok_or(TooLarge)? {
            continue;
        }
        cur.fill(0);
        let start = live.at_start.get(b * words..(b + 1) * words).ok_or(TooLarge)?;
        each_bit(start, |slot| {
            let i = *ordinal.get(slot).ok_or(TooLarge)?;
            if i != NONE {
                let word = usize::try_from(i / 64).map_err(|_| TooLarge)?;
                *cur.get_mut(word).ok_or(TooLarge)? |= 1u64 << (i % 64);
            }
            Ok(())
        })?;
        // Every pair live where the block starts conflicts (a join of two paths, each
        // making one of them live, is such a point).
        each_bit(&cur, |i| {
            for (w, &bits) in cur.iter().enumerate() {
                *matrix.get_mut(i * rw + w).ok_or(TooLarge)? |= bits;
            }
            Ok(())
        })?;
        for at in view.block(Block(index_word(b)?)) {
            let op = view.op(at);
            if !matches!(op, Op::SlotAddr | Op::SlotLive | Op::SlotDead) {
                continue;
            }
            let slot = usize::try_from(*view.data.get(at).ok_or(TooLarge)?).map_err(|_| TooLarge)?;
            let i = *ordinal.get(slot).ok_or(TooLarge)?;
            if i == NONE {
                continue;
            }
            let i = usize::try_from(i).map_err(|_| TooLarge)?;
            let (word, bit) = (i / 64, 1u64 << (i % 64));
            let current = cur.get_mut(word).ok_or(TooLarge)?;
            if op == Op::SlotDead {
                *current &= !bit;
                continue;
            }
            if *current & bit != 0 {
                continue;
            }
            *current |= bit;
            // Slot `i` begins here: it conflicts with every slot live here, both ways.
            let row = i * rw;
            for (w, &bits) in cur.iter().enumerate() {
                *matrix.get_mut(row + w).ok_or(TooLarge)? |= bits;
            }
            each_bit(&cur, |j| {
                *matrix.get_mut(j * rw + word).ok_or(TooLarge)? |= bit;
                Ok(())
            })?;
        }
    }
    Ok(matrix)
}

/// The offset of each kept slot (`sizes[i]` its size and the log2 of its alignment, in the
/// numbering of [`conflicts`]), every one at or past `start`: greedy by falling size then
/// index, each at the lowest aligned offset overlapping no conflicting slot placed before it.
/// Refused: an end past what a 32-bit offset names.
pub(super) fn offsets<A: Allocator + Copy>(
    sizes: &[(u32, u8)],
    conflicts: &[u64],
    start: u32,
    alloc: &A,
) -> Result<Vec<u32, A>, CoroutineError> {
    let n = sizes.len();
    let rw = crate::arith::ceil_div_usize(n, 64);
    if conflicts.len() != n.checked_mul(rw).ok_or(TooLarge)? {
        return Err(TooLarge);
    }
    let mut order = Vec::new_in(*alloc);
    order.try_reserve_exact(n).map_err(|_| TooLarge)?;
    order.extend(sizes.iter().copied().enumerate());
    order.sort_unstable_by_key(|&(i, (size, _))| (Reverse(size), i));
    let mut offset = filled(n, 0u32, alloc);
    let mut placed = filled(n, false, alloc);
    // The placed slots `i` conflicts with, as byte ranges, by rising start.
    let mut taken: Vec<(u64, u64), A> = Vec::new_in(*alloc);
    taken.try_reserve_exact(n).map_err(|_| TooLarge)?;
    for &(i, (size, align)) in order.iter() {
        if align >= 32 {
            return Err(TooLarge);
        }
        taken.clear();
        let row = conflicts.get(i * rw..(i + 1) * rw).ok_or(TooLarge)?;
        for (j, (&done, &(other_size, _))) in placed.iter().zip(sizes).enumerate() {
            if j != i && done && *row.get(j / 64).ok_or(TooLarge)? & (1u64 << (j % 64)) != 0 {
                let at = u64::from(*offset.get(j).ok_or(TooLarge)?);
                taken.push((at, at + u64::from(other_size)));
            }
        }
        taken.sort_unstable();
        let mut at = align_up(u64::from(start), align);
        for &(first, end) in taken.iter() {
            if end <= at {
                continue;
            }
            if first >= at + u64::from(size) {
                break;
            }
            at = align_up(end, align);
        }
        let end = at + u64::from(size);
        if end > u64::from(u32::MAX) {
            return Err(CoroutineError::TooLarge);
        }
        *offset.get_mut(i).ok_or(TooLarge)? = u32::try_from(at).map_err(|_| TooLarge)?;
        *placed.get_mut(i).ok_or(TooLarge)? = true;
    }
    Ok(offset)
}
