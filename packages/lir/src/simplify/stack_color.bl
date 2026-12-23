//! Reuse backing storage for explicitly scoped, nonescaping stack slots.
//! A marker resets the backing bytes, so even a redundant dead marker must
//! conflict with every other slot that could be live at that instruction.

use blaze_own::{Alloc, cap::Vec};

use super::{
    AliasAnalysis, to_idx, to_u32,
    dce::{NONE, constant_of, for_each_use},
};
use crate::{Block, Flags, Func, Op, VerifyError, View, cfg::for_each_succ, func::SlotKind, guard_vec, verify_in};

const WIDTH: usize = 64;
// At most 512 KiB of conflict bits and 32 MiB of block inputs.
const MAX_WORDS: usize = 2048 / WIDTH;
const MAX_SCOPES: usize = (32 << 20) / core::mem::size_of::<Scopes>();

#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Scopes {
    open: u64,
    closed: u64,
}

/// Color explicitly scoped candidates in verified LIR. A slot must
/// be open on every path to an access. A conflict on any path forbids reuse.
/// Each block input can gain at most two bits per candidate, including on
/// back edges. Only changes enqueue work, independent of CFG layout.
pub fn color_stack<'a>(
    view: View<'_>,
    alloc: Alloc<'a>,
) -> Result<Option<Func<Alloc<'a>>>, VerifyError> {
    if view.slots.len() < 2 || !view.ops.contains(&Op::SlotLive.to_byte()) {
        return Ok(None);
    }
    let invalid = || VerifyError {
        at: crate::verify::At::Func,
        rule: "stack coloring index outside its column",
    };
    let limit = WIDTH * MAX_WORDS.min(MAX_SCOPES / view.blocks().max(1));
    if limit == 0 {
        return Ok(None);
    }
    let alias = AliasAnalysis::analyze(&view, alloc);
    let mut ids = guard_vec(with alloc = alloc { Vec::from_elem(NONE, view.slots.len()) }, alloc);
    let mut selected = 0usize;
    for inst in 0..view.len() {
        if view.op(inst) != Op::SlotLive {
            continue;
        }
        let slot = *view.data.get(inst).ok_or_else(invalid)?;
        let row = view.slots.get(to_idx(slot)).ok_or_else(invalid)?;
        let candidate = ids.get_mut(to_idx(slot)).ok_or_else(invalid)?;
        // An absolute PtrWithAddr replacement need not follow relocated storage.
        if *candidate == NONE && row.size != 0 && alias.slot_escape(slot).is_const_only()
            && matches!(SlotKind::from_byte(row.kind), Some(SlotKind::Named | SlotKind::Temp))
        {
            *candidate = to_u32(selected);
            selected += 1;
            if selected == limit {
                break;
            }
        }
    }
    if selected < 2 {
        return Ok(None);
    }

    let words = crate::arith::ceil_div_usize(selected, WIDTH);
    let bit = |id: usize| 1u64 << (id % WIDTH);
    let mut conflicts = guard_vec(with alloc = alloc { Vec::from_elem(0u64, selected * words) }, alloc);
    let mut rejected = [0u64; MAX_WORDS];
    let mut incoming = guard_vec(
        with alloc = alloc { Vec::from_elem(Scopes::default(), view.blocks() * words) },
        alloc,
    );
    let entry = incoming.get_mut(..words).ok_or_else(invalid)?;
    for scope in entry.iter_mut() {
        scope.closed = u64::MAX;
    }
    entry.last_mut().ok_or_else(invalid)?.closed >>= words * WIDTH - selected;
    let mut scratch = [Scopes::default(); MAX_WORDS];
    let state = scratch.get_mut(..words).ok_or_else(invalid)?;
    let mut work = guard_vec(with alloc = alloc { Vec::with_capacity(view.blocks()) }, alloc);
    with alloc = alloc { work.push(0u32); }
    while let Some(block) = work.pop() {
        let start = to_idx(block).checked_mul(words).ok_or_else(invalid)?;
        state.copy_from_slice(incoming.get(start..).and_then(|tail| tail.get(..words)).ok_or_else(invalid)?);
        for inst in view.block(Block(block)) {
            let op = view.op(inst);
            if matches!(op, Op::SlotLive | Op::SlotDead) {
                let id = *ids.get(to_idx(*view.data.get(inst).ok_or_else(invalid)?)).ok_or_else(invalid)?;
                if id != NONE {
                    let id = to_idx(id);
                    let row = conflicts.get_mut(id * words..(id + 1) * words).ok_or_else(invalid)?;
                    for (mask, scope) in row.iter_mut().zip(state.iter()) {
                        *mask |= scope.open;
                    }
                    *row.get_mut(id / WIDTH).ok_or_else(invalid)? &= !bit(id);
                    let scope = state.get_mut(id / WIDTH).ok_or_else(invalid)?;
                    if op == Op::SlotLive {
                        scope.open |= bit(id);
                        scope.closed &= !bit(id);
                    } else {
                        scope.closed |= bit(id);
                        scope.open &= !bit(id);
                    }
                }
            } else {
                let mut inspect = |value| -> Option<()> {
                    let slot = alias.slot_of_val(value);
                    if slot != NONE {
                        let id = *ids.get(to_idx(slot))?;
                        if id != NONE {
                            let id = to_idx(id);
                            let mask = rejected.get_mut(id / WIDTH)?;
                            *mask |= state.get(id / WIDTH)?.closed & bit(id);
                            // A larger backing slot must not turn a fault into a
                            // successful access. Require the original byte extent.
                            let size = i64::from(view.slots.get(to_idx(slot))?.size);
                            let fits = |offset: i64, width: i64| {
                                alias.resolve_slot_ptr_const(value, offset)
                                    .is_some_and(|(_, off)| off >= 0 && off <= size - width)
                            };
                            let bounded = if matches!(op, Op::Load | Op::Store) {
                                let mut operands = view.operands(inst);
                                let ty = if op == Op::Store {
                                    view.ty(operands.value())
                                } else {
                                    crate::Ty(*view.tys.get(inst)?)
                                };
                                let _ = operands.value();
                                let offset = i64::from(operands.offset());
                                ty.small_copy_bytes(view.head.ptr_bits).is_some_and(|width| fits(offset, width))
                            } else if matches!(op, Op::Memcpy | Op::Memmove | Op::Memset) {
                                let mut operands = view.operands(inst);
                                let _ = operands.value();
                                let _ = operands.value();
                                constant_of(&view, operands.value().0)
                                    .and_then(|n| i64::try_from(n).ok())
                                    .is_some_and(|width| fits(0, width))
                            } else {
                                true
                            };
                            if !bounded || view.flags(inst).contains(Flags::VOLATILE) {
                                *mask |= bit(id);
                            }
                        }
                    }
                    Some(())
                };
                let mut complete = true;
                for_each_use(&view, inst, |value| complete &= inspect(value).is_some());
                if !complete { return Err(invalid()); }
            }
        }
        let mut complete = true;
        for_each_succ(&view, block, |succ| {
            let Some(target) = to_idx(succ).checked_mul(words)
                .and_then(|start| incoming.get_mut(start..))
                .and_then(|tail| tail.get_mut(..words))
            else {
                complete = false;
                return;
            };
            let mut changed = false;
            for (dst, src) in target.iter_mut().zip(state.iter()) {
                let old = *dst;
                dst.open |= src.open;
                dst.closed |= src.closed;
                changed |= *dst != old;
            }
            if changed {
                with alloc = alloc { work.push(succ); }
            }
        });
        if !complete { return Err(invalid()); }
    }

    // A color's bit names its first slot. Keep the largest member in place
    // since growing an earlier slot could push an intervening aligned slot
    // across a padding boundary.
    // Verified slot alignments are exponents in 0..32.
    let mut colors = guard_vec(
        with alloc = alloc { Vec::from_elem(0u64, to_idx(u32::BITS) * words) },
        alloc,
    );
    let mut color_of = guard_vec(with alloc = alloc { Vec::from_elem(NONE, selected) }, alloc);
    let mut owner = guard_vec(with alloc = alloc { Vec::from_elem(0usize, selected) }, alloc);
    let mut merged = false;
    for (slot, &id) in ids.iter().enumerate() {
        if id == NONE {
            continue;
        }
        let id = to_idx(id);
        if *rejected.get(id / WIDTH).ok_or_else(invalid)? & bit(id) != 0 {
            continue;
        }
        // Markers record conflicts in just one direction. Read earlier
        // neighbors' colors and mirror this edge into each still uncolored
        // neighbor's row so it will see our color when its turn comes.
        let mut forbidden = [0u64; MAX_WORDS];
        for word in 0..words {
            let mut rest = *conflicts.get(id * words + word).ok_or_else(invalid)?;
            while rest != 0 {
                let other = word * WIDTH + to_idx(rest.trailing_zeros());
                let color = *color_of.get(other).ok_or_else(invalid)?;
                if color == NONE {
                    *conflicts.get_mut(other * words + id / WIDTH).ok_or_else(invalid)? |= bit(id);
                } else {
                    *forbidden.get_mut(to_idx(color) / WIDTH).ok_or_else(invalid)? |= bit(to_idx(color));
                }
                rest &= rest - 1;
            }
        }
        let row = view.slots.get(slot).ok_or_else(invalid)?;
        let start = usize::from(row.align) * words;
        let pool = colors.get_mut(start..start + words).ok_or_else(invalid)?;
        let mut group = id;
        for (word, (&available, &blocked)) in pool.iter().zip(forbidden.iter()).enumerate() {
            let free = available & !blocked;
            if free != 0 {
                group = word * WIDTH + to_idx(free.trailing_zeros());
                break;
            }
        }
        if group == id {
            *pool.get_mut(id / WIDTH).ok_or_else(invalid)? |= bit(id);
            *owner.get_mut(id).ok_or_else(invalid)? = slot;
        } else {
            merged = true;
        }
        *color_of.get_mut(id).ok_or_else(invalid)? = to_u32(group);
        let backing = owner.get_mut(group).ok_or_else(invalid)?;
        if row.size > view.slots.get(*backing).ok_or_else(invalid)?.size {
            *backing = slot;
        }
    }
    if !merged {
        return Ok(None);
    }

    // Only slot indices change. Preserve instruction ordinals, locations,
    // reference rows and control flow, including unreachable blocks.
    let mut out = view.to_func_in(alloc);
    out.slots.clear();
    let mut remap = guard_vec(with alloc = alloc { Vec::from_elem(NONE, view.slots.len()) }, alloc);
    for (slot, &row) in view.slots.iter().enumerate() {
        let id = *ids.get(slot).ok_or_else(invalid)?;
        if id != NONE {
            let group = *color_of.get(to_idx(id)).ok_or_else(invalid)?;
            if group != NONE && *owner.get(to_idx(group)).ok_or_else(invalid)? != slot {
                continue;
            }
        }
        let Ok(id) = u32::try_from(out.slots.len()) else { return Err(invalid()) };
        *remap.get_mut(slot).ok_or_else(invalid)? = id;
        out.slots.push(row);
    }
    // A backing slot may follow its aliases. Resolve them only after all
    // survivors have their final indices.
    for (slot, &row) in view.slots.iter().enumerate() {
        if *remap.get(slot).ok_or_else(invalid)? == NONE {
            let id = *ids.get(slot).ok_or_else(invalid)?;
            let group = *color_of.get(to_idx(id)).ok_or_else(invalid)?;
            let backing = *owner.get(to_idx(group)).ok_or_else(invalid)?;
            let mapped = *remap.get(backing).ok_or_else(invalid)?;
            *remap.get_mut(slot).ok_or_else(invalid)? = mapped;
            if SlotKind::from_byte(row.kind) == Some(SlotKind::Named) {
                out.slots.get_mut(to_idx(mapped)).ok_or_else(invalid)?.kind = row.kind;
            }
        }
    }
    for inst in 0..view.len() {
        if matches!(view.op(inst), Op::SlotAddr | Op::SlotLive | Op::SlotDead) {
            let slot = *view.data.get(inst).ok_or_else(invalid)?;
            *out.data.get_mut(inst).ok_or_else(invalid)? = *remap.get(to_idx(slot)).ok_or_else(invalid)?;
        }
    }
    for var in out.variables.iter_mut() {
        var.slot = *remap.get(to_idx(var.slot)).ok_or_else(invalid)?;
    }
    verify_in(out.view(), alloc)?;
    Ok(Some(out))
}

#[cfg(test)]
mod tests {
    use super::{NONE, color_stack};
    use crate::{
        simplify::sound_tests::{must_ok_msg, must_some_msg},
        BlockKind, Builder, Flags, Full, Op, Ty,
        builder::{MemAttrs, Param, Variadic},
        eval::{Outcome, Val, run_in},
        func::{Conv, SlotKind, VarRec},
    };

    #[test]
    fn reuse_across_words_respects_live_in_conflicts() {
        let alloc = blaze_own::testing::heap().alloc();
        // Exercise a partial final word, an exact word boundary, and a
        // reusable color whose own index lies beyond the first word.
        for (held, disjoint) in [(0u32, 80u32), (64, 64), (65, 128)] {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            let next = b.create_block(BlockKind::Normal);
            b.begin(entry);
            for _ in 0..held {
                let slot = b.slot(8, 3, SlotKind::Temp);
                b.slot_live(slot);
            }
            b.jump((next, &[]));
            b.begin(next);
            for _ in 0..disjoint {
                let slot = b.slot(8, 3, SlotKind::Temp);
                b.slot_live(slot);
                b.slot_dead(slot);
            }
            b.ret(&[]);
            let input = must_ok_msg(b.finish_checked(), "valid multiword scopes");
            let output = must_some_msg(
                must_ok_msg(color_stack(input.view(), alloc), "verified coloring"),
                "reuse disjoint slots",
            );
            assert_eq!(output.slots.len(), super::to_idx(held) + 1);
            let before = input.view();
            let after = output.view();
            for inst in 0..before.len() {
                if matches!(before.op(inst), Op::SlotLive | Op::SlotDead) {
                    assert_eq!(after.data[inst], before.data[inst].min(held));
                }
            }
        }
    }

    #[test]
    fn marker_order_can_reverse_slot_order_across_words() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let first = b.slot(8, 3, SlotKind::Temp);
        let second = b.slot(8, 3, SlotKind::Temp);
        b.slot_live(second);
        for _ in 0..63 {
            let slot = b.slot(8, 3, SlotKind::Temp);
            b.slot_live(slot);
            b.slot_dead(slot);
        }
        // Only this marker records their conflict. The greedy visit sees
        // first (candidate 64) before second (candidate 0).
        b.slot_live(first);
        b.ret(&[]);
        let input = must_ok_msg(b.finish_checked(), "valid reversed marker order");
        let output = must_some_msg(
            must_ok_msg(color_stack(input.view(), alloc), "verified coloring"),
            "reuse temporary storage",
        );
        assert_eq!(output.slots.len(), 2);
        let after = output.view();
        let mut lives = (0..after.len())
            .filter(|&inst| after.op(inst) == Op::SlotLive)
            .map(|inst| after.data[inst]);
        assert_eq!(lives.next(), Some(1));
        assert!(lives.all(|slot| slot == 0));
    }

    #[test]
    fn reuse_requires_disjoint_explicit_lifetimes() {
        let alloc = blaze_own::testing::heap().alloc();
        for (overlap, implicit) in [(false, false), (true, false), (false, true)] {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let word = Param::of(Ty::I64);
            let sig = b.sig(Conv::C, Variadic::No, &[word, word], &[word]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            let next = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let y = b.param(Ty::I64);
            // Growing the first slot would move the aligned slot from 64 to 128.
            b.slot(56, 3, SlotKind::Temp);
            let first = b.slot(8, 3, SlotKind::Named);
            b.slot(8, 6, SlotKind::Temp);
            let second = b.slot(16, 3, SlotKind::Temp);
            b.variable(VarRec { slot: first.0, scope: NONE, pointer: NONE, ..VarRec::default() });
            let attrs = MemAttrs::aligned(3);
            b.slot_live(first);
            let p = b.slot_addr(first);
            b.store(Flags::NONE, x, p, 0, attrs);
            let a = b.load(Ty::I64, Flags::NONE, p, 0, attrs);
            if !overlap {
                b.slot_dead(first);
            }
            b.jump((next, &[]));
            b.begin(next);
            if !implicit {
                b.slot_live(second);
            }
            let q = b.slot_addr(second);
            b.store(Flags::NONE, y, q, 0, attrs);
            if overlap {
                b.slot_dead(first);
            }
            let c = b.load(Ty::I64, Flags::NONE, q, 0, attrs);
            if implicit {
                // Both slots are candidates, but q was accessed before its marker.
                b.slot_live(second);
            }
            let sum = b.binary(Op::Add, Flags::NONE, a, c);
            b.ret(&[sum]);
            let input = must_ok_msg(b.finish_checked(), "valid stack slots");
            let result = must_ok_msg(color_stack(input.view(), alloc), "verified output");
            if overlap || implicit {
                assert!(result.is_none());
                continue;
            }
            let output = must_some_msg(result, "disjoint scopes share storage");
            assert_eq!(output.slots.len(), 3);
            assert_eq!(output.slots[1].align, 6);
            assert_eq!(output.slots[2].size, 16);
            assert_eq!(SlotKind::from_byte(output.slots[2].kind), Some(SlotKind::Named));
            assert_eq!(output.variables[0].slot, 2);
            let args = [Val::Int(3), Val::Int(11)];
            let before = must_ok_msg(run_in(input.view(), &args, 1000, alloc), "input");
            let after = must_ok_msg(run_in(output.view(), &args, 1000, alloc), "output");
            assert_eq!(before, after);
            assert!(matches!(after, Outcome::Returned(ref vals) if vals[..] == [Val::Int(14)]));
        }
    }
}
