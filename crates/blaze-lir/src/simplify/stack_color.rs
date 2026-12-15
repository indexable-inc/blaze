//! Reuse backing storage for explicitly scoped, nonescaping stack slots.
//! A marker resets the backing bytes, so even a redundant dead marker must
//! conflict with every other slot that could be live at that instruction.

use blaze_own::{Alloc, cap::Vec};

use super::{
    AliasAnalysis,
    dce::{NONE, for_each_use},
};
use crate::{Block, Func, Op, VerifyError, View, cfg::for_each_succ, func::SlotKind, guard_vec, verify_in};

const WIDTH: usize = u64::BITS as usize;

#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Scopes {
    open: u64,
    closed: u64,
}

/// Color up to one machine word of candidates in verified LIR. A slot must
/// be open on every path to an access. A conflict on any path forbids reuse.
/// Each block input can gain at most two bits per candidate, including on
/// back edges. Only changes enqueue work, independent of CFG layout.
pub fn color_stack<'a>(
    view: View<'_>,
    alloc: Alloc<'a>,
) -> Result<Option<Func<Alloc<'a>>>, VerifyError> {
    if view.slots.len() < 2 || !view.ops.contains(&(Op::SlotLive as u8)) {
        return Ok(None);
    }
    let alias = AliasAnalysis::analyze(&view, alloc);
    let mut bits = guard_vec(with alloc = alloc { Vec::from_elem(0u64, view.slots.len()) }, alloc);
    let mut selected = 0u64;
    for inst in 0..view.len() {
        if view.op(inst) != Op::SlotLive {
            continue;
        }
        let slot = view.data[inst];
        let row = view.slots[slot as usize];
        if bits[slot as usize] == 0 && row.size != 0 && alias.is_non_escaping(slot)
            && matches!(SlotKind::from_byte(row.kind), Some(SlotKind::Named | SlotKind::Temp))
        {
            let bit = 1u64 << selected.count_ones();
            bits[slot as usize] = bit;
            selected |= bit;
            if selected == u64::MAX {
                break;
            }
        }
    }
    if selected.count_ones() < 2 {
        return Ok(None);
    }

    let mut conflicts = [0u64; WIDTH];
    let mut rejected = 0u64;
    let mut incoming = guard_vec(with alloc = alloc { Vec::from_elem(Scopes::default(), view.blocks()) }, alloc);
    incoming[0].closed = selected;
    let mut work = guard_vec(with alloc = alloc { Vec::with_capacity(view.blocks()) }, alloc);
    with alloc = alloc { work.push(0u32); }
    while let Some(block) = work.pop() {
        let mut state = incoming[block as usize];
        for inst in view.block(Block(block)) {
            let op = view.op(inst);
            if matches!(op, Op::SlotLive | Op::SlotDead) {
                let bit = bits[view.data[inst] as usize];
                if bit != 0 {
                    conflicts[bit.trailing_zeros() as usize] |= state.open & !bit;
                    if op == Op::SlotLive {
                        state.open |= bit;
                        state.closed &= !bit;
                    } else {
                        state.closed |= bit;
                        state.open &= !bit;
                    }
                }
            } else {
                for_each_use(&view, inst, |value| {
                    let slot = alias.slot_of_val(value);
                    if slot != NONE {
                        rejected |= state.closed & bits[slot as usize];
                    }
                });
            }
        }
        for_each_succ(&view, block, |succ| {
            let row = &mut incoming[succ as usize];
            let old = *row;
            row.open |= state.open;
            row.closed |= state.closed;
            if *row != old {
                with alloc = alloc { work.push(succ); }
            }
        });
    }

    // Symmetrize once per distinct conflict. A color's bit names its first
    // slot. Keep the largest member in place: growing an earlier slot could
    // push an intervening aligned slot across a padding boundary.
    let mut neighbors = conflicts;
    for (id, &mask) in conflicts.iter().enumerate() {
        let mut rest = mask;
        while rest != 0 {
            neighbors[rest.trailing_zeros() as usize] |= 1u64 << id;
            rest &= rest - 1;
        }
    }
    // Verified slot alignments are exponents in 0..32.
    let mut colors = [0u64; u32::BITS as usize];
    let mut forbidden = [0u64; WIDTH];
    let mut color_of = [0usize; WIDTH];
    let mut owner = [0usize; WIDTH];
    let mut merged = false;
    for (slot, &bit) in bits.iter().enumerate() {
        if bit == 0 || rejected & bit != 0 {
            continue;
        }
        let id = bit.trailing_zeros() as usize;
        let pool = &mut colors[view.slots[slot].align as usize];
        let free = *pool & !forbidden[id];
        let color = if free == 0 {
            *pool |= bit;
            owner[id] = slot;
            bit
        } else {
            merged = true;
            free & free.wrapping_neg()
        };
        let group = color.trailing_zeros() as usize;
        color_of[id] = group;
        if view.slots[slot].size > view.slots[owner[group]].size {
            owner[group] = slot;
        }
        let mut rest = neighbors[id];
        while rest != 0 {
            forbidden[rest.trailing_zeros() as usize] |= color;
            rest &= rest - 1;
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
        let bit = bits[slot];
        if bit != 0 && rejected & bit == 0 && owner[color_of[bit.trailing_zeros() as usize]] != slot {
            continue;
        }
        remap[slot] = out.slots.len() as u32;
        out.slots.push(row);
    }
    // A backing slot may follow its aliases. Resolve them only after all
    // survivors have their final indices.
    for (slot, &row) in view.slots.iter().enumerate() {
        if remap[slot] == NONE {
            let backing = owner[color_of[bits[slot].trailing_zeros() as usize]];
            remap[slot] = remap[backing];
            if row.kind == SlotKind::Named as u8 {
                out.slots[remap[slot] as usize].kind = row.kind;
            }
        }
    }
    for inst in 0..view.len() {
        if matches!(view.op(inst), Op::SlotAddr | Op::SlotLive | Op::SlotDead) {
            out.data[inst] = remap[view.data[inst] as usize];
        }
    }
    for var in out.variables.iter_mut() {
        var.slot = remap[var.slot as usize];
    }
    verify_in(out.view(), alloc)?;
    Ok(Some(out))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        BlockKind, Builder, Flags, Full, Ty,
        builder::{MemAttrs, Param, Variadic},
        eval::{Outcome, Val, run_in},
        func::{Conv, VarRec},
    };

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
            let input = b.finish_checked().expect("valid stack slots");
            let result = color_stack(input.view(), alloc).expect("verified output");
            if overlap || implicit {
                assert!(result.is_none());
                continue;
            }
            let output = result.expect("disjoint scopes share storage");
            assert_eq!(output.slots.len(), 3);
            assert_eq!(output.slots[1].align, 6);
            assert_eq!(output.slots[2].size, 16);
            assert_eq!(output.slots[2].kind, SlotKind::Named as u8);
            assert_eq!(output.variables[0].slot, 2);
            let args = [Val::Int(3), Val::Int(11)];
            let before = run_in(input.view(), &args, 1000, alloc).expect("input");
            let after = run_in(output.view(), &args, 1000, alloc).expect("output");
            assert_eq!(before, after);
            assert!(matches!(after, Outcome::Returned(ref vals) if vals[..] == [Val::Int(14)]));
        }
    }
}
