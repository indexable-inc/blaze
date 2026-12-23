//! Reachability and expansion bounds for synchronous paths through the graph.

use alloc::{collections::BTreeSet, vec};

use super::{BlockId, SmCfg, Terminator};

/// The first block left `Open` that the emitted machine would run: reached from the entry or
/// from a suspension's resume (every resume is emitted) by branches, matches and gotos.
pub(super) fn open_block_reached(cfg: &SmCfg) -> Option<BlockId> {
    let mut seen = vec![false; cfg.blocks.len()];
    let mut todo = vec![cfg.entry];
    for bb in &cfg.blocks {
        if let Terminator::Suspend { resume, .. } = &bb.term {
            todo.push(*resume);
        }
    }
    while let Some(id) = todo.pop() {
        let Some(mark) = seen.get_mut(id.0) else { return Some(id) };
        if core::mem::replace(mark, true) {
            continue;
        }
        let Some(bb) = cfg.blocks.get(id.0) else { return Some(id) };
        match &bb.term {
            Terminator::Open => return Some(id),
            Terminator::Branch { then_bb, else_bb, .. } => todo.extend([*then_bb, *else_bb]),
            Terminator::Match { arms, .. } => todo.extend(arms.iter().map(|(_, bb)| *bb)),
            Terminator::Goto(to) => todo.push(*to),
            Terminator::Suspend { .. } | Terminator::Return(_) => {}
        }
    }
    None
}

/// Follow exactly the paths the inlining emitter will visit, stopping at
/// back-edges. Refuse unbounded recursion depth and superlinear duplication
/// before allocating output. A repeated node on the active path needs a label.
pub(super) fn emission_plan(cfg: &SmCfg) -> Option<BTreeSet<BlockId>> {
    let mut loops = BTreeSet::new();
    let mut active = BTreeSet::new();
    let mut pending = vec![(cfg.entry, false)];
    for bb in &cfg.blocks {
        if let Terminator::Suspend { resume, .. } = &bb.term {
            pending.push((*resume, false));
        }
    }
    let mut copies = vec![0usize; cfg.blocks.len()];
    while let Some((id, exiting)) = pending.pop() {
        if exiting {
            active.remove(&id);
        } else if !active.insert(id) {
            loops.insert(id);
        } else {
            let count = copies.get_mut(id.0)?;
            *count = count.checked_add(1)?;
            if *count > 32 || active.len() > 128 {
                return None;
            }
            pending.push((id, true));
            // Reverse the successors on the stack so traversal follows source order.
            match &cfg.blocks.get(id.0)?.term {
                Terminator::Branch { then_bb, else_bb, .. } => {
                    pending.push((*else_bb, false));
                    pending.push((*then_bb, false));
                }
                Terminator::Match { arms, .. } => {
                    pending.extend(arms.iter().rev().map(|(_, to)| (*to, false)));
                }
                Terminator::Goto(to) => pending.push((*to, false)),
                Terminator::Suspend { .. } | Terminator::Return(_) | Terminator::Open => {}
            }
        }
    }
    Some(loops)
}
