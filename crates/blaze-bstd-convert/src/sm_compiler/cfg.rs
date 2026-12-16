//! Reachability and expansion bounds for synchronous paths through the graph.

use alloc::{collections::BTreeSet, vec, vec::Vec};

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
        if core::mem::replace(&mut seen[id.0], true) {
            continue;
        }
        match &cfg.blocks[id.0].term {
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
    let mut next = Vec::new();
    while let Some((id, exiting)) = pending.pop() {
        if exiting {
            active.remove(&id);
        } else if !active.insert(id) {
            loops.insert(id);
        } else {
            copies[id.0] += 1;
            if copies[id.0] > 32 || active.len() > 128 {
                return None;
            }
            pending.push((id, true));
            push_sync_succs(&cfg.blocks[id.0].term, &mut next);
            pending.extend(next.drain(..).map(|to| (to, false)));
        }
    }
    Some(loops)
}

fn push_sync_succs(term: &Terminator, stack: &mut Vec<BlockId>) {
    match term {
        Terminator::Branch { then_bb, else_bb, .. } => {
            stack.push(*then_bb);
            stack.push(*else_bb);
        }
        Terminator::Match { arms, .. } => {
            for (_, b) in arms {
                stack.push(*b);
            }
        }
        Terminator::Goto(b) => stack.push(*b),
        Terminator::Suspend { .. } | Terminator::Return(_) | Terminator::Open => {}
    }
}
