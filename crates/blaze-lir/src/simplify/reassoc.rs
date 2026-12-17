//! Shorten integer and verified associative call chains before instruction scheduling.
//! Only a tree's root can be observed outside it. Sink its pure single-use nodes
//! to that root so even leaves defined late in the block are available.

use core::alloc::Allocator;

use blaze_own::{Alloc, Erased, cap::Vec};

use super::{
    scratch_filled, scratch_vec,
    AlgebraicLawTable, SimplifyError,
    dce::{self, Item, NONE},
    op_latency_cycles, to_idx, to_u32,
};
use crate::{AlgebraicLaws, Block, Flags, Func, Op, Ty, View, cfg::CfgAnalysis, verify};

// Cap bitmask tracking to 64 carried parameters per block; beyond 64, extra
// carried edges safely fall back to pure local critical-path reassociation.
const MAX_CARRIED_BITS: usize = 64;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
    // Only candidates need their saturated use count. Once a chain is
    // selected, its leaf count can occupy the same space.
    Keep(u8),
    Root(u8),
    Inner,
    Omit,
    Alias(u32),
    Chain(u32),
}

#[derive(Clone, Copy)]
struct Node {
    depth: u64,
    role: Role,
}

const _: () = assert!(core::mem::size_of::<Role>() == 8);
const _: () = assert!(core::mem::size_of::<Node>() == 16);

// The first two words are operands for integer binaries and (reference,
// signature) for direct calls. Both must agree before joining call trees.
fn header(view: &View<'_>, i: usize) -> Option<[u32; 2]> {
    let pos = to_idx(*view.data.get(i)?);
    Some([*view.extra.get(pos)?, *view.extra.get(pos.checked_add(1)?)?])
}

fn pair(
    view: &View<'_>, i: usize, laws: AlgebraicLawTable<'_>,
) -> Option<([u32; 2], AlgebraicLaws, Option<u64>)> {
    if view.op(i) == Op::Call {
        let (spec, _, args) = laws.binary(view, i)?;
        let proof = spec.rewrite_laws();
        // A binary fold needs no permission to regroup a larger tree.
        return (proof.contains(AlgebraicLaws::ASSOCIATIVE)
            || proof.contains(AlgebraicLaws::COMMUTATIVE)
            || proof.contains(AlgebraicLaws::IDEMPOTENT)
            || proof.contains(AlgebraicLaws::LEFT_IDENTITY)
            || proof.contains(AlgebraicLaws::RIGHT_IDENTITY))
            .then_some((args, proof, spec.identity_const()));
    }
    // NSW/NUW on Add and DISJOINT on Or would make a different intermediate
    // subject to the original promise. Min/max signedness is part of the opcode.
    let ty = Ty(*view.tys.get(i)?);
    if !matches!(view.op(i), Op::Add | Op::And | Op::Or | Op::Xor | Op::Smin | Op::Smax | Op::Umin | Op::Umax)
        || view.flags(i) != Flags::NONE || !ty.is_scalar() || !ty.is_int()
    {
        return None;
    }
    let args = header(view, i)?;
    args.iter().all(|&v| {
        view.tys.get(to_idx(v)) == Some(&ty.0) && !matches!(view.op(to_idx(v)), Op::Iconst | Op::IconstWide)
    }).then_some((args, AlgebraicLaws::NONE, None))
}

// Match the e-graph's raw constant bits, including the sign bit of float zero.
fn constant_bits(view: &View<'_>, value: u32) -> Option<u128> {
    let i = to_idx(value);
    if view.op(i) == Op::Fconst {
        return Some(u128::from(view.operands(i).imm()));
    }
    if view.op(i) == Op::FconstWide {
        let width = Ty(*view.tys.get(i)?).bits(view.head.ptr_bits);
        return Some(crate::arith::wide_value(view.operands(i).constant(), width));
    }
    dce::constant_of(view, value)
}

fn needs_call_plan([a, b]: [u32; 2], proof: AlgebraicLaws) -> bool {
    (a > b && proof.contains(AlgebraicLaws::COMMUTATIVE))
        || proof.contains(AlgebraicLaws::LEFT_IDENTITY)
        || proof.contains(AlgebraicLaws::RIGHT_IDENTITY)
        || (a == b && proof.contains(AlgebraicLaws::IDEMPOTENT))
}

// A left identity needs a successor, a right identity a retained predecessor.
// This also keeps one value when every operand is an identity. Compare with
// the last retained leaf so removing an identity can expose a duplicate.
fn normalize_call(
    view: &View<'_>, tree: &mut [u32], proof: AlgebraicLaws, identity: Option<u64>,
) -> Option<usize> {
    let has_left = proof.contains(AlgebraicLaws::LEFT_IDENTITY);
    let has_right = proof.contains(AlgebraicLaws::RIGHT_IDENTITY);
    let idem = proof.contains(AlgebraicLaws::IDEMPOTENT);
    let ordered_band = idem && !proof.contains(AlgebraicLaws::COMMUTATIVE);
    let mut kept = 0;
    let mut previous = None;
    for index in 0..tree.len() {
        let value = *tree.get(index)?;
        if ((has_left && index + 1 < tree.len()) || (has_right && kept > 0))
            && identity.is_some_and(|e| constant_bits(view, value) == Some(u128::from(e)))
        {
            continue;
        }
        if idem && previous == Some(value) {
            continue;
        }
        *tree.get_mut(kept)? = value;
        previous = Some(value);
        kept += 1;
        // Bound the suffix A·A checks to constant work per leaf. Dropping
        // the second A preserves the last value and restores a prefix
        // already checked for short repetitions.
        if ordered_band {
            for width in 2..=(kept / 2).min(8) {
                let mid = kept - width;
                if tree.get(mid - width..mid)? == tree.get(mid..kept)? {
                    kept = mid;
                    break;
                }
            }
        }
    }
    Some(kept)
}

/// Stable order for equal-depth leaves. Bound the tiny-tree insertion sort,
/// then use one counting pass per key byte, reusing the DFS stack as scratch.
fn order(leaves: &mut [u32], scratch: &mut Vec<u32>, depth: impl Fn(u32) -> u64) -> Option<()> using alloc: Alloc<'_> {
    if leaves.len() <= 16 {
        for i in 1..leaves.len() {
            let mut j = i;
            while j > 0 && depth(*leaves.get(j - 1)?) > depth(*leaves.get(j)?) {
                leaves.swap(j - 1, j);
                j -= 1;
            }
        }
        return Some(());
    }
    scratch.resize(leaves.len(), 0);
    for byte in 0..8 {
        let digit = |v| depth(v).to_le_bytes().get(byte).copied().map(usize::from);
        let mut offsets = [0usize; 256];
        for &v in leaves.iter() {
            *offsets.get_mut(digit(v)?)? += 1;
        }
        let mut base = 0;
        for offset in &mut offsets {
            let count = *offset;
            *offset = base;
            base += count;
        }
        for &v in leaves.iter() {
            let slot = offsets.get_mut(digit(v)?)?;
            *scratch.get_mut(*slot)? = v;
            *slot += 1;
        }
        leaves.copy_from_slice(scratch.as_slice());
    }
    scratch.clear();
    Some(())
}

// Only add an alias if its target chain terminates without visiting the root.
fn can_alias(nodes: &mut [Node], root: usize, mut target: u32) -> Option<Option<u32>> {
    for _ in 0..nodes.len() {
        let j = to_idx(target);
        if j == root {
            return Some(None);
        }
        let Role::Alias(next) = nodes.get(j)?.role else { return Some(Some(target)) };
        if to_idx(next) == root {
            return Some(None);
        }
        let Role::Alias(grand) = nodes.get(to_idx(next))?.role else { return Some(Some(next)) };
        nodes.get_mut(j)?.role = Role::Alias(grand);
        target = grand;
    }
    Some(None)
}

fn plan(
    view: &View<'_>, laws: AlgebraicLawTable<'_>, rpo: &[u32],
    nodes: &mut [Node], leaves: &mut Vec<u32>, leaf_starts: &mut [usize],
) -> Option<()> using alloc: Alloc<'_> {
    let mut stack = scratch_vec(0, alloc);
    let mut inner = scratch_vec(0, alloc);
    let mut carried: crate::GuardedVec<'_, (u32, u32)> = scratch_vec(0, alloc);
    let mut dep_mask: crate::GuardedVec<'_, u64> = scratch_vec(0, alloc);
    // Visit dominators before their consumers. Unreachable blocks stay Keep.
    for &b in rpo {
        // Emission visits blocks in layout order, so each needs its own leaf offset.
        *leaf_starts.get_mut(to_idx(b))? = leaves.len();
        let range = view.block(Block(b));
        let mut has_tree = false;
        for i in range.clone() {
            if let Some((args, proof, _)) = pair(view, i, laws) {
                let node = nodes.get_mut(i)?;
                let Role::Keep(uses) = node.role else { return None };
                node.role = Role::Root(uses);
                has_tree |= needs_call_plan(args, proof);
                for v in args {
                    let j = to_idx(v);
                    let role = nodes.get(j)?.role;
                    // A predecessor fold can expose equal or reordered call operands.
                    if view.op(i) == Op::Call && matches!(role, Role::Alias(_)) {
                        has_tree = true;
                    }
                    if j >= range.start && j < i && role == Role::Root(1)
                        && view.op(j) == view.op(i)
                        && (view.op(i) != Op::Call || (header(view, i)? == header(view, j)?
                            && proof.contains(AlgebraicLaws::ASSOCIATIVE)))
                    {
                        nodes.get_mut(j)?.role = Role::Inner;
                        has_tree = true;
                    }
                }
            }
        }
        if !has_tree {
            continue;
        }

        // Values this block passes to a block parameter (`arg != param`): if `param`
        // appears in `arg`'s tree, SSA dominance implies `edge.block` dominates `b`,
        // so the edge is a true loop-carried recurrence without a separate CFG DFS.
        carried.clear();
        dce::each(view, view.terminator(Block(b)), |item| {
            if let Item::Edge(dce::Edge { block, args: Some((pos, n)), .. }) = item {
                let start = view.block(Block(block)).start;
                for k in 0..n {
                    let Some(&arg) = view.extra.get(pos.saturating_add(k)) else { return };
                    let param = to_u32(start + k);
                    if arg != param && carried.len() < MAX_CARRIED_BITS {
                        carried.push((arg, param));
                    }
                }
            }
        });
        let has_carried = !carried.is_empty();
        if has_carried {
            if dep_mask.len() < view.len() {
                dep_mask.resize(view.len(), 0);
            }
            for (ci, &(_, param)) in carried.iter().enumerate() {
                *dep_mask.get_mut(to_idx(param))? |= 1u64 << ci;
            }
        }

        for i in range.clone() {
            let depth = |v: u32| {
                let j = to_idx(v);
                if range.contains(&j) { nodes.get(j).map_or(0, |n| n.depth) } else { 0 }
            };
            let mut ready = 0u64;
            let mut dm_val = 0u64;
            dce::for_each_operand_use(view, i, |v| {
                ready = ready.max(depth(v));
                if has_carried {
                    dm_val |= dep_mask.get(to_idx(v)).copied().unwrap_or(u64::MAX);
                }
            });
            if has_carried {
                *dep_mask.get_mut(i)? |= dm_val;
            }
            let latency = u64::from(op_latency_cycles(view.op(i)));
            let original = ready + latency;
            let Role::Root(uses) = nodes.get(i)?.role else {
                nodes.get_mut(i)?.depth = original;
                continue;
            };
            let (args, proof, identity) = pair(view, i, laws)?;
            // A preceding fold can expose equal operands or change their order.
            if !needs_call_plan(args, proof) && !args.iter().any(|&v| {
                nodes.get(to_idx(v)).is_some_and(|n| n.role == Role::Inner
                    || (view.op(i) == Op::Call && matches!(n.role, Role::Alias(_))))
            }) {
                nodes.get_mut(i)?.depth = original;
                continue;
            }

            // Each inner node belongs to exactly one such walk. Preserve left-to-right
            // order before sorting so the result is deterministic on ties.
            let start = leaves.len();
            inner.clear();
            stack.push(to_u32(i));
            while let Some(v) = stack.pop() {
                let j = to_idx(v);
                if j == i || nodes.get(j)?.role == Role::Inner {
                    if j != i {
                        inner.push(j);
                    }
                    let [a, b] = if j == i { args } else { pair(view, j, laws)?.0 };
                    stack.push(b);
                    stack.push(a);
                } else if let Role::Alias(target) = nodes.get(j)?.role {
                    leaves.push(target);
                } else {
                    leaves.push(v);
                }
            }
            let tree = leaves.get_mut(start..)?;
            if view.op(i) == Op::Call {
                // Surviving SSA definitions keep their relative order under
                // renumbering. Never apply the integer recurrence rotation to
                // an ordered semigroup.
                if proof.contains(AlgebraicLaws::COMMUTATIVE) {
                    order(tree, &mut stack, u64::from)?;
                }
                if proof.contains(AlgebraicLaws::IDEMPOTENT)
                    || proof.contains(AlgebraicLaws::LEFT_IDENTITY)
                    || proof.contains(AlgebraicLaws::RIGHT_IDENTITY)
                {
                    let kept = normalize_call(view, tree, proof, identity)?;
                    leaves.truncate(start + kept);
                }
                let tree = leaves.get(start..)?;
                let replacement = if let [value] = tree {
                    let depth = depth(*value);
                    let Some(root) = can_alias(nodes, i, *value)? else {
                        *nodes.get_mut(i)? = Node { depth: original, role: Role::Keep(uses) };
                        leaves.truncate(start);
                        continue;
                    };
                    let alias = Node { depth, role: Role::Alias(root) };
                    leaves.truncate(start);
                    alias
                } else {
                    if matches_call_tree(view, nodes, to_u32(i), tree)? {
                        nodes.get_mut(i)?.depth = original;
                        leaves.truncate(start);
                        continue;
                    }
                    let Ok(count) = u32::try_from(tree.len()) else { return None };
                    let levels = u32::BITS - count.checked_sub(1)?.leading_zeros();
                    let bound = tree.iter().copied().map(depth).max()? + u64::from(levels) * latency;
                    Node { depth: bound, role: Role::Chain(count) }
                };
                *nodes.get_mut(i)? = replacement;
                for &j in inner.iter() {
                    nodes.get_mut(j)?.role = Role::Omit;
                }
                continue;
            }
            order(tree, &mut stack, &depth)?;
            let (&head, tail) = tree.split_first()?;
            let best = tail.iter().fold(depth(head), |d, &v| d.max(depth(v)) + latency);
            let root = to_u32(i);
            // Only force a loop-carried leaf last when it occurs uniquely AND no
            // other leaf in this tree transitively depends on `p` (e.g.
            // `late = final_round(p); ((p + k) + e) + late` must keep `late` last).
            let back = if has_carried {
                carried.iter().enumerate().filter(|(_, pair)| pair.0 == root).find_map(|(ci, &(_, p))| {
                    let bit = 1u64 << ci;
                    if tree.contains(&p) {
                        if tree.iter().filter(|&&l| l == p).count() != 1 {
                            return None;
                        }
                        if tree.iter().any(|&l| l != p && (dep_mask.get(to_idx(l)).copied().unwrap_or(u64::MAX) & bit) != 0) {
                            return None;
                        }
                        return Some(p);
                    }
                    let mut derived = tree.iter().copied().filter(|&l| (dep_mask.get(to_idx(l)).copied().unwrap_or(u64::MAX) & bit) != 0);
                    match (derived.next(), derived.next()) {
                        (Some(only), None) => Some(only),
                        (None, None) | (None, Some(_)) | (Some(_), Some(_)) => None,
                    }
                })
            } else {
                None
            };

            let (rewrite, new_depth) = if let Some(p) = back {
                let pos = tree.iter().position(|&l| l == p)?;
                tree.get_mut(pos..)?.rotate_left(1);
                let (_, rest) = tree.split_last()?;
                let (&head, tail) = rest.split_first()?;
                let rest_cost = tail.iter().fold(depth(head), |d, &v| d.max(depth(v)) + latency);
                let [a, b] = args;
                if a == p || b == p {
                    let other = if a == p { b } else { a };
                    if rest_cost < depth(other) {
                        (true, rest_cost.max(depth(p)) + latency)
                    } else {
                        (false, original)
                    }
                } else {
                    (true, rest_cost.max(depth(p)) + latency)
                }
            } else if best < original {
                (true, best)
            } else {
                (false, original)
            };

            if rewrite {
                nodes.get_mut(i)?.depth = new_depth;
                let Ok(count) = u32::try_from(tree.len()) else { return None };
                nodes.get_mut(i)?.role = Role::Chain(count);
                for &j in inner.iter() {
                    nodes.get_mut(j)?.role = Role::Omit;
                }
            } else {
                nodes.get_mut(i)?.depth = original;
                leaves.truncate(start);
            }
        }

        if has_carried {
            for &(_, param) in carried.iter() {
                *dep_mask.get_mut(to_idx(param))? = 0;
            }
            for i in range {
                *dep_mask.get_mut(i)? = 0;
            }
        }
    }
    Some(())
}

// Compare against the emitter's midpoint splits, including odd-sized
// subtrees. Only single-use nodes selected by this walk may be expanded.
fn matches_call_tree(view: &View<'_>, nodes: &[Node], value: u32, tree: &[u32]) -> Option<bool> {
    if let [leaf] = tree {
        return Some(*leaf == value);
    }
    let i = to_idx(value);
    if tree.is_empty() || view.op(i) != Op::Call {
        return Some(false);
    }
    let at = to_idx(*view.data.get(i)?);
    let &[_, _, 2, left, right, ..] = view.extra.get(at..)? else { return None };
    let mid = tree.len() / 2;
    for (child, part) in [(left, tree.get(..mid)?), (right, tree.get(mid..)?)] {
        if (part.len() > 1 && nodes.get(to_idx(child))?.role != Role::Inner)
            || !matches_call_tree(view, nodes, child, part)?
        {
            return Some(false);
        }
    }
    Some(true)
}

// Each split halves the contiguous range (at most 32 splits for u32
// instruction indices). Postorder puts every definition before its use.
fn emit_call_tree<A: Allocator>(
    view: &View<'_>, root: usize, tree: &[u32], map: &[u32], out: &mut Func<A>,
) -> Option<u32> {
    if let [leaf] = tree {
        return map.get(to_idx(*leaf)).copied();
    }
    if tree.is_empty() {
        return None;
    }
    let mid = tree.len() / 2;
    let a = emit_call_tree(view, root, tree.get(..mid)?, map, out)?;
    let b = emit_call_tree(view, root, tree.get(mid..)?, map, out)?;
    let [callee, sig] = header(view, root)?;
    let start = to_u32(out.extra.len());
    out.extra.extend_from_slice(&[callee, sig, 2, a, b]);
    Some(dce::push_inst_at(
        out, Op::Call, view.flags(root), Ty(*view.tys.get(root)?), start,
        *view.attrs.get(root)?, *view.locs.get(root)?,
    ))
}

pub(super) fn try_reassociate<A: Allocator + Copy>(
    view: View<'_>, alloc: A,
) -> Result<Option<(Func<A>, u32)>, SimplifyError> {
    try_reassociate_with_laws(view, AlgebraicLawTable::EMPTY, alloc)
}

/// Returns the rewritten function and number of chain instructions, or no
/// allocation for output columns when there is no candidate.
pub(super) fn try_reassociate_with_laws<A: Allocator + Copy>(
    view: View<'_>, laws: AlgebraicLawTable<'_>, alloc: A,
) -> Result<Option<(Func<A>, u32)>, SimplifyError> {
    verify::verify_in(view, alloc).map_err(SimplifyError::Verify)?;
    if !laws.is_empty() && super::aegraph::unstable_values(&view) {
        return Ok(None);
    }
    // Reject the common no-tree case before allocating the tree planner's columns.
    if !(0..view.len()).any(|i| {
        pair(&view, i, laws).is_some_and(|(args, proof, _)| {
            needs_call_plan(args, proof)
                || args.into_iter().any(|v| view.op(to_idx(v)) == view.op(i))
        })
    }) {
        return Ok(None);
    }
    let init = Node { depth: 0, role: Role::Keep(0) };
    let heap = Erased::new(alloc);
    let scratch = heap.handle();
    let mut nodes = scratch_filled(view.len(), init, scratch);
    for i in 0..view.len() {
        dce::for_each_use(&view, i, |v| {
            let Some(n) = nodes.get_mut(to_idx(v)) else { return };
            if let Role::Keep(uses) = &mut n.role {
                *uses = uses.saturating_add(1);
            }
        });
    }
    let mut leaves = scratch_vec(0, scratch);
    let mut leaf_starts = scratch_filled(view.blocks(), 0usize, scratch);
    let invalid = || SimplifyError::Refused { inst: 0, what: "invalid reassociation tree" };
    {
        let cfg = CfgAnalysis::build(&view, alloc);
        with alloc = scratch {
            plan(&view, laws, &cfg.rpo, &mut nodes, &mut leaves, &mut leaf_starts)
        }.ok_or_else(invalid)?;
    }
    if leaves.is_empty() && !nodes.iter().any(|n| matches!(n.role, Role::Alias(_))) {
        return Ok(None);
    }

    // Pre-number all surviving definitions, including forward references in
    // non-RPO layouts. An alias emits no instruction, even at a block start.
    let mut map = scratch_filled(view.len(), NONE, scratch);
    let mut next = 0;
    let mut changed = 0;
    let mut aliases = 0usize;
    for (i, node) in nodes.iter().enumerate() {
        match node.role {
            Role::Omit => continue,
            Role::Alias(_) => {
                aliases += 1;
                changed += 1;
                continue;
            }
            Role::Chain(n) => {
                let emitted = to_idx(n) - 1;
                changed += emitted;
                next += emitted;
            }
            Role::Keep(_) | Role::Root(_) | Role::Inner => next += 1,
        }
        *map.get_mut(i).ok_or_else(invalid)? = to_u32(next - 1);
    }
    // Compress each unresolved path into the final SSA map. Each alias can
    // consume fuel only once, so cycles fail closed.
    if aliases != 0 {
        for (i, node) in nodes.iter().enumerate() {
            if !matches!(node.role, Role::Alias(_)) {
                continue;
            }
            let mut target = i;
            while *map.get(target).ok_or_else(invalid)? == NONE {
                let Role::Alias(v) = nodes.get(target).ok_or_else(invalid)?.role else {
                    return Err(invalid());
                };
                aliases = aliases.checked_sub(1).ok_or_else(invalid)?;
                target = to_idx(v);
            }
            let resolved = *map.get(target).ok_or_else(invalid)?;
            let mut at = i;
            while at != target {
                let Role::Alias(v) = nodes.get(at).ok_or_else(invalid)?.role else {
                    return Err(invalid());
                };
                *map.get_mut(at).ok_or_else(invalid)? = resolved;
                at = to_idx(v);
            }
        }
    }
    let mut out = view.to_func_in(alloc);
    dce::clear_code_columns(&mut out);
    out.block_kinds.extend_from_slice(view.block_kinds);
    let mut pos = 0usize;
    for (i, node) in nodes.iter().enumerate() {
        if view.block_starts.get(out.block_starts.len()) == Some(&to_u32(i)) {
            pos = *leaf_starts.get(out.block_starts.len()).ok_or_else(invalid)?;
            out.block_starts.push(to_u32(out.ops.len()));
        }
        match node.role {
            Role::Omit | Role::Alias(_) => continue,
            Role::Chain(n) => {
                let end = pos.checked_add(to_idx(n)).ok_or_else(invalid)?;
                let tree = leaves.get(pos..end).ok_or_else(invalid)?;
                pos = end;
                if view.op(i) == Op::Call {
                    emit_call_tree(&view, i, tree, &map, &mut out).ok_or_else(invalid)?;
                    continue;
                }
                let (&first, tail) = tree.split_first().ok_or_else(invalid)?;
                let mut acc = *map.get(to_idx(first)).ok_or_else(invalid)?;
                for &v in tail {
                    acc = dce::push_bin_at(
                        &mut out, view.op(i), Flags::NONE, Ty(*view.tys.get(i).ok_or_else(invalid)?),
                        acc, *map.get(to_idx(v)).ok_or_else(invalid)?, *view.locs.get(i).ok_or_else(invalid)?,
                    );
                }
            }
            Role::Keep(_) | Role::Root(_) | Role::Inner => {
                dce::copy_remapped_checked(&view, i, &map, None, &mut out)?;
            }
        }
    }
    verify::verify_in(out.view(), out.allocator()).map_err(SimplifyError::Verify)?;
    Ok(Some((out, to_u32(changed))))
}

/// Shorten integer dependence chains without any external call proofs.
pub fn reassociate<A: Allocator + Copy>(view: View<'_>, alloc: A) -> Result<Func<A>, SimplifyError> {
    reassociate_with_laws(view, AlgebraicLawTable::EMPTY, alloc)
}

/// Also balance pure associative calls, sorting leaves only when commutative.
pub fn reassociate_with_laws<A: Allocator + Copy>(
    view: View<'_>, laws: AlgebraicLawTable<'_>, alloc: A,
) -> Result<Func<A>, SimplifyError> {
    Ok(try_reassociate_with_laws(view, laws, alloc)?.map_or_else(|| view.to_func_in(alloc), |(func, _)| func))
}
