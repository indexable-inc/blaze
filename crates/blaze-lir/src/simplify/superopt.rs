//! Bounded AArch64 E-Graph Equality-Saturation Superoptimizer (`blaze_lir::superopt`).
//!
//! Unlike the single-pass `aegraph` (designed for microsecond compile times on every function),
//! this pass runs **bounded multi-round equality saturation** over pure scalar integer DAGs
//! (typically PGO-gated to the hottest ~1–2% of functions/loops or release `blaze export`),
//! then extracts the minimum-cost DAG under an explicit AArch64 microarchitectural cost model
//! (`AppleSilicon` / `NeoverseV2`) that accounts for:
//!
//! - Fused `madd`/`msub` (`add(mul(a, b), c)`, `sub(c, mul(a, b))`)
//! - Fused shifted-register ALU (`add/sub lsl #k`, `add lsr #k`)
//! - Fused bitwise-not ALU (`bic`, `orn`, `eon`)
//! - Shift-add constant-multiply synthesis (`x * 3`, `x * 5`, `x * 7`, `x * 9`, `x * 10`, ...)
//! - Distributivity / common-factor extraction (`a*c + b*c -> (a+b)*c`, `(a<<k) + (b<<k) -> (a+b)<<k`)
//! - De Morgan reductions (`(!a) & (!b) -> !(a | b)`) and associative constant folding
//!
//! Pure sans-IO, `#![forbid(unsafe_code)]`, deterministic (Rule 25), explicit allocator only.

use core::alloc::Allocator;

use blaze_hash::{FixedState, Map, MapOpts};
use blaze_own::Alloc;

use super::{
    scratch_filled, scratch_vec,
    SimplifyError,
    mach_egraph::{EClass, UnionFind, reindex},
    dce::{NONE, apply_source_fixups, copy_with_source_fixups, dead},
    at, idx_or_zero as to_idx, set_at, to_u32, trunc_u32, trunc_u64,
};
use crate::{
    GuardedVec,
    Block, Flags, Func, Op, Ty, View,
    arith::{binary, iconst_value, sext, unary, wide_value},
    verify,
};

/// Target CPU microarchitecture for superoptimizer cost-model extraction.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AArch64MicroArch {
    /// Apple M-series (wide OOO, 3-cycle `mul`/`madd`, 1-cycle fused shifted ALU & `bic`/`orn`/`eon`).
    AppleSilicon,
    /// Arm Neoverse V2 / V3 (AWS Graviton 4/5: slightly higher multiply/shift latency weighting).
    NeoverseV2,
    /// AMD Zen 4/5 / Intel x86-64-v3 (1-cycle 3-operand `lea [a + b*{1,2,4,8}]`, BMI1 `andn`, 3-cycle `imul`).
    X86_64Zen5,
}

/// Options for [`superopt_a64`] (rule `options-struct`: single plain struct with explicit knobs).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SuperoptOpts {
    pub microarch: AArch64MicroArch,
    /// Maximum equality-saturation rounds per basic block.
    pub max_iters: u32,
    /// Hard upper bound on total e-nodes per basic block (guarantees bounded progress, rule 18).
    pub max_enodes: u32,
    /// When `true`, only superoptimize blocks for which `is_hot(block_idx)` returns `true`.
    pub hot_only: bool,
}

impl SuperoptOpts {
    /// Default release/export superoptimizer configuration for Apple Silicon.
    pub const fn apple_silicon() -> Self {
        Self {
            microarch: AArch64MicroArch::AppleSilicon,
            max_iters: 4,
            max_enodes: 1024,
            hot_only: false,
        }
    }

    /// Default release/export superoptimizer configuration for Graviton 4/5 (Neoverse V2/V3).
    pub const fn neoverse_v2() -> Self {
        Self {
            microarch: AArch64MicroArch::NeoverseV2,
            max_iters: 4,
            max_enodes: 1024,
            hot_only: false,
        }
    }

    /// Default release/export superoptimizer configuration for x86-64 (EPYC Zen 5 / x86-64-v3).
    pub const fn x86_64_zen5() -> Self {
        Self {
            microarch: AArch64MicroArch::X86_64Zen5,
            max_iters: 4,
            max_enodes: 1024,
            hot_only: false,
        }
    }
}

/// Telemetry returned by [`superopt_a64`].
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct SuperoptStats {
    pub blocks_superopted: u32,
    pub enodes_explored: u32,
    pub rewrites_applied: u32,
    /// Sum of estimated AArch64 tenths-of-cycle cost across rewritten roots before extraction.
    pub cost_before: u32,
    /// Sum of estimated AArch64 tenths-of-cycle cost across rewritten roots after extraction.
    pub cost_after: u32,
}

/// Output of [`superopt_a64`]: verified LIR function plus superoptimization telemetry.
#[derive(Debug)]
pub struct SuperoptOutput<A: Allocator> {
    pub func: Func<A>,
    pub stats: SuperoptStats,
}

type EId = u32;

// Only these binary operations can enter the graph. Costing and rewriting
// both match this closed set, including when a new operation is added.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Bin {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
    Shl,
    Lshr,
    Ashr,
}

impl Bin {
    fn op(self) -> Op {
        match self {
            Bin::Add => Op::Add,
            Bin::Sub => Op::Sub,
            Bin::Mul => Op::Mul,
            Bin::And => Op::And,
            Bin::Or => Op::Or,
            Bin::Xor => Op::Xor,
            Bin::Shl => Op::Shl,
            Bin::Lshr => Op::Lshr,
            Bin::Ashr => Op::Ashr,
        }
    }
}

enum PureOp {
    Iconst,
    IconstWide,
    Unary(Op),
    Binary(Bin),
}

/// One pure scalar integer e-node inside a single basic block's e-graph.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum ENode {
    /// Opaque external value (defined outside the block or by a non-pure op), holding its original LIR inst id.
    Var(u32),
    /// Known integer constant (masked to the class's bit width).
    Const(u64),
    /// Unary pure op (`Neg`, `Not`).
    Unary(Op, EId),
    /// Binary pure op (`Add`, `Sub`, `Mul`, `And`, `Or`, `Xor`, `Shl`, `Lshr`, `Ashr`).
    Binary(Bin, EId, EId),
}

impl ENode {
    #[inline]
    fn canonicalize(self, uf: &mut UnionFind<'_>) -> Self {
        match self {
            ENode::Var(v) => ENode::Var(v),
            ENode::Const(c) => ENode::Const(c),
            ENode::Unary(op, a) => ENode::Unary(op, uf.find(a)),
            ENode::Binary(op, a, b) => {
                let fa = uf.find(a);
                let fb = uf.find(b);
                if matches!(op, Bin::Add | Bin::Mul | Bin::And | Bin::Or | Bin::Xor) && fa > fb {
                    ENode::Binary(op, fb, fa)
                } else {
                    ENode::Binary(op, fa, fb)
                }
            }
        }
    }
}

struct EGraph<'a, A: Allocator> {
    uf: UnionFind<'a>,
    classes: GuardedVec<'a, EClass<'a, ENode>>,
    owners: Map<(Ty, ENode), EId, FixedState, A>,
    total_nodes: u32,
    max_nodes: u32,
}

impl<'a, A: Allocator + Copy> EGraph<'a, A> {
    fn new(max_nodes: u32, alloc: A, scratch: Alloc<'a>) -> Self {
        Self {
            uf: UnionFind::new(64, scratch),
            classes: scratch_vec(64, scratch),
            owners: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(64) }),
            total_nodes: 0,
            max_nodes,
        }
    }

    #[inline]
    fn at_budget(&self) -> bool {
        self.total_nodes >= self.max_nodes
    }

    /// Looks up or inserts `node` of scalar type `ty` (`bits` wide), returning its canonical class id.
    fn add(&mut self, node: ENode, ty: Ty, bits: u32) -> Option<EId> {
        let canon = node.canonicalize(&mut self.uf);
        if let Some(&id) = self.owners.get(&(ty, canon)) {
            return Some(self.uf.find(id));
        }
        if self.total_nodes >= self.max_nodes {
            return None;
        }
        let id = self.uf.make_set();
        let mut nodes = scratch_vec(4, self.classes.1);
        nodes.push(canon);
        self.owners.insert((ty, canon), id);
        let const_val = match canon {
            ENode::Const(c) => Some(c),
            ENode::Var(..) | ENode::Unary(..) | ENode::Binary(..) => None,
        };
        self.classes.push(EClass { ty, bits, nodes, const_val });
        self.total_nodes += 1;
        Some(id)
    }

    /// Merges two e-classes of the same type, returning `true` if a merge occurred.
    fn union(&mut self, a: EId, b: EId) -> bool {
        let ra = self.uf.find(a);
        let rb = self.uf.find(b);
        if ra == rb {
            return false;
        }
        let keep = self.uf.union(ra, rb);
        let drop = if keep == ra { rb } else { ra };
        let drop_const = self.classes.get(to_idx(drop)).and_then(|c| c.const_val);
        if let Some(kc) = self.classes.get_mut(to_idx(keep)) {
            kc.const_val = kc.const_val.or(drop_const);
        }
        // Move nodes from dropped class into kept class (deduplicated).
        let mut moved = scratch_vec(0, self.classes.1);
        if let Some(dc) = self.classes.get_mut(to_idx(drop)) {
            core::mem::swap(&mut moved, &mut dc.nodes);
        }
        if let Some(kc) = self.classes.get_mut(to_idx(keep)) {
            with alloc = kc.nodes.1 { kc.nodes.extend_from_slice(moved.as_slice()) };
        }
        true
    }

    fn shift_left(&mut self, x: EId, k: u32, ty: Ty, bits: u32) -> Option<EId> {
        if k >= bits {
            return None;
        }
        let kc = self.add(ENode::Const(u64::from(k)), ty, bits)?;
        self.add(ENode::Binary(Bin::Shl, x, kc), ty, bits)
    }

    /// Factor out trailing zeros, then synthesize the odd part as 2^k ± 1.
    fn multiply_const(&mut self, x: EId, c: u64, ty: Ty, bits: u32) -> Option<EId> {
        if c <= 1 {
            return None;
        }
        let m = c.trailing_zeros();
        let odd = c >> m;
        if odd == 1 {
            return self.shift_left(x, m, ty, bits);
        }
        let product = if (odd - 1).is_power_of_two() {
            let sh = self.shift_left(x, (odd - 1).trailing_zeros(), ty, bits)?;
            self.add(ENode::Binary(Bin::Add, x, sh), ty, bits)?
        } else if m == 0 && odd < u64::MAX && (odd + 1).is_power_of_two() {
            let sh = self.shift_left(x, (odd + 1).trailing_zeros(), ty, bits)?;
            self.add(ENode::Binary(Bin::Sub, sh, x), ty, bits)?
        } else {
            return None;
        };
        if m == 0 { Some(product) } else { self.shift_left(product, m, ty, bits) }
    }

    /// Only child patterns are sampled. Every parent is still visited. At
    /// most 8 × 8 pairs per parent, even when all classes alias one child.
    fn alternatives(&self, id: EId) -> [Option<ENode>; 8] {
        let mut nodes = [None; 8];
        if let Some(class) = self.classes.get(to_idx(id)) {
            for (slot, &node) in nodes.iter_mut().zip(class.nodes.iter()) {
                *slot = Some(node);
            }
        }
        nodes
    }

    /// A chain of congruences can otherwise require a full scan per level.
    /// Never use a partly rebuilt graph for another round or extraction.
    fn rebuild(&mut self) -> bool {
        let mut merges = scratch_vec(0, self.classes.1);
        const MAX_REINDEX_PASSES: usize = 8;
        for _ in 0..MAX_REINDEX_PASSES {
            reindex(
                &mut self.uf,
                &mut self.classes,
                &mut self.owners,
                &mut merges,
                ENode::canonicalize,
            );
            if merges.is_empty() {
                return true;
            }
            for &(a, b) in merges.as_slice() {
                self.union(a, b);
            }
        }
        false
    }
}

#[inline]
fn mask_of(bits: u32) -> u64 {
    if bits >= 64 { u64::MAX } else { (1u64 << bits) - 1 }
}

/// Returns `true` if `val` is a valid AArch64 64-bit `movz`/`movn` single-instruction constant.
#[inline]
fn is_single_mov_const(val: u64) -> bool {
    if val == 0 {
        return true;
    }
    let inv = !val;
    for hw in 0..4u32 {
        let chunk = (val >> (hw * 16)) & 0xffff;
        if val == (chunk << (hw * 16)) {
            return true;
        }
        let ichunk = (inv >> (hw * 16)) & 0xffff;
        if inv == (ichunk << (hw * 16)) {
            return true;
        }
    }
    false
}

/// Evaluates the AArch64 cost (in tenths of cycles) of emitting `node` given minimum child class costs.
///
/// Explicitly models AArch64 fused instruction patterns:
/// - `add(mul(a, b), c)` / `sub(c, mul(a, b))` -> `madd` / `msub`
/// - `add(a, shl/lsr(b, k))` / `sub(a, shl(b, k))` -> `add_lsl` / `add_lsr` / `sub_lsl`
/// - `and/or/xor(a, not(b))` -> `bic` / `orn` / `eon`
/// - `add/sub(a, imm12)` -> immediate ALU (0 extra cost for constant)
fn a64_node_cost<A: Allocator>(
    eg: &EGraph<'_, A>,
    node: ENode,
    best_cost: &[u32],
    best_node: &[Option<ENode>],
    arch: AArch64MicroArch,
) -> u32 {
    let mul_cost: u32 = match arch {
        AArch64MicroArch::AppleSilicon => 30,
        AArch64MicroArch::NeoverseV2 => 36,
        AArch64MicroArch::X86_64Zen5 => 30,
    };
    let fused_madd_cost: u32 = match arch {
        AArch64MicroArch::AppleSilicon => 32,
        AArch64MicroArch::NeoverseV2 => 38,
        // x86-64 has no scalar integer `madd` (must execute `imul` + `add` = 40).
        AArch64MicroArch::X86_64Zen5 => 40,
    };

    match node {
        ENode::Var(_) => 0,
        ENode::Const(c) => {
            if c <= 4095 {
                2
            } else if is_single_mov_const(c) {
                8
            } else {
                16
            }
        }
        ENode::Unary(_, a) => at(best_cost, to_idx(a)).saturating_add(10),
        ENode::Binary(op, a, b) => {
            let ai = to_idx(a);
            let bi = to_idx(b);
            let ca = at(best_cost, ai);
            let cb = at(best_cost, bi);
            let const_a = eg.classes.get(ai).and_then(|c| c.const_val);
            let const_b = eg.classes.get(bi).and_then(|c| c.const_val);
            let best_a = at(best_node, ai);
            let best_b = at(best_node, bi);

            // Check AArch64 fused patterns (only pay children's operand cost, NOT intermediate op cost!).
            match op {
                Bin::Add => {
                    // Immediate add (`add rd, rn, #imm12`): constant costs 0!
                    if const_b.is_some_and(|v| v <= 4095) {
                        return ca.saturating_add(10);
                    }
                    if const_a.is_some_and(|v| v <= 4095) {
                        return cb.saturating_add(10);
                    }
                    // Fused `add rd, a, b, lsl/lsr #k` (1 cycle total!).
                    if let Some(ENode::Binary(Bin::Shl | Bin::Lshr, sb, sk)) = best_b {
                        if eg.classes.get(to_idx(sk)).and_then(|c| c.const_val).is_some() {
                            return ca.saturating_add(at(best_cost, to_idx(sb))).saturating_add(10);
                        }
                    }
                    if let Some(ENode::Binary(Bin::Shl | Bin::Lshr, sa, sk)) = best_a {
                        if eg.classes.get(to_idx(sk)).and_then(|c| c.const_val).is_some() {
                            return cb.saturating_add(at(best_cost, to_idx(sa))).saturating_add(10);
                        }
                    }
                    // Fused `madd rd, x, y, acc`.
                    if let Some(ENode::Binary(Bin::Mul, mx, my)) = best_a {
                        return at(best_cost, to_idx(mx))
                            .saturating_add(at(best_cost, to_idx(my)))
                            .saturating_add(cb)
                            .saturating_add(fused_madd_cost);
                    }
                    if let Some(ENode::Binary(Bin::Mul, mx, my)) = best_b {
                        return at(best_cost, to_idx(mx))
                            .saturating_add(at(best_cost, to_idx(my)))
                            .saturating_add(ca)
                            .saturating_add(fused_madd_cost);
                    }
                    ca.saturating_add(cb).saturating_add(10)
                }
                Bin::Sub => {
                    if const_b.is_some_and(|v| v <= 4095) {
                        return ca.saturating_add(10);
                    }
                    // Fused `sub rd, a, b, lsl #k`.
                    if let Some(ENode::Binary(Bin::Shl, sb, sk)) = best_b {
                        if eg.classes.get(to_idx(sk)).and_then(|c| c.const_val).is_some() {
                            return ca.saturating_add(at(best_cost, to_idx(sb))).saturating_add(10);
                        }
                    }
                    // Fused `msub rd, x, y, acc`.
                    if let Some(ENode::Binary(Bin::Mul, mx, my)) = best_b {
                        return at(best_cost, to_idx(mx))
                            .saturating_add(at(best_cost, to_idx(my)))
                            .saturating_add(ca)
                            .saturating_add(fused_madd_cost);
                    }
                    ca.saturating_add(cb).saturating_add(10)
                }
                Bin::And | Bin::Or | Bin::Xor => {
                    // Fused `bic` / `orn` / `eon`: `op(a, not(b))` = 1 instruction!
                    if let Some(ENode::Unary(Op::Not, nb)) = best_b {
                        return ca.saturating_add(at(best_cost, to_idx(nb))).saturating_add(10);
                    }
                    if let Some(ENode::Unary(Op::Not, na)) = best_a {
                        return cb.saturating_add(at(best_cost, to_idx(na))).saturating_add(10);
                    }
                    // Low bitmask `x & (2^k - 1)` -> `ubfm` (0 extra const cost).
                    if op == Bin::And {
                        let is_mask = |v: u64| v > 0 && v < u64::MAX && v.wrapping_add(1).is_power_of_two();
                        if const_b.is_some_and(is_mask) {
                            return ca.saturating_add(10);
                        }
                        if const_a.is_some_and(is_mask) {
                            return cb.saturating_add(10);
                        }
                    }
                    ca.saturating_add(cb).saturating_add(10)
                }
                Bin::Shl | Bin::Lshr | Bin::Ashr => {
                    // Immediate shift (`lsl/lsr/asr #k`): constant shift amount costs 0!
                    if const_b.is_some() {
                        return ca.saturating_add(10);
                    }
                    ca.saturating_add(cb).saturating_add(10)
                }
                Bin::Mul => ca.saturating_add(cb).saturating_add(mul_cost),
            }
        }
    }
}

/// Runs one round of AArch64-oriented rewrite rules across all active e-classes.
fn saturate_round<A: Allocator + Copy>(eg: &mut EGraph<'_, A>) -> Option<u32> {
    let mut unions = scratch_vec(0, eg.classes.1);
    let num_classes = eg.classes.len();

    for cid in 0..num_classes {
        if eg.at_budget() {
            break;
        }
        let cid_e = to_u32(cid);
        if eg.uf.find(cid_e) != cid_e {
            continue;
        }
        let Some((ty, bits, node_len)) = eg.classes.get(cid).map(|c| (c.ty, c.bits, c.nodes.len())) else {
            continue;
        };
        let mask = mask_of(bits);

        // add only appends new classes. Unions are deferred, so the original
        // nodes stay at stable indices and no class copy is necessary.
        for index in 0..node_len {
            let node = *eg.classes.get(cid)?.nodes.get(index)?;
            if eg.at_budget() {
                break;
            }
            match node {
                ENode::Unary(op, a) => {
                    let ra = eg.uf.find(a);
                    // Constant fold unary.
                    let ca = eg.classes.get(to_idx(ra)).and_then(|c| c.const_val);
                    if let Some(value) = ca.and_then(|v| unary(op, u128::from(v), bits)) {
                        let res = trunc_u64(value) & mask;
                        if let Some(c_id) = eg.add(ENode::Const(res), ty, bits) {
                            unions.push((cid_e, c_id));
                        }
                    }
                    // Involution: `neg(neg(x)) == x`, `not(not(x)) == x`.
                    for &in_node in eg.alternatives(ra).iter().flatten() {
                        if let ENode::Unary(iop, x) = in_node {
                            if iop == op {
                                unions.push((cid_e, x));
                            }
                        }
                    }
                }
                ENode::Binary(op, a, b) => {
                    let ra = eg.uf.find(a);
                    let rb = eg.uf.find(b);
                    let ca = eg.classes.get(to_idx(ra)).and_then(|c| c.const_val);
                    let cb = eg.classes.get(to_idx(rb)).and_then(|c| c.const_val);

                    // 1. Exact constant folding.
                    if let (Some(va), Some(vb)) = (ca, cb) {
                        if let Ok(res) = binary(op.op(), u128::from(va), u128::from(vb), bits) {
                            if let Some(c_id) = eg.add(ENode::Const(trunc_u64(res) & mask), ty, bits) {
                                unions.push((cid_e, c_id));
                            }
                        }
                    }

                    // 2. Algebraic identities & shift-add constant-multiply synthesis.
                    match op {
                        Bin::Add => {
                            if cb == Some(0) {
                                unions.push((cid_e, ra));
                            } else if ca == Some(0) {
                                unions.push((cid_e, rb));
                            } else if ra == rb {
                                // `x + x == x << 1`
                                if let Some(sh) = eg.shift_left(ra, 1, ty, bits) {
                                    unions.push((cid_e, sh));
                                }
                            }
                        }
                        Bin::Sub => {
                            if cb == Some(0) {
                                unions.push((cid_e, ra));
                            } else if ra == rb {
                                if let Some(z) = eg.add(ENode::Const(0), ty, bits) {
                                    unions.push((cid_e, z));
                                }
                            } else if ca == Some(0) {
                                if let Some(neg) = eg.add(ENode::Unary(Op::Neg, rb), ty, bits) {
                                    unions.push((cid_e, neg));
                                }
                            }
                        }
                        Bin::Mul => {
                            if ca == Some(0) || cb == Some(0) {
                                if let Some(z) = eg.add(ENode::Const(0), ty, bits) {
                                    unions.push((cid_e, z));
                                }
                            } else if cb == Some(1) {
                                unions.push((cid_e, ra));
                            } else if ca == Some(1) {
                                unions.push((cid_e, rb));
                            } else {
                                // Synthesize AArch64 shift-add sequences for constant multipliers!
                                let pair = cb.map(|c| (ra, c)).or_else(|| ca.map(|c| (rb, c)));
                                if let Some(prod) = pair.and_then(|(x, c)| eg.multiply_const(x, c, ty, bits)) {
                                    unions.push((cid_e, prod));
                                }
                            }
                        }
                        Bin::And => {
                            if ca == Some(0) || cb == Some(0) {
                                if let Some(z) = eg.add(ENode::Const(0), ty, bits) {
                                    unions.push((cid_e, z));
                                }
                            } else if ra == rb || cb == Some(mask) {
                                unions.push((cid_e, ra));
                            } else if ca == Some(mask) {
                                unions.push((cid_e, rb));
                            }
                        }
                        Bin::Or => {
                            if ca == Some(mask) || cb == Some(mask) {
                                if let Some(m) = eg.add(ENode::Const(mask), ty, bits) {
                                    unions.push((cid_e, m));
                                }
                            } else if ra == rb || cb == Some(0) {
                                unions.push((cid_e, ra));
                            } else if ca == Some(0) {
                                unions.push((cid_e, rb));
                            }
                        }
                        Bin::Xor => {
                            if ra == rb {
                                if let Some(z) = eg.add(ENode::Const(0), ty, bits) {
                                    unions.push((cid_e, z));
                                }
                            } else if cb == Some(0) {
                                unions.push((cid_e, ra));
                            } else if ca == Some(0) {
                                unions.push((cid_e, rb));
                            } else if cb == Some(mask) {
                                if let Some(nt) = eg.add(ENode::Unary(Op::Not, ra), ty, bits) {
                                    unions.push((cid_e, nt));
                                }
                            } else if ca == Some(mask) {
                                if let Some(nt) = eg.add(ENode::Unary(Op::Not, rb), ty, bits) {
                                    unions.push((cid_e, nt));
                                }
                            }
                        }
                        Bin::Shl | Bin::Lshr | Bin::Ashr => {
                            if cb.is_some_and(|sh| sh % u64::from(bits) == 0) {
                                unions.push((cid_e, ra));
                            }
                        }
                    }

                    match op {
                        Bin::Add | Bin::Sub => {
                            let a_nodes = eg.alternatives(ra);
                            let b_nodes = eg.alternatives(rb);
                            // Factor common multiplier: `(x * c) +/- (y * c) -> (x +/- y) * c`
                            // Factor common shift: `(x << k) +/- (y << k) -> (x +/- y) << k`
                            for &an in a_nodes.iter().flatten() {
                                if eg.at_budget() {
                                    break;
                                }
                                if let ENode::Binary(Bin::Mul, x1, x2) = an {
                                    for &bn in b_nodes.iter().flatten() {
                                        if let ENode::Binary(Bin::Mul, y1, y2) = bn {
                                            let common = if x2 == y2 {
                                                Some((x1, y1, x2))
                                            } else if x1 == y1 {
                                                Some((x2, y2, x1))
                                            } else if x1 == y2 {
                                                Some((x2, y1, x1))
                                            } else if x2 == y1 {
                                                Some((x1, y2, x2))
                                            } else {
                                                None
                                            };
                                            let Some((lhs, rhs, factor)) = common else { continue };
                                            let Some(comb) = eg.add(ENode::Binary(op, lhs, rhs), ty, bits) else {
                                                break;
                                            };
                                            if let Some(prod) = eg.add(ENode::Binary(Bin::Mul, comb, factor), ty, bits) {
                                                unions.push((cid_e, prod));
                                            }
                                        }
                                    }
                                } else if let ENode::Binary(Bin::Shl, x, k1) = an {
                                    for &bn in b_nodes.iter().flatten() {
                                        let ENode::Binary(Bin::Shl, y, k2) = bn else { continue };
                                        if k1 != k2 {
                                            continue;
                                        }
                                        let Some(comb) = eg.add(ENode::Binary(op, x, y), ty, bits) else {
                                            break;
                                        };
                                        if let Some(sh) = eg.add(ENode::Binary(Bin::Shl, comb, k1), ty, bits) {
                                            unions.push((cid_e, sh));
                                        }
                                    }
                                }
                            }
                            // Cancellation: `(x + y) - y == x`, `(x - y) + y == x`.
                            if op == Bin::Sub {
                                for &an in a_nodes.iter().flatten() {
                                    if let ENode::Binary(Bin::Add, x, y) = an {
                                        if y == rb {
                                            unions.push((cid_e, x));
                                        } else if x == rb {
                                            unions.push((cid_e, y));
                                        }
                                    }
                                }
                            } else {
                                for &an in a_nodes.iter().flatten() {
                                    if let ENode::Binary(Bin::Sub, x, y) = an {
                                        if y == rb {
                                            unions.push((cid_e, x));
                                        }
                                    }
                                }
                                for &bn in b_nodes.iter().flatten() {
                                    if let ENode::Binary(Bin::Sub, x, y) = bn {
                                        if y == ra {
                                            unions.push((cid_e, x));
                                        }
                                    }
                                }
                            }
                        }
                        Bin::And | Bin::Or => {
                            let a_nodes = eg.alternatives(ra);
                            let b_nodes = eg.alternatives(rb);
                            let dual = if op == Bin::And { Bin::Or } else { Bin::And };
                            // Any two complements in the same class have equivalent
                            // inputs, so one witness per side suffices for De Morgan.
                            let complement = |node: &ENode| {
                                if let ENode::Unary(Op::Not, x) = *node { Some(x) } else { None }
                            };
                            let x = a_nodes.iter().flatten().find_map(complement);
                            let y = b_nodes.iter().flatten().find_map(complement);
                            if let (Some(x), Some(y)) = (x, y) {
                                let combined = eg.add(ENode::Binary(dual, x, y), ty, bits);
                                if let Some(not) = combined.and_then(|v| eg.add(ENode::Unary(Op::Not, v), ty, bits)) {
                                    unions.push((cid_e, not));
                                }
                            }
                            // Absorption: x & (x | y) == x, and its dual.
                            for &bn in b_nodes.iter().flatten() {
                                if let ENode::Binary(inner, x, y) = bn {
                                    if inner == dual && (x == ra || y == ra) {
                                        unions.push((cid_e, ra));
                                        break;
                                    }
                                }
                            }
                        }
                        Bin::Xor => {
                            // Cancellation: `(x ^ y) ^ y == x`.
                            for &an in eg.alternatives(ra).iter().flatten() {
                                if let ENode::Binary(Bin::Xor, x, y) = an {
                                    if y == rb {
                                        unions.push((cid_e, x));
                                    } else if x == rb {
                                        unions.push((cid_e, y));
                                    }
                                }
                            }
                            for &bn in eg.alternatives(rb).iter().flatten() {
                                if let ENode::Binary(Bin::Xor, x, y) = bn {
                                    if y == ra {
                                        unions.push((cid_e, x));
                                    } else if x == ra {
                                        unions.push((cid_e, y));
                                    }
                                }
                            }
                        }
                        Bin::Mul | Bin::Shl | Bin::Lshr | Bin::Ashr => {}
                    }
                }
                ENode::Var(..) | ENode::Const(..) => {}
            }
        }
    }

    let mut applied = 0u32;
    for &(a, b) in unions.as_slice() {
        if eg.union(a, b) {
            applied += 1;
        }
    }
    if applied > 0 && !eg.rebuild() {
        return None;
    }
    Some(applied)
}

#[inline]
fn pure_op(op: Op, ty: Ty, flags: Flags, ptr_bits: u32) -> Option<(PureOp, u32)> {
    if op.info().flags.meanings_only(flags).0 != 0 {
        return None;
    }
    if !(ty.is_scalar() && ty.is_int()) {
        return None;
    }
    let bits = ty.bits(ptr_bits);
    if bits != 32 && bits != 64 {
        return None;
    }
    let kind = match op {
        Op::Iconst => PureOp::Iconst,
        Op::IconstWide => PureOp::IconstWide,
        Op::Neg | Op::Not => PureOp::Unary(op),
        Op::Add => PureOp::Binary(Bin::Add),
        Op::Sub => PureOp::Binary(Bin::Sub),
        Op::Mul => PureOp::Binary(Bin::Mul),
        Op::And => PureOp::Binary(Bin::And),
        Op::Or => PureOp::Binary(Bin::Or),
        Op::Xor => PureOp::Binary(Bin::Xor),
        Op::Shl => PureOp::Binary(Bin::Shl),
        Op::Lshr => PureOp::Binary(Bin::Lshr),
        Op::Ashr => PureOp::Binary(Bin::Ashr),
        Op::Param | Op::Fconst | Op::FconstWide | Op::Vconst | Op::Null | Op::Uninit | Op::Udiv | Op::Sdiv
        | Op::Urem | Op::Srem | Op::Rotl | Op::Rotr | Op::Umulhi | Op::Smulhi | Op::UaddSat | Op::SaddSat
        | Op::UsubSat | Op::SsubSat | Op::Umin | Op::Umax | Op::Smin | Op::Smax | Op::UaddOverflow
        | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow | Op::UmulOverflow | Op::SmulOverflow
        | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev | Op::Icmp | Op::Fcmp | Op::Select
        | Op::Zext | Op::Sext | Op::Trunc | Op::Fpext | Op::Fptrunc | Op::FptoUi | Op::FptoSi | Op::UitoFp
        | Op::SitoFp | Op::Bitcast | Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::Frem | Op::FminNum
        | Op::FmaxNum | Op::Fminimum | Op::Fmaximum | Op::Fcopysign | Op::Fneg | Op::Fabs | Op::Sqrt
        | Op::Floor | Op::Ceil | Op::Ftrunc | Op::Nearest | Op::Fround | Op::Fma | Op::Fmuladd | Op::Freeze
        | Op::Assume | Op::PtrAdd | Op::PtrAddr | Op::Expose | Op::FromExposed | Op::PtrWithAddr
        | Op::FuncAddr | Op::DataAddr | Op::TlsAddr | Op::SlotAddr | Op::SlotLive | Op::SlotDead | Op::Load
        | Op::Store | Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp | Op::AtomicLoad | Op::AtomicStore
        | Op::AtomicRmw | Op::Cmpxchg | Op::Fence | Op::Splat | Op::Extract | Op::Insert | Op::Shuffle
        | Op::Swizzle | Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor
        | Op::ReduceUmin | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax | Op::ReduceFadd
        | Op::ReduceFmul | Op::ReduceFmin | Op::ReduceFmax | Op::Bitmask | Op::MaskedLoad | Op::MaskedStore
        | Op::Gather | Op::Scatter | Op::Call | Op::CallIndirect | Op::TargetIntrinsic | Op::Asm
        | Op::Project | Op::FrameAddress | Op::ReturnAddress | Op::StackPointer | Op::Jump | Op::Br
        | Op::Switch | Op::Return | Op::Unreachable | Op::Trap | Op::Resume | Op::Invoke
        | Op::InvokeIndirect | Op::TailCall | Op::TailCallIndirect | Op::AsmBr | Op::Suspend | Op::Cancelled
        | Op::AddrSpaceCast | Op::GpuBarrier | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDiscard
        | Op::GpuDeriv | Op::TexSample | Op::RayQuery | Op::DynAlloca | Op::StackSave | Op::StackRestore => return None,
    };
    Some((kind, bits))
}

fn push_const<A: Allocator + Copy>(func: &mut Func<A>, ty: Ty, ptr_bits: u32, value: u64, loc: u32) -> u32 {
    let bits = ty.bits(ptr_bits);
    let masked = super::dce::mask_for_ty(ty, ptr_bits, u128::from(value));
    let value = u64::try_from(masked).unwrap_or(value);
    let idx = to_u32(func.ops.len());
    if bits <= 32 {
        func.ops.push(Op::Iconst.to_byte());
        func.flags.push(0);
        func.tys.push(ty.0);
        func.data.push(trunc_u32(value));
        func.attrs.push(0);
        func.locs.push(loc);
        return idx;
    }
    match i32::try_from(sext(u128::from(value), bits)) {
        Ok(small) => {
            func.ops.push(Op::Iconst.to_byte());
            func.flags.push(0);
            func.tys.push(ty.0);
            func.data.push(u32::from_le_bytes(small.to_le_bytes()));
            func.attrs.push(0);
            func.locs.push(loc);
        }
        Err(_) => {
            let start = to_u32(func.extra.len());
            func.extra.push(trunc_u32(value));
            func.extra.push(trunc_u32(value >> 32));
            func.ops.push(Op::IconstWide.to_byte());
            func.flags.push(0);
            func.tys.push(ty.0);
            func.data.push(start);
            func.attrs.push(0);
            func.locs.push(loc);
        }
    }
    idx
}

enum MatFrame {
    Enter(EId),
    FinishUnary { root: EId, op: Op, ty: Ty },
    FinishBinary { root: EId, op: Op, ty: Ty },
}

fn materialize_class<A: Allocator + Copy>(
    cid: EId,
    eg: &mut EGraph<'_, A>,
    best_node: &[Option<ENode>],
    class_emitted: &mut [u32],
    visiting: &mut [bool],
    val_map: &[u32],
    func: &mut Func<A>,
    ptr_bits: u32,
    loc: u32,
    alloc: A,
) -> Option<u32> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let mut frames = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(32) },
        move |v: blaze_own::cap::Vec<MatFrame>| with alloc = wave_alloc { v.free() },
    );
    let mut results = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(32) },
        move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
    );
    let mut active = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(32) },
        move |v: blaze_own::cap::Vec<EId>| with alloc = wave_alloc { v.free() },
    );
    with alloc = wave_alloc { frames.push(MatFrame::Enter(cid)) };

    while let Some(frame) = frames.pop() {
        match frame {
            MatFrame::Enter(cur) => {
                let root = eg.uf.find(cur);
                let ri = to_idx(root);
                let existing = class_emitted.get(ri).copied().unwrap_or(NONE);
                if existing != NONE {
                    with alloc = wave_alloc { results.push(existing) };
                    continue;
                }
                if at(visiting, ri) {
                    for &v in active.iter() {
                        set_at(visiting, to_idx(v), false);
                    }
                    return None;
                }
                let Some(node) = at(best_node, ri) else {
                    for &v in active.iter() {
                        set_at(visiting, to_idx(v), false);
                    }
                    return None;
                };
                let Some(ty) = eg.classes.get(ri).map(|c| c.ty) else {
                    for &v in active.iter() {
                        set_at(visiting, to_idx(v), false);
                    }
                    return None;
                };
                match node {
                    ENode::Var(orig_v) => {
                        let mapped = val_map.get(to_idx(orig_v)).copied().unwrap_or(NONE);
                        if mapped == NONE {
                            for &v in active.iter() {
                                set_at(visiting, to_idx(v), false);
                            }
                            return None;
                        }
                        set_at(class_emitted, ri, mapped);
                        with alloc = wave_alloc { results.push(mapped) };
                    }
                    ENode::Const(c) => {
                        let id = push_const(func, ty, ptr_bits, c, loc);
                        set_at(class_emitted, ri, id);
                        with alloc = wave_alloc { results.push(id) };
                    }
                    ENode::Unary(op, a) => {
                        set_at(visiting, ri, true);
                        with alloc = wave_alloc { active.push(root) };
                        with alloc = wave_alloc { frames.push(MatFrame::FinishUnary { root, op, ty }) };
                        with alloc = wave_alloc { frames.push(MatFrame::Enter(a)) };
                    }
                    ENode::Binary(op, a, b) => {
                        set_at(visiting, ri, true);
                        with alloc = wave_alloc { active.push(root) };
                        with alloc = wave_alloc { frames.push(MatFrame::FinishBinary { root, op: op.op(), ty }) };
                        with alloc = wave_alloc { frames.push(MatFrame::Enter(b)) };
                        with alloc = wave_alloc { frames.push(MatFrame::Enter(a)) };
                    }
                }
            }
            MatFrame::FinishUnary { root, op, ty } => {
                let Some(ma) = results.pop() else {
                    for &v in active.iter() {
                        set_at(visiting, to_idx(v), false);
                    }
                    return None;
                };
                let idx = to_u32(func.ops.len());
                func.ops.push(op.to_byte());
                func.flags.push(0);
                func.tys.push(ty.0);
                func.data.push(ma);
                func.attrs.push(0);
                func.locs.push(loc);
                let ri = to_idx(root);
                set_at(visiting, ri, false);
                let _ = active.pop();
                set_at(class_emitted, ri, idx);
                with alloc = wave_alloc { results.push(idx) };
            }
            MatFrame::FinishBinary { root, op, ty } => {
                let (Some(mb), Some(ma)) = (results.pop(), results.pop()) else {
                    for &v in active.iter() {
                        set_at(visiting, to_idx(v), false);
                    }
                    return None;
                };
                let start = to_u32(func.extra.len());
                func.extra.push(ma);
                func.extra.push(mb);
                let idx = to_u32(func.ops.len());
                func.ops.push(op.to_byte());
                func.flags.push(0);
                func.tys.push(ty.0);
                func.data.push(start);
                func.attrs.push(0);
                func.locs.push(loc);
                let ri = to_idx(root);
                set_at(visiting, ri, false);
                let _ = active.pop();
                set_at(class_emitted, ri, idx);
                with alloc = wave_alloc { results.push(idx) };
            }
        }
    }

    results.pop()
}

/// Runs bounded multi-round AArch64 e-graph equality saturation & microarchitectural cost-model
/// extraction over `view`.
///
/// `is_hot` selects which basic blocks to superoptimize when `opts.hot_only` is `true` (e.g.
/// inner loops or PGO-hot blocks). When `opts.hot_only` is `false`, all blocks are eligible.
pub fn superopt_a64<A: Allocator + Copy>(
    view: View<'_>,
    opts: SuperoptOpts,
    mut is_hot: impl FnMut(u32) -> bool,
    alloc: A,
) -> Result<SuperoptOutput<A>, SimplifyError> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let len = view.len();
    let ptr_bits = view.head.ptr_bits;
    // A derived value may be saved across suspension while its equivalent
    // entry argument is rebound on resume (e.g. replacing x + 0 with x).
    if view.blocks() == 0 || view.ops.contains(&Op::Suspend.to_byte()) {
        return Ok(SuperoptOutput { func: view.to_func_in(alloc), stats: SuperoptStats::default() });
    }

    let mut hot_blocks = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<bool>| with alloc = wave_alloc { v.free() },
    );
    if opts.hot_only {
        with alloc = wave_alloc { hot_blocks.reserve(view.blocks()) };
        let mut any_hot = false;
        for b in 0..view.blocks() {
            let h = is_hot(to_u32(b));
            if h {
                any_hot = true;
            }
            with alloc = wave_alloc { hot_blocks.push(h) };
        }
        if !any_hot {
            return Ok(SuperoptOutput {
                func: view.to_func_in(alloc),
                stats: SuperoptStats::default(),
            });
        }
    }

    let mut func = view.to_func_in(alloc);
    func.ops.clear();
    func.flags.clear();
    func.tys.clear();
    func.data.clear();
    func.extra.clear();
    func.attrs.clear();
    func.locs.clear();
    func.block_starts.clear();
    func.block_kinds.clear();

    let mut val_map = scratch_filled(len, NONE, wave_alloc);
    let mut fixups = scratch_vec(0, wave_alloc);
    let mut stats = SuperoptStats::default();
    let mut any_rewritten = false;

    'blocks: for b in 0..view.blocks() {
        let b_u32 = to_u32(b);
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(at(view.block_kinds, b));
        let range = view.block(Block(b_u32));

        let run_block = !opts.hot_only || hot_blocks.get(b).copied().unwrap_or(false);
        if !run_block {
            for inst in range.start..range.end {
                let copied = copy_with_source_fixups(&view, inst, &val_map, &mut func, &mut fixups);
                set_at(&mut val_map, inst, copied);
            }
            continue;
        }

        // Count pure arithmetic ops in this block; skip trivial blocks with < 1 arithmetic op.
        let mut pure_arith = 0u32;
        for inst in range.start..range.end {
            let op = view.op(inst);
            let ty = Ty(at(view.tys, inst));
            if pure_op(op, ty, Flags(at(view.flags, inst)), ptr_bits).is_some()
                && !matches!(op, Op::Iconst | Op::IconstWide)
            {
                pure_arith += 1;
            }
        }
        if pure_arith == 0 {
            for inst in range.start..range.end {
                let copied = copy_with_source_fixups(&view, inst, &val_map, &mut func, &mut fixups);
                set_at(&mut val_map, inst, copied);
            }
            continue;
        }

        stats.blocks_superopted += 1;

        // 1. Build bounded E-Graph for all pure scalar integer ops in this block.
        let mut eg = EGraph::new(opts.max_enodes, alloc, wave_alloc);
        let mut inst_eid = scratch_filled(range.len(), NONE, wave_alloc);

        // Helper to resolve an operand `v` to an EId (either in-block pure op or external `Var`).
        let resolve_operand = |eg: &mut EGraph<'_, A>, inst_eid: &[u32], v: u32, ty: Ty, bits: u32| -> Option<EId> {
            let vi = to_idx(v);
            // Two uses of unspecified bits need not denote the same value.
            if view.op(vi) == Op::Uninit {
                return None;
            }
            if vi >= range.start && vi < range.end {
                let eid = inst_eid.get(vi - range.start).copied().unwrap_or(NONE);
                if eid != NONE {
                    return Some(eg.uf.find(eid));
                }
            } else if val_map.get(vi).copied().unwrap_or(NONE) == NONE {
                // Operand defined in a dominating block with a higher block index: skip entering
                // into the e-graph so the copier can defer the operand.
                return None;
            }
            eg.add(ENode::Var(v), ty, bits)
        };

        for inst in range.start..range.end {
            let rel = inst - range.start;
            let op = view.op(inst);
            let ty = Ty(at(view.tys, inst));
            let Some((kind, bits)) = pure_op(op, ty, Flags(at(view.flags, inst)), ptr_bits) else {
                continue;
            };
            let mask = mask_of(bits);
            let node_opt = match kind {
                PureOp::Iconst => {
                    let v = trunc_u64(iconst_value(at(view.data, inst), bits)) & mask;
                    Some(ENode::Const(v))
                }
                PureOp::IconstWide => {
                    let idx = to_idx(at(view.data, inst));
                    let w = to_idx(ty.const_words());
                    let words = view.extra.get(idx..).and_then(|tail| tail.get(..w))
                        .ok_or(SimplifyError::Refused { inst, what: "invalid wide constant" })?;
                    let v = trunc_u64(wide_value(words, bits)) & mask;
                    Some(ENode::Const(v))
                }
                PureOp::Unary(op) => {
                    let src = at(view.data, inst);
                    resolve_operand(&mut eg, &inst_eid, src, ty, bits).map(|a| ENode::Unary(op, a))
                }
                PureOp::Binary(op) => {
                    let idx = to_idx(at(view.data, inst));
                    let Some(&[lhs, rhs, ..]) = view.extra.get(idx..) else {
                        return Err(SimplifyError::Refused { inst, what: "invalid binary operands" });
                    };
                    let a = resolve_operand(&mut eg, &inst_eid, lhs, ty, bits);
                    let b = resolve_operand(&mut eg, &inst_eid, rhs, ty, bits);
                    a.zip(b).map(|(a, b)| ENode::Binary(op, a, b))
                }
            };
            if let Some(eid) = node_opt.and_then(|node| eg.add(node, ty, bits)) {
                set_at(&mut inst_eid, rel, eid);
            }
        }

        // Compute pre-saturation baseline cost for each class.
        let pre_classes = eg.classes.len();
        let mut orig_cost = scratch_filled(pre_classes, u32::MAX / 4, wave_alloc);
        let mut orig_best = scratch_filled(pre_classes, None, wave_alloc);
        for _ in 0..8 {
            let mut changed = false;
            for cid in 0..pre_classes {
                let cid_e = to_u32(cid);
                if eg.uf.find(cid_e) != cid_e {
                    continue;
                }
                let Some(cls) = eg.classes.get(cid) else {
                    continue;
                };
                for &n in cls.nodes.as_slice() {
                    let c = a64_node_cost(&eg, n, &orig_cost, &orig_best, opts.microarch);
                    if c < at(&orig_cost, cid) {
                        set_at(&mut orig_cost, cid, c);
                        set_at(&mut orig_best, cid, Some(n));
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }

        // 2. Bounded multi-round equality saturation.
        for _ in 0..opts.max_iters {
            let Some(applied) = saturate_round(&mut eg) else {
                stats.enodes_explored += eg.total_nodes;
                for inst in range.start..range.end {
                    let copied = copy_with_source_fixups(&view, inst, &val_map, &mut func, &mut fixups);
                    set_at(&mut val_map, inst, copied);
                }
                continue 'blocks;
            };
            stats.rewrites_applied += applied;
            if applied == 0 || eg.at_budget() {
                break;
            }
        }
        stats.enodes_explored += eg.total_nodes;

        // 3. Extract minimum AArch64-cost e-node for every root e-class (Bellman-Ford fixed point).
        let n_classes = eg.classes.len();
        let mut best_cost = scratch_filled(n_classes, u32::MAX / 4, wave_alloc);
        let mut best_node = scratch_filled(n_classes, None, wave_alloc);
        for _ in 0..16 {
            let mut changed = false;
            for cid in 0..n_classes {
                let cid_e = to_u32(cid);
                if eg.uf.find(cid_e) != cid_e {
                    continue;
                }
                let Some(cls) = eg.classes.get(cid) else {
                    continue;
                };
                for &n in cls.nodes.as_slice() {
                    let c = a64_node_cost(&eg, n, &best_cost, &best_node, opts.microarch);
                    if c < at(&best_cost, cid) {
                        set_at(&mut best_cost, cid, c);
                        set_at(&mut best_node, cid, Some(n));
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }

        // 4. Emit instructions: for pure ops whose extracted e-class strictly beats baseline cost,
        //    materialize the optimal extracted DAG (memoized per e-class so shared subexpressions emit once!).
        let mut class_emitted = scratch_filled(n_classes, NONE, wave_alloc);
        let mut visiting = scratch_filled(n_classes, false, wave_alloc);

        for inst in range.start..range.end {
            let rel = inst - range.start;
            let eid = inst_eid.get(rel).copied().unwrap_or(NONE);
            if eid != NONE && !matches!(view.op(inst), Op::Iconst | Op::IconstWide) {
                let root = eg.uf.find(eid);
                let eid_idx = to_idx(eid);
                let before = if eid_idx < pre_classes { at(&orig_cost, eid_idx) } else { u32::MAX / 4 };
                let after = at(&best_cost, to_idx(root));
                if after < before {
                    if let Some(new_val) = materialize_class(
                        root,
                        &mut eg,
                        &best_node,
                        &mut class_emitted,
                        &mut visiting,
                        &val_map,
                        &mut func,
                        ptr_bits,
                        at(view.locs, inst),
                        alloc,
                    ) {
                        set_at(&mut val_map, inst, new_val);
                        stats.cost_before += before;
                        stats.cost_after += after;
                        any_rewritten = true;
                        continue;
                    }
                }
            }
            let copied = copy_with_source_fixups(&view, inst, &val_map, &mut func, &mut fixups);
            set_at(&mut val_map, inst, copied);
            if eid != NONE {
                let root = eg.uf.find(eid);
                let ri = to_idx(root);
                if class_emitted.get(ri).copied().unwrap_or(NONE) == NONE {
                    set_at(&mut class_emitted, ri, copied);
                }
            }
        }
    }

    apply_source_fixups(&mut func, &val_map, &fixups, "unmapped operand in superopt")?;
    if !any_rewritten {
        return Ok(SuperoptOutput { func: view.to_func_in(alloc), stats });
    }
    verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    let cleaned = dead(func.view(), alloc)?;
    Ok(SuperoptOutput { func: cleaned, stats })
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;

    use super::{EGraph, ENode, SuperoptOpts, superopt_a64};
    use crate::simplify::sound_tests::{must_ok, must_some};
    use crate::{
        Flags, Op, Ty,
        builder::{Builder, Full, Param, Variadic},
        eval::{self, Outcome, Val},
        func::{BlockKind, Conv},
    };

    #[test]
    fn rebuild_propagates_congruence_and_keeps_types_distinct() {
        let heap = blaze_own::Erased::new(TestHeap);
        let mut graph = EGraph::new(8, TestHeap, heap.handle());
        let x = must_some(graph.add(ENode::Var(0), Ty::I64, 64));
        let y = must_some(graph.add(ENode::Var(1), Ty::I64, 64));
        let narrow = must_some(graph.add(ENode::Var(0), Ty::I32, 32));
        let a = must_some(graph.add(ENode::Unary(Op::Neg, x), Ty::I64, 64));
        let b = must_some(graph.add(ENode::Unary(Op::Neg, y), Ty::I64, 64));
        let left = must_some(graph.add(ENode::Unary(Op::Not, a), Ty::I64, 64));
        let right = must_some(graph.add(ENode::Unary(Op::Not, b), Ty::I64, 64));

        assert_ne!(left, right);
        assert!(graph.union(x, y));
        assert!(graph.rebuild());
        assert_eq!(graph.uf.find(left), graph.uf.find(right));
        assert_ne!(graph.uf.find(x), graph.uf.find(narrow));
        assert_eq!(graph.add(ENode::Unary(Op::Not, b), Ty::I64, 64), Some(left));
        assert_eq!(graph.owners.len(), 5);
    }

    #[test]
    fn superopt_synthesizes_shift_add_multiply_and_factors_distributive_sum() {
        // Compute `(a * 10) + (b * 10)` -> factors to `(a + b) * 10` -> synthesizes `((a + b) + ((a + b) << 2)) << 1`!
        // Zero `Op::Mul` left in the function, strictly lower AArch64 cycle cost, exact evaluator equivalence!
        let alloc = TestHeap;
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let a = b.param(Ty::I64);
        let bv = b.param(Ty::I64);
        let ten = b.iconst(Ty::I64, 10);
        let p1 = b.binary(Op::Mul, Flags::NONE, a, ten);
        let p2 = b.binary(Op::Mul, Flags::NONE, bv, ten);
        let sum = b.binary(Op::Add, Flags::NONE, p1, p2);
        b.ret(&[sum]);

        let func = must_ok(b.finish_checked());
        let out = must_ok(superopt_a64(func.view(), SuperoptOpts::apple_silicon(), |_| true, alloc));

        assert!(out.stats.cost_after < out.stats.cost_before, "expected cost drop: {:?}", out.stats);
        let wave_allocator_ops = blaze_own::Erased::new(alloc);
        let wave_alloc_ops = wave_allocator_ops.handle();
        let mut ops = blaze_own::LinearGuard::new(
            with alloc = wave_alloc_ops { blaze_own::cap::Vec::with_capacity(out.func.ops.len()) },
            move |v: blaze_own::cap::Vec<Op>| with alloc = wave_alloc_ops { v.free() },
        );
        for i in 0..out.func.ops.len() {
            with alloc = wave_alloc_ops { ops.push(out.func.view().op(i)) };
        }
        let ops = ops.as_slice();
        assert!(!ops.contains(&Op::Mul), "expected Mul-by-10 factored & synthesized to shift-add: {ops:?}");

        for &(av, bval) in &[(0u64, 0u64), (1, 2), (7, 13), (u64::MAX, 42), (123_456, 789_012)] {
            let args = [Val::Int(av.into()), Val::Int(bval.into())];
            let r_before = must_ok(eval::run_in(func.view(), &args, 10_000, alloc));
            let r_after = must_ok(eval::run_in(out.func.view(), &args, 10_000, alloc));
            assert_eq!(r_before, r_after, "superopt diverged on ({av}, {bval})");
            match r_after {
                Outcome::Returned(vals) => {
                    let expected = av.wrapping_add(bval).wrapping_mul(10);
                    assert_eq!(vals.as_slice(), &[Val::Int(expected.into())]);
                }
                other => panic!("unexpected {other:?}"),
            }
        }
    }

    #[test]
    fn superopt_applies_de_morgan_and_shift_factoring() {
        // Compute `((!a) & (!b)) ^ (((x << 3) + (y << 3)) - (y << 3))` -> `!(a | b) ^ (x << 3)`
        let alloc = TestHeap;
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let a = b.param(Ty::I64);
        let bv = b.param(Ty::I64);
        let x = b.param(Ty::I64);
        let y = b.param(Ty::I64);
        let na = b.unary(Op::Not, Flags::NONE, a);
        let nb = b.unary(Op::Not, Flags::NONE, bv);
        let dm = b.binary(Op::And, Flags::NONE, na, nb);
        let three = b.iconst(Ty::I64, 3);
        let sx = b.binary(Op::Shl, Flags::NONE, x, three);
        let sy = b.binary(Op::Shl, Flags::NONE, y, three);
        let ssum = b.binary(Op::Add, Flags::NONE, sx, sy);
        let scancel = b.binary(Op::Sub, Flags::NONE, ssum, sy);
        let res = b.binary(Op::Xor, Flags::NONE, dm, scancel);
        b.ret(&[res]);

        let func = must_ok(b.finish_checked());
        let out = must_ok(superopt_a64(func.view(), SuperoptOpts::apple_silicon(), |_| true, alloc));
        assert!(out.stats.cost_after < out.stats.cost_before, "expected cost drop: {:?}", out.stats);
        assert!(out.func.ops.len() < func.ops.len(), "expected fewer ops after superopt");

        for &(av, bval, xv, yv) in &[(0u64, 0u64, 1u64, 2u64), (0xff00, 0x0f0f, 17, 99), (u64::MAX, 123, 456, 789)] {
            let args = [Val::Int(av.into()), Val::Int(bval.into()), Val::Int(xv.into()), Val::Int(yv.into())];
            let r_before = must_ok(eval::run_in(func.view(), &args, 10_000, alloc));
            let r_after = must_ok(eval::run_in(out.func.view(), &args, 10_000, alloc));
            assert_eq!(r_before, r_after, "superopt diverged");
        }
    }
}
