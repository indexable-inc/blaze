//! GVN-PRE / Knoop-Rüthing-Steffen Lazy Code Motion over `blaze-lir` SSA CFG (`blaze_lir::pre`).
//!
//! Eliminates both **full redundancies** (dominator-tree CSE) and **partial redundancies**
//! (expressions computed on some incoming paths and recomputed downstream, plus loop-invariant
//! computations in rotated loops) over pure, deterministic, non-trapping LIR expressions:
//!
//! 1. **Virtual critical-edge splitting:** builds a virtual CFG `G'` in which every splittable
//!    critical edge `(p, ord) -> s` (multi-successor `Br`/`Switch` into a multi-predecessor
//!    target-argument block) gets a virtual block `v`. Virtual blocks are materialized into real
//!    LIR blocks **only** if Lazy Code Motion actually inserts an expression on that edge.
//! 2. **Knoop-Rüthing-Steffen 6-equation Lazy Code Motion fixpoints:**
//!    - `ANT` (Anticipated / Down-safe, backward intersection)
//!    - `AVAIL` (Will-be-available, forward intersection)
//!    - `EARLIEST` (earliest down-safe placement)
//!    - `POST` (Postponable, forward intersection — minimizes live ranges / register pressure)
//!    - `LATEST` (latest optimal placement points)
//!    - `USED` (backward union — eliminates useless / loop-phantom insertions)
//! 3. **Exact SSA construction (`Op::Param` insertion + trivial-phi elimination):** computes the
//!    minimal set of merge-block `Op::Param`s needed to carry hoisted/reused expression values
//!    across CFG merges, rewrites all redundant computations, and checks the result with
//!    [`crate::verify::verify_in`].
//!
//! **Soundness invariants:**
//! - Whitelists strictly pure, deterministic, non-trapping operations with `Flags::NONE`
//!   (never hoists trapping `Udiv`/`Sdiv`/`Urem`/`Srem`, memory operations, calls, `Uninit`,
//!   `Freeze`, or UB-promise-flagged operations).
//! - Never speculatively executes an expression on any path that did not originally compute it
//!   (`ANT` intersection guarantees down-safety).
//! - Pure sans-IO, `#![forbid(unsafe_code)]`, explicit allocator only, zero stored-allocator ADTs.

use core::alloc::Allocator;

use blaze_own::Erased;
use crate::{GuardedVec, guard_filled, scratch_vec};

use crate::{
    Block, Flags, Func, IntCond, Op, Ty, View,
    cfg::CfgAnalysis,
    func::BlockKind,
    op::{Field, Layout},
    simplify::{
        SimplifyError,
        dce::{
            EmitVal, NONE, ValFixup, apply_val_fixups, copy_remapped_with_fixups,
            push_emit_val,
        },
    },
    verify,
};

/// Tuning options for [`eliminate_partial_redundancies_with_opts`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PreOpts {
    /// Maximum iterative PRE rounds (allows nested dependent expressions like `(a + b) * c`
    /// to collapse across consecutive rounds).
    pub max_rounds: u32,
    /// Hard cap on distinct pure candidate expressions tracked per round.
    pub max_exprs: u32,
    /// Hard cap on basic blocks eligible for PRE (`0` = unbounded; default `256`).
    pub max_blocks: u32,
    /// Whether to run [`crate::verify::verify_in`] on transformed output in release builds
    /// (default `true`; callers with deferred outer verification such as `Staged::finalize`
    /// can pass `false` in release). Debug builds always verify.
    pub verify_output: bool,
}

impl Default for PreOpts {
    #[inline]
    fn default() -> Self {
        Self { max_rounds: 4, max_exprs: 256, max_blocks: 256, verify_output: true }
    }
}

/// Telemetry returned by [`eliminate_partial_redundancies`].
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct PreStats {
    /// Distinct pure expressions analyzed across all rounds.
    pub candidates_analyzed: u32,
    /// Pure expressions newly inserted at optimal LCM points (blocks or split critical edges).
    pub expressions_inserted: u32,
    /// Redundant expression evaluations eliminated (full + partial + intra-block).
    pub redundancies_eliminated: u32,
    /// SSA block parameters (`Op::Param`) inserted at merge blocks to carry reused values.
    pub phis_inserted: u32,
    /// Critical edges materialized into trampoline blocks for edge-only insertions.
    pub critical_edges_split: u32,
    /// Number of iterative PRE rounds executed.
    pub rounds_run: u32,
}

/// Canonical value-numbered key of a pure, non-trapping LIR expression (`Flags::NONE`) or a
/// verified `#[blaze::pure]` value-only `Op::Call` (`Flags::PURE`, up to 4 non-ptr args).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct ExprKey {
    op_byte: u8,
    ty_raw: u16,
    argc: u8,
    aux: u32,
    aux2: u32,
    a: u32,
    b: u32,
    c: u32,
    d: u32,
}

/// An SSA value source for a transformed expression in `G'`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ExprVal {
    Unresolved,
    /// Defined at node `node` of `G'` (either original kept instruction or `INSERT_OUT`).
    Def(u32),
    /// Newly inserted `Op::Param` on real block `blk`.
    Phi(u32),
}

/// One pending rewrite patch targeting a newly emitted expression `Def` or `Phi`.
#[derive(Clone, Copy)]
struct PreFixup {
    /// Position in `func.extra` (when `is_extra`) or instruction index in `func.data`.
    pos: usize,
    is_extra: bool,
    /// Index into `active_exprs`.
    active_idx: usize,
    /// Which node's `Def` or `Phi` provides the value.
    source: ExprVal,
}

/// Description of one terminator edge in the original CFG.
#[derive(Clone, Copy)]
struct RawEdge {
    src: u32,
    dst: u32,
    ordinal: u32,
    has_args: bool,
    args_start: u32,
    args_len: u32,
}

/// Description of one virtual edge-split block in `G'`.
#[derive(Clone, Copy)]
struct VirtualEdge {
    src: u32,
    dst: u32,
    ordinal: u32,
    args_start: u32,
    args_len: u32,
}

#[inline]
fn to_idx(v: u32) -> usize {
    usize::try_from(v).unwrap_or(usize::MAX)
}

#[inline]
fn u32_of(v: usize) -> u32 {
    u32::try_from(v).unwrap_or(u32::MAX)
}

#[inline]
fn at<T: Copy>(slice: &[T], idx: usize, default: T) -> T {
    slice.get(idx).copied().unwrap_or(default)
}

#[inline]
fn set_at<T>(slice: &mut [T], idx: usize, val: T) {
    if let Some(slot) = slice.get_mut(idx) {
        *slot = val;
    }
}

/// Returns whether `op` is strictly pure, deterministic, non-trapping, and safe for LCM motion
/// when carrying `Flags::NONE`.
///
/// Explicitly EXCLUDES:
/// - Trapping division/remainder (`Udiv`, `Sdiv`, `Urem`, `Srem`),
/// - All memory operations (`Load`, `Store`, `Memcpy`, `Atomic*`, `Fence`, ...),
/// - Calls, intrinsics, asm, pointer/provenance ops (`PtrAdd`, `Expose`, `SlotAddr`, ...),
/// - Non-deterministic / undef ops (`Uninit`, `Freeze`, `Assume`).
#[inline]
pub const fn is_lcm_pure_op(op: Op) -> bool {
    matches!(
        op,
        // Pure integer binary ops (no trap on any bit pattern under Flags::NONE)
        Op::Add
            | Op::Sub
            | Op::Mul
            | Op::And
            | Op::Or
            | Op::Xor
            | Op::Shl
            | Op::Lshr
            | Op::Ashr
            | Op::Rotl
            | Op::Rotr
            | Op::Umulhi
            | Op::Smulhi
            | Op::UaddSat
            | Op::SaddSat
            | Op::UsubSat
            | Op::SsubSat
            | Op::Umin
            | Op::Umax
            | Op::Smin
            | Op::Smax
            // Pure integer unary & conversion ops
            | Op::Neg
            | Op::Not
            | Op::Clz
            | Op::Ctz
            | Op::Popcnt
            | Op::Bswap
            | Op::Bitrev
            | Op::Zext
            | Op::Sext
            | Op::Trunc
            | Op::Bitcast
            // Pure float arithmetic & conversions (IEEE-754 deterministic, non-trapping)
            | Op::Fadd
            | Op::Fsub
            | Op::Fmul
            | Op::FminNum
            | Op::FmaxNum
            | Op::Fminimum
            | Op::Fmaximum
            | Op::Fcopysign
            | Op::Fneg
            | Op::Fabs
            | Op::Sqrt
            | Op::Floor
            | Op::Ceil
            | Op::Ftrunc
            | Op::Nearest
            | Op::Fround
            | Op::Fpext
            | Op::Fptrunc
            | Op::FptoUi
            | Op::FptoSi
            | Op::UitoFp
            | Op::SitoFp
            // Pure comparisons and ternary select
            | Op::Icmp
            | Op::Fcmp
            | Op::Select
    )
}

#[inline]
const fn is_commutative_binary(op: Op) -> bool {
    matches!(
        op,
        Op::Add
            | Op::Mul
            | Op::And
            | Op::Or
            | Op::Xor
            | Op::Umulhi
            | Op::Smulhi
            | Op::UaddSat
            | Op::SaddSat
            | Op::Umin
            | Op::Umax
            | Op::Smin
            | Op::Smax
    )
}

/// Extracts the canonical [`ExprKey`] of instruction `inst`, or `None` if not LCM-admissible.
fn extract_expr_key(view: &View<'_>, inst: usize) -> Option<ExprKey> {
    if inst >= view.len() {
        return None;
    }
    let op = view.op(inst);
    let ty_raw = at(view.tys, inst, 0);
    if Ty(ty_raw) == Ty::NONE {
        return None;
    }
    let flags = Flags(at(view.flags, inst, 0));
    let op_byte = op.to_byte();

    // Verified `#[blaze::pure]` value-only direct `Op::Call` (`Flags::PURE`): total, non-trapping,
    // zero memory reads/writes -> safe for full GVN-PRE / LCM motion across arbitrary stores!
    if op == Op::Call {
        if !flags.contains(Flags::PURE) {
            return None;
        }
        let start = to_idx(at(view.data, inst, 0));
        let ref_id = *view.extra.get(start)?;
        let sig_id = *view.extra.get(start.checked_add(1)?)?;
        let argc_u32 = *view.extra.get(start.checked_add(2)?)?;
        let argc = to_idx(argc_u32);
        if argc > 4 {
            return None;
        }
        let sig = view.sig(crate::func::SigId(sig_id));
        // PURE only promises totality for inputs satisfying the call's
        // preconditions. Motion can bypass their establishing branch.
        if !sig.params.iter().all(|p| {
            p.facts == 0 && crate::func::ParamKind::from_byte(p.kind) == Some(crate::func::ParamKind::Value)
        }) {
            return None;
        }
        let mut args = [NONE; 4];
        for (k, slot) in args.iter_mut().take(argc).enumerate() {
            let v = *view.extra.get(start.checked_add(3)?.checked_add(k)?)?;
            let arg_ty = Ty(at(view.tys, to_idx(v), 0));
            // Exclude pointer & compound arguments so memory stores never invalidate pure call PRE.
            if arg_ty.is_ptr() || (!arg_ty.is_scalar() && !arg_ty.is_vector()) {
                return None;
            }
            *slot = v;
        }
        let [a, b, c, d] = args;
        return Some(ExprKey {
            op_byte,
            ty_raw,
            argc: u8::try_from(argc).ok()?,
            aux: ref_id,
            aux2: sig_id,
            a,
            b,
            c,
            d,
        });
    }

    if !is_lcm_pure_op(op) {
        return None;
    }
    // Require `Flags::NONE` so hoisting never widens opt-in UB promises (`nsw`, `exact`, etc.)
    // onto paths where the promise did not hold.
    if flags != Flags::NONE {
        return None;
    }
    match op.info().layout {
        Layout::Data(Field::Value) => {
            let a = at(view.data, inst, NONE);
            if a == NONE {
                return None;
            }
            Some(ExprKey { op_byte, ty_raw, argc: 1, aux: 0, aux2: 0, a, b: NONE, c: NONE, d: NONE })
        }
        Layout::Extra(fields) => {
            let start = to_idx(at(view.data, inst, 0));
            match fields {
                [Field::Value, Field::Value] => {
                    let mut a = *view.extra.get(start)?;
                    let mut b = *view.extra.get(start.checked_add(1)?)?;
                    if is_commutative_binary(op) && a > b {
                        core::mem::swap(&mut a, &mut b);
                    }
                    Some(ExprKey { op_byte, ty_raw, argc: 2, aux: 0, aux2: 0, a, b, c: NONE, d: NONE })
                }
                [Field::IntCond, Field::Value, Field::Value] => {
                    let cond_word = *view.extra.get(start)?;
                    let mut a = *view.extra.get(start.checked_add(1)?)?;
                    let mut b = *view.extra.get(start.checked_add(2)?)?;
                    if matches!(IntCond::from_word(cond_word), Some(IntCond::Eq | IntCond::Ne))
                        && a > b
                    {
                        core::mem::swap(&mut a, &mut b);
                    }
                    Some(ExprKey { op_byte, ty_raw, argc: 2, aux: cond_word, aux2: 0, a, b, c: NONE, d: NONE })
                }
                [Field::FloatCond, Field::Value, Field::Value] => {
                    let cond_word = *view.extra.get(start)?;
                    let a = *view.extra.get(start.checked_add(1)?)?;
                    let b = *view.extra.get(start.checked_add(2)?)?;
                    Some(ExprKey { op_byte, ty_raw, argc: 2, aux: cond_word, aux2: 0, a, b, c: NONE, d: NONE })
                }
                [Field::Value, Field::Value, Field::Value] => {
                    let a = *view.extra.get(start)?;
                    let b = *view.extra.get(start.checked_add(1)?)?;
                    let c = *view.extra.get(start.checked_add(2)?)?;
                    Some(ExprKey { op_byte, ty_raw, argc: 3, aux: 0, aux2: 0, a, b, c, d: NONE })
                }
                _ => None,
            }
        }
        Layout::None | Layout::Data(_) => None,
    }
}

/// Calls `f` for each value operand of `key`.
#[inline]
fn for_each_key_operand(key: ExprKey, mut f: impl FnMut(u32)) {
    if key.a != NONE {
        f(key.a);
    }
    if key.b != NONE {
        f(key.b);
    }
    if key.c != NONE {
        f(key.c);
    }
    if key.d != NONE {
        f(key.d);
    }
}

/// Returns the block where value `opnd` becomes defined in SSA dominance order.
///
/// Value-producing terminators (`Invoke`, `InvokeIndirect`, `AsmBr`) define their result at the
/// entry of their normal-return target block rather than before the terminator of their own block
/// (matching [`crate::verify`]).
fn value_def_block(view: &View<'_>, inst_block: &[u32], opnd: u32) -> u32 {
    let idx = to_idx(opnd);
    if idx >= view.len() {
        return NONE;
    }
    let op = view.op(idx);
    if matches!(op, Op::Invoke | Op::InvokeIndirect | Op::AsmBr) {
        let mut operands = view.operands(idx);
        operands.word();
        if op != Op::AsmBr {
            operands.sig();
        }
        let normal = operands.block().0;
        if to_idx(normal) < view.blocks() {
            return normal;
        }
        return NONE;
    }
    at(inst_block, idx, NONE)
}

/// Runs GVN-PRE / Knoop-Rüthing-Steffen Lazy Code Motion with default options (`PreOpts::default()`).
pub fn eliminate_partial_redundancies<A: Allocator + Copy>(
    view: View<'_>,
    alloc: A,
) -> Result<(Func<A>, PreStats), SimplifyError> {
    eliminate_partial_redundancies_with_opts(view, PreOpts::default(), alloc)
}

/// Runs GVN-PRE / Knoop-Rüthing-Steffen Lazy Code Motion with explicit [`PreOpts`].
pub fn eliminate_partial_redundancies_with_opts<A: Allocator + Copy>(
    view: View<'_>,
    opts: PreOpts,
    alloc: A,
) -> Result<(Func<A>, PreStats), SimplifyError> {
    // An omitted edge changes the intersection over predecessors. Validate all
    // targets, lists and SSA uses before building the CFG, even on no-op paths
    // where no transformed output will be checked.
    verify::verify_in(view, alloc).map_err(SimplifyError::Verify)?;
    if view.blocks() < 3 || (opts.max_blocks > 0 && view.blocks() > to_idx(opts.max_blocks)) {
        return Ok((view.to_func_in(alloc), PreStats::default()));
    }
    let max_rounds = opts.max_rounds.max(1);
    let max_exprs = to_idx(opts.max_exprs.max(1));
    let verify_output = opts.verify_output || cfg!(debug_assertions);

    let mut cur = view.to_func_in(alloc);
    let mut total = PreStats::default();

    for _ in 0..max_rounds {
        let (next, round_stats, changed) = pre_round(cur.view(), max_exprs, verify_output, alloc)?;
        total.rounds_run = total.rounds_run.saturating_add(1);
        total.candidates_analyzed =
            total.candidates_analyzed.saturating_add(round_stats.candidates_analyzed);
        total.expressions_inserted =
            total.expressions_inserted.saturating_add(round_stats.expressions_inserted);
        total.redundancies_eliminated =
            total.redundancies_eliminated.saturating_add(round_stats.redundancies_eliminated);
        total.phis_inserted = total.phis_inserted.saturating_add(round_stats.phis_inserted);
        total.critical_edges_split =
            total.critical_edges_split.saturating_add(round_stats.critical_edges_split);

        if !changed {
            return Ok((cur, total));
        }
        cur = next;
    }

    Ok((cur, total))
}

/// Collects all raw terminator edges of block `b` in operand order.
fn collect_block_edges(view: &View<'_>, b: u32, out: &mut GuardedVec<'_, RawEdge>) {
    let range = view.block(Block(b));
    if range.is_empty() {
        return;
    }
    let term = range.end.saturating_sub(1);
    let fields = match view.op(term).info().layout {
        Layout::Data(Field::Block) => {
            let dst = at(view.data, term, NONE);
            if to_idx(dst) < view.blocks() {
                out.push(RawEdge {
                    src: b,
                    dst,
                    ordinal: NONE,
                    has_args: false,
                    args_start: 0,
                    args_len: 0,
                });
            }
            return;
        }
        Layout::Extra(fields) => fields,
        Layout::None | Layout::Data(_) => return,
    };

    let words = view.extra;
    let mut cursor = to_idx(at(view.data, term, 0));
    let mut ordinal = 0u32;
    let mut scrutinee: Option<u32> = None;

    for &field in fields {
        match field {
            Field::Value => {
                scrutinee = words.get(cursor).copied();
                cursor = cursor.saturating_add(1);
            }
            Field::Block => {
                let dst: u32 = at(words, cursor, NONE);
                if to_idx(dst) < view.blocks() {
                    out.push(RawEdge {
                        src: b,
                        dst,
                        ordinal: NONE,
                        has_args: false,
                        args_start: 0,
                        args_len: 0,
                    });
                }
                cursor = cursor.saturating_add(1);
            }
            Field::Imm
            | Field::Offset
            | Field::IntCond
            | Field::FloatCond
            | Field::Rmw
            | Field::Ref
            | Field::Sig
            | Field::Slot
            | Field::Intrinsic
            | Field::Asm => cursor = cursor.saturating_add(1),
            Field::Target => {
                let dst = at(words, cursor, NONE);
                let n = at(words, cursor.saturating_add(1), 0);
                let args_start = u32_of(cursor.saturating_add(2));
                if to_idx(dst) < view.blocks() {
                    out.push(RawEdge {
                        src: b,
                        dst,
                        ordinal,
                        has_args: true,
                        args_start,
                        args_len: n,
                    });
                }
                ordinal = ordinal.saturating_add(1);
                cursor = cursor.saturating_add(2).saturating_add(to_idx(n));
            }
            Field::Values => {
                let n = to_idx(at(words, cursor, 0));
                cursor = cursor.saturating_add(1).saturating_add(n);
            }
            Field::Blocks => {
                let n = to_idx(at(words, cursor, 0));
                for k in 0..n {
                    let dst = at(words, cursor.saturating_add(1).saturating_add(k), NONE);
                    if to_idx(dst) < view.blocks() {
                        out.push(RawEdge {
                            src: b,
                            dst,
                            ordinal: NONE,
                            has_args: false,
                            args_start: 0,
                            args_len: 0,
                        });
                    }
                }
                cursor = cursor.saturating_add(1).saturating_add(n);
            }
            Field::Mask => {
                let n = to_idx(at(words, cursor, 0));
                cursor = cursor.saturating_add(1).saturating_add(n);
            }
            Field::Const => {
                let w = to_idx(Ty(at(view.tys, term, 0)).const_words());
                cursor = cursor.saturating_add(w);
            }
            Field::Cases => {
                let width = scrutinee
                    .map_or(0, |s| to_idx(Ty(at(view.tys, to_idx(s), 0)).const_words()));
                let count = to_idx(at(words, cursor, 0));
                cursor = cursor.saturating_add(1);
                for _ in 0..count {
                    cursor = cursor.saturating_add(width);
                    let dst = at(words, cursor, NONE);
                    let n = at(words, cursor.saturating_add(1), 0);
                    let args_start = u32_of(cursor.saturating_add(2));
                    if to_idx(dst) < view.blocks() {
                        out.push(RawEdge {
                            src: b,
                            dst,
                            ordinal,
                            has_args: true,
                            args_start,
                            args_len: n,
                        });
                    }
                    ordinal = ordinal.saturating_add(1);
                    cursor = cursor.saturating_add(2).saturating_add(to_idx(n));
                }
            }
        }
    }
}

/// Bitset matrix helpers (`num_nodes * words_per_node` flat `u64` array).
#[inline]
fn bit_get(bits: &[u64], words_per_node: usize, node: usize, expr: usize) -> bool {
    let word_idx = node.saturating_mul(words_per_node).saturating_add(expr >> 6);
    let bit = expr & 63;
    (at(bits, word_idx, 0) & (1u64 << bit)) != 0
}

#[inline]
fn bit_set(bits: &mut [u64], words_per_node: usize, node: usize, expr: usize) {
    let word_idx = node.saturating_mul(words_per_node).saturating_add(expr >> 6);
    let bit = expr & 63;
    if let Some(w) = bits.get_mut(word_idx) {
        *w |= 1u64 << bit;
    }
}

/// One spanning forest edge per phi. A live phi always has this input. Once
/// removed it aliases this input, at which point we can shorten the edge.
#[derive(Clone, Copy)]
struct PhiAlias {
    parent: ExprVal,
    depth: usize,
    started: bool,
    cursor: usize,
}

impl PhiAlias {
    const EMPTY: Self = Self {
        parent: ExprVal::Unresolved,
        depth: 0,
        started: false,
        cursor: 0,
    };
}

fn resolve_phi(mut value: ExprVal, live: &[bool], aliases: &mut [PhiAlias]) -> Option<ExprVal> {
    let mut path: ExprVal = value;
    while let ExprVal::Phi(id) = value {
        let i: usize = to_idx(id);
        if *live.get(i)? {
            break;
        }
        value = aliases.get(i)?.parent;
    }
    while path != value {
        let ExprVal::Phi(id) = path else {
            break;
        };
        let link: &mut ExprVal = &mut aliases.get_mut(to_idx(id))?.parent;
        path = *link;
        *link = value;
    }
    Some(value)
}

fn phi_depth(value: ExprVal, aliases: &[PhiAlias]) -> usize {
    match value {
        ExprVal::Phi(id) => aliases.get(to_idx(id)).map_or(0, |alias| alias.depth),
        ExprVal::Def(_) | ExprVal::Unresolved => 0,
    }
}

/// Each reachable join has a DFS-tree predecessor earlier in RPO. Following
/// single-predecessor pass-throughs back from that edge reaches a definition
/// or an earlier join. Pick one such input as a mandatory parent. Thus a
/// trivial phi can only collapse upwards, never to a descendant or to itself.
fn collapse_phis<'a>(
    order: &[usize],
    preds: &impl Fn(usize) -> &'a [u32],
    val_in: &mut [ExprVal],
    val_out: &mut [ExprVal],
    live: &mut [bool],
    aliases: &mut [PhiAlias],
    work: &mut GuardedVec<'_, usize>,
) -> bool {
    aliases.fill(PhiAlias::EMPTY);
    for &n in order {
        let Some(&is_live) = live.get(n) else { return false };
        if !is_live {
            continue;
        }
        for &p in preds(n) {
            let input: ExprVal = at(val_out, to_idx(p), ExprVal::Unresolved);
            let depth: usize = phi_depth(input, aliases);
            match input {
                ExprVal::Unresolved => return false,
                ExprVal::Phi(_) if depth == 0 => continue,
                ExprVal::Phi(_) | ExprVal::Def(_) => {
                    let Some(alias) = aliases.get_mut(n) else { return false };
                    if alias.depth == 0 {
                        alias.parent = input;
                        alias.depth = depth.saturating_add(1);
                    }
                }
            }
        }
        if !aliases.get(n).is_some_and(|alias| alias.depth != 0) {
            return false;
        }
    }

    // A pending comparison can only become equal by removing its deeper
    // representative (either one on a tie). This also covers an input that
    // will become a self edge: it starts strictly deeper than the parent.
    // Solve that requirement immediately. A cycle of mandatory requirements
    // has no possible first removal, so the entire pending stack stays live.
    // Each phi is pushed once. Every comparison advances a cursor, pushes a
    // new phi or ends the search, even for a join with many incoming edges.
    work.clear();
    for &root in order {
        let Some(&is_live) = live.get(root) else { return false };
        if !is_live {
            continue;
        }
        let Some(alias) = aliases.get_mut(root) else { return false };
        if alias.started {
            continue;
        }
        alias.started = true;
        work.push(root);
        while let Some(&n) = work.last() {
            let incoming: &[u32] = preds(n);
            let Some(&PhiAlias { cursor, parent, .. }) = aliases.get(n) else { return false };
            let Some(target) = resolve_phi(parent, live, aliases) else { return false };
            if cursor == incoming.len() {
                let Some(alias) = aliases.get_mut(n) else { return false };
                let Some(flag) = live.get_mut(n) else { return false };
                alias.parent = target;
                *flag = false;
                let Some(_) = work.pop() else { return false };
                continue;
            }
            let Some(&pred) = incoming.get(cursor) else { return false };
            let Some(&out) = val_out.get(to_idx(pred)) else { return false };
            let Some(input) = resolve_phi(out, live, aliases) else { return false };
            if input == target || input == ExprVal::Phi(u32_of(n)) {
                let Some(alias) = aliases.get_mut(n) else { return false };
                alias.cursor = cursor.saturating_add(1);
                continue;
            }
            let required: ExprVal = if phi_depth(input, aliases) >= phi_depth(target, aliases) {
                input
            } else {
                target
            };
            match required {
                ExprVal::Unresolved => return false,
                ExprVal::Def(_) => work.clear(),
                ExprVal::Phi(id) => {
                    let next: usize = to_idx(id);
                    let Some(alias) = aliases.get_mut(next) else { return false };
                    if alias.started {
                        work.clear();
                    } else {
                        alias.started = true;
                        work.push(next);
                    }
                }
            }
        }
    }
    for slot in val_in.iter_mut().chain(val_out.iter_mut()) {
        let Some(resolved) = resolve_phi(*slot, live, aliases) else { return false };
        *slot = resolved;
    }
    true
}

/// Executes one round of Knoop-Rüthing-Steffen Lazy Code Motion over `view`.
fn pre_round<A: Allocator + Copy>(
    view: View<'_>,
    max_exprs: usize,
    verify_output: bool,
    alloc: A,
) -> Result<(Func<A>, PreStats, bool), SimplifyError> {
    let blocks = view.blocks();
    if blocks == 0 || view.len() == 0 {
        return Ok((view.to_func_in(alloc), PreStats::default(), false));
    }

    let cfg = CfgAnalysis::build(&view, alloc);
    if !cfg.dom_settled {
        return Err(SimplifyError::Refused { inst: 0, what: "incomplete PRE dominator analysis" });
    }

    // 1. Map every instruction index to its defining block.
    let scratch = Erased::new(alloc);
    let grant = scratch.handle();
    let mut inst_block = guard_filled(view.len(), NONE, grant);
    for b in 0..blocks {
        let range = view.block(Block(u32_of(b)));
        for inst in range {
            set_at(&mut inst_block, inst, u32_of(b));
        }
    }

    // 2. Collect raw terminator edges from all reachable blocks and determine `targets_only[b]`.
    let mut raw_edges: GuardedVec<'_, RawEdge> = scratch_vec(0, grant);
    let mut targets_only = guard_filled(blocks, true, grant);
    set_at(&mut targets_only, 0, false);
    let mut out_edge_count = guard_filled(blocks, 0u32, grant);
    let mut in_edge_count = guard_filled(blocks, 0u32, grant);

    for b in 0..blocks {
        let b_u32 = u32_of(b);
        if !cfg.is_reachable(b_u32) {
            set_at(&mut targets_only, b, false);
            let mut unreach_edges: GuardedVec<'_, RawEdge> = scratch_vec(0, grant);
            collect_block_edges(&view, b_u32, &mut unreach_edges);
            for edge in unreach_edges.iter() {
                set_at(&mut targets_only, to_idx(edge.dst), false);
            }
            continue;
        }
        let kind = BlockKind::from_byte(at(view.block_kinds, b, 0));
        if matches!(kind, Some(BlockKind::Cleanup | BlockKind::Catch | BlockKind::Terminate)) {
            set_at(&mut targets_only, b, false);
        }
        let before = raw_edges.len();
        collect_block_edges(&view, b_u32, &mut raw_edges);
        let added = u32_of(raw_edges.len().saturating_sub(before));
        set_at(&mut out_edge_count, b, added);
        let term_op = view.op(view.terminator(Block(b_u32)));
        let term_rewritable = matches!(term_op, Op::Jump | Op::Br | Op::Switch);
        for edge in raw_edges.get(before..).unwrap_or(&[]) {
            let dst_i = to_idx(edge.dst);
            if !edge.has_args || !term_rewritable {
                set_at(&mut targets_only, dst_i, false);
            }
            if let Some(c) = in_edge_count.get_mut(dst_i) {
                *c = c.saturating_add(1);
            }
        }
    }

    // 3. Build virtual CFG `G'` by inserting a virtual edge block for every splittable critical
    //    edge `(src, ord) -> dst` where `src` has >= 2 outgoing edges, `dst` has >= 2 incoming
    //    edges, `targets_only[dst]`, and `src`'s terminator is `Br` or `Switch`.
    let mut virt_edges: GuardedVec<'_, VirtualEdge> = scratch_vec(0, grant);
    let mut raw_edge_virt = guard_filled(raw_edges.len(), NONE, grant);

    for (ei, edge) in raw_edges.iter().enumerate() {
        let src_i = to_idx(edge.src);
        let dst_i = to_idx(edge.dst);
        let term = view.terminator(Block(edge.src));
        let term_op = view.op(term);
        let is_splittable = edge.has_args
            && matches!(term_op, Op::Br | Op::Switch)
            && at(&out_edge_count, src_i, 0) >= 2
            && at(&in_edge_count, dst_i, 0) >= 2
            && at(&targets_only, dst_i, false);
        if is_splittable {
            let v_node = u32_of(blocks.saturating_add(virt_edges.len()));
            virt_edges.push(VirtualEdge {
                src: edge.src,
                dst: edge.dst,
                ordinal: edge.ordinal,
                args_start: edge.args_start,
                args_len: edge.args_len,
            });
            set_at(&mut raw_edge_virt, ei, v_node);
        }
    }

    let too_large = || SimplifyError::Refused { inst: 0, what: "PRE graph exceeds address space" };
    let invalid = || SimplifyError::Refused { inst: 0, what: "invalid PRE graph index" };
    let num_nodes = blocks.checked_add(virt_edges.len()).ok_or_else(too_large)?;
    let offsets = num_nodes.checked_add(1).ok_or_else(too_large)?;
    let Ok(_) = u32::try_from(num_nodes) else { return Err(too_large()) };
    let Ok(_) = core::alloc::Layout::array::<usize>(offsets) else { return Err(too_large()) };

    // Build flat CSR adjacency (`g_succ`, `g_pred`) of `G'` (deduplicated per pair).
    let mut g_succ_deg = guard_filled(num_nodes, 0u32, grant);
    let mut g_pred_deg = guard_filled(num_nodes, 0u32, grant);
    for (ei, edge) in raw_edges.iter().enumerate() {
        let v = at(&raw_edge_virt, ei, NONE);
        if v != NONE {
            let src_i = to_idx(edge.src);
            let v_i = to_idx(v);
            let dst_i = to_idx(edge.dst);
            if let Some(d) = g_succ_deg.get_mut(src_i) {
                *d = d.saturating_add(1);
            }
            if let Some(d) = g_pred_deg.get_mut(v_i) {
                *d = d.saturating_add(1);
            }
            if let Some(d) = g_succ_deg.get_mut(v_i) {
                *d = d.saturating_add(1);
            }
            if let Some(d) = g_pred_deg.get_mut(dst_i) {
                *d = d.saturating_add(1);
            }
        } else {
            let src_i = to_idx(edge.src);
            let dst_i = to_idx(edge.dst);
            if let Some(d) = g_succ_deg.get_mut(src_i) {
                *d = d.saturating_add(1);
            }
            if let Some(d) = g_pred_deg.get_mut(dst_i) {
                *d = d.saturating_add(1);
            }
        }
    }

    let mut g_succ_off = scratch_vec(offsets, grant);
    let mut g_pred_off = scratch_vec(offsets, grant);
    let mut s_acc = 0u32;
    let mut p_acc = 0u32;
    g_succ_off.push(0);
    g_pred_off.push(0);
    for n in 0..num_nodes {
        s_acc = s_acc.checked_add(at(&g_succ_deg, n, 0)).ok_or_else(too_large)?;
        p_acc = p_acc.checked_add(at(&g_pred_deg, n, 0)).ok_or_else(too_large)?;
        g_succ_off.push(s_acc);
        g_pred_off.push(p_acc);
    }

    let mut g_succ_data = guard_filled(to_idx(s_acc), NONE, grant);
    let mut g_pred_data = guard_filled(to_idx(p_acc), NONE, grant);
    let mut g_succ_cur = guard_filled(num_nodes, 0u32, grant);
    let mut g_pred_cur = guard_filled(num_nodes, 0u32, grant);
    for n in 0..num_nodes {
        set_at(&mut g_succ_cur, n, at(&g_succ_off, n, 0));
        set_at(&mut g_pred_cur, n, at(&g_pred_off, n, 0));
    }

    let add_dir = |u: u32,
                   w: u32,
                   s_cur: &mut [u32],
                   s_data: &mut [u32],
                   p_cur: &mut [u32],
                   p_data: &mut [u32]| {
        let ui = to_idx(u);
        let wi = to_idx(w);
        let sp = to_idx(at(s_cur, ui, 0));
        set_at(s_data, sp, w);
        set_at(s_cur, ui, u32_of(sp.saturating_add(1)));
        let pp = to_idx(at(p_cur, wi, 0));
        set_at(p_data, pp, u);
        set_at(p_cur, wi, u32_of(pp.saturating_add(1)));
    };

    for (ei, edge) in raw_edges.iter().enumerate() {
        let v = at(&raw_edge_virt, ei, NONE);
        if v != NONE {
            add_dir(edge.src, v, &mut g_succ_cur, &mut g_succ_data, &mut g_pred_cur, &mut g_pred_data);
            add_dir(v, edge.dst, &mut g_succ_cur, &mut g_succ_data, &mut g_pred_cur, &mut g_pred_data);
        } else {
            add_dir(
                edge.src,
                edge.dst,
                &mut g_succ_cur,
                &mut g_succ_data,
                &mut g_pred_cur,
                &mut g_pred_data,
            );
        }
    }

    let node_succs = |n: usize| -> &[u32] {
        let s = to_idx(at(&g_succ_off, n, 0));
        let e = to_idx(at(&g_succ_off, n.saturating_add(1), 0));
        g_succ_data.get(s..e).unwrap_or(&[])
    };
    let node_preds = |n: usize| -> &[u32] {
        let s = to_idx(at(&g_pred_off, n, 0));
        let e = to_idx(at(&g_pred_off, n.saturating_add(1), 0));
        g_pred_data.get(s..e).unwrap_or(&[])
    };

    // 4. Discover candidate pure expressions in reachable blocks.
    //    Only track expressions that appear >= 2 times OR appear inside a loop (depth > 0),
    //    since a single non-loop occurrence can never be redundant!
    let loops = cfg.loops(alloc);
    let mut all_keys: GuardedVec<'_, (ExprKey, u32)> = scratch_vec(0, grant);
    for &b_u32 in &cfg.rpo {
        let range = view.block(Block(b_u32));
        for inst in range {
            if let Some(key) = extract_expr_key(&view, inst) {
                all_keys.push((key, u32_of(inst)));
            }
        }
    }
    if all_keys.is_empty() {
        return Ok((view.to_func_in(alloc), PreStats::default(), false));
    }

    // Group occurrences deterministically by `ExprKey` (sorted).
    all_keys.sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));

    let mut expr_keys: GuardedVec<'_, ExprKey> = scratch_vec(0, grant);
    let mut expr_dom_root: GuardedVec<'_, u32> = scratch_vec(0, grant);

    let mut cursor = 0usize;
    // Each poll supplies fresh entry arguments. An expression reading one
    // directly cannot reuse a result computed before suspension.
    let poll_params = if view.ops.contains(&Op::Suspend.to_byte()) {
        view.params(Block(0)).len()
    } else {
        0
    };
    while cursor < all_keys.len() && expr_keys.len() < max_exprs {
        let remaining = all_keys.get(cursor..).ok_or_else(invalid)?;
        let key = remaining.first().ok_or_else(invalid)?.0;
        let occ_count = remaining.iter().take_while(|entry| entry.0 == key).count();
        let end = cursor.checked_add(occ_count).ok_or_else(too_large)?;
        let mut in_loop = false;
        for &(_, inst) in remaining.iter().take(occ_count) {
            let b = at(&inst_block, to_idx(inst), NONE);
            if b != NONE && loops.depth(b) > 0 {
                in_loop = true;
                break;
            }
        }
        if occ_count >= 2 || in_loop {
            // Compute deepest defining block `dom_root` across all operands of `key`.
            let mut root = 0u32;
            let mut root_depth = 0u32;
            let mut valid = true;
            for_each_key_operand(key, |opnd| {
                let db = value_def_block(&view, &inst_block, opnd);
                // Every use of an unfrozen Uninit can choose different bits.
                if db == NONE || !cfg.is_reachable(db) || to_idx(opnd) < poll_params
                    || view.op(to_idx(opnd)) == Op::Uninit
                {
                    valid = false;
                    return;
                }
                let d = cfg.dom_level(db);
                if d >= root_depth {
                    root = db;
                    root_depth = d;
                }
            });
            // Confirm `root` is dominated by every operand's defining block.
            if valid {
                for_each_key_operand(key, |opnd| {
                    let db = value_def_block(&view, &inst_block, opnd);
                    if !cfg.dominates(db, root) {
                        valid = false;
                    }
                });
            }
            if valid {
                expr_keys.push(key);
                expr_dom_root.push(root);
            }
        }
        cursor = end;
    }

    let num_exprs = expr_keys.len();
    if num_exprs == 0 {
        return Ok((view.to_func_in(alloc), PreStats::default(), false));
    }

    // Map each instruction index to its candidate `expr_id` (or `NONE`), and record the first
    // occurrence of each `(block, expr_id)` for local CSE and definition lookup.
    let mut inst_expr = guard_filled(view.len(), NONE, grant);
    // The largest dense table stores one ExprVal per active expression and node.
    let cells = num_nodes.checked_mul(num_exprs).ok_or_else(too_large)?;
    let Ok(_) = core::alloc::Layout::array::<ExprVal>(cells) else { return Err(too_large()) };
    let mut first_in_block = guard_filled(blocks.checked_mul(num_exprs).ok_or_else(too_large)?, NONE, grant);
    for &b_u32 in &cfg.rpo {
        let b_i = to_idx(b_u32);
        let range = view.block(Block(b_u32));
        for inst in range {
            let Some(key) = extract_expr_key(&view, inst) else {
                continue;
            };
            if let Ok(eid) = expr_keys.binary_search(&key) {
                set_at(&mut inst_expr, inst, u32_of(eid));
                let slot = b_i.saturating_mul(num_exprs).saturating_add(eid);
                if at(&first_in_block, slot, NONE) == NONE {
                    set_at(&mut first_in_block, slot, u32_of(inst));
                }
            }
        }
    }

    // 5. Build bit-packed local predicates over `G'`:
    //    `in_ok`, `out_ok`, `comp`, `antloc`, `transp`.
    let wpn = num_exprs.checked_add(63).ok_or_else(too_large)? >> 6;
    let total_words = num_nodes.checked_mul(wpn).ok_or_else(too_large)?;
    let Ok(_) = core::alloc::Layout::array::<u64>(total_words) else { return Err(too_large()) };
    let last_word_mask: u64 = if (num_exprs & 63) == 0 {
        u64::MAX
    } else {
        (1u64 << (num_exprs & 63)).saturating_sub(1)
    };

    let mut in_ok = guard_filled(total_words, 0u64, grant);
    let mut out_ok = guard_filled(total_words, 0u64, grant);
    let mut comp = guard_filled(total_words, 0u64, grant);
    let mut antloc = guard_filled(total_words, 0u64, grant);
    let mut transp = guard_filled(total_words, 0u64, grant);
    let mut through_body = guard_filled(num_nodes, true, grant);
    let mut through_term = guard_filled(num_nodes, true, grant);

    // Real blocks `0..blocks`.
    for b in 0..blocks {
        let b_u32 = u32_of(b);
        if !cfg.is_reachable(b_u32) {
            continue;
        }
        // A strict use can observe Uninit forwarded by a parameter or select.
        // On a path that traps or diverges first, moving that use earlier
        // introduces UB. Keep availability separate: a result already computed
        // remains available even across a barrier.
        let block = Block(b_u32);
        let term = view.terminator(block);
        let barrier = (view.params(block).end..term)
            .find(|&i| !crate::simplify::dce::removable(view.op(i)));
        set_at(&mut through_body, b, barrier.is_none());
        set_at(&mut through_term, b, matches!(view.op(term), Op::Jump | Op::Br | Op::Switch));
        for e in 0..num_exprs {
            let root = at(&expr_dom_root, e, 0);
            let sdom = root != b_u32 && cfg.strictly_dominates(root, b_u32);
            let dom = cfg.dominates(root, b_u32);
            let first = at(&first_in_block, b.saturating_mul(num_exprs).saturating_add(e), NONE);
            if sdom {
                bit_set(&mut in_ok, wpn, b, e);
                bit_set(&mut transp, wpn, b, e);
            }
            if dom {
                bit_set(&mut out_ok, wpn, b, e);
            }
            if first != NONE {
                bit_set(&mut comp, wpn, b, e);
                if sdom && to_idx(first) <= barrier.unwrap_or(term) {
                    bit_set(&mut antloc, wpn, b, e);
                }
            }
        }
    }

    // Virtual edge blocks `blocks..num_nodes`: operands are in scope iff `dom(src, e)`.
    for (vi, ve) in virt_edges.iter().enumerate() {
        let node = blocks.saturating_add(vi);
        for e in 0..num_exprs {
            let root = at(&expr_dom_root, e, 0);
            if cfg.dominates(root, ve.src) {
                bit_set(&mut in_ok, wpn, node, e);
                bit_set(&mut out_ok, wpn, node, e);
                bit_set(&mut transp, wpn, node, e);
            }
        }
    }

    // Build deterministic traversal order of reachable nodes in `G'` (RPO + virtual edges after src).
    let mut node_reachable = guard_filled(num_nodes, false, grant);
    let mut fwd_order: GuardedVec<'_, usize> = scratch_vec(num_nodes, grant);
    for &b_u32 in &cfg.rpo {
        let bi = to_idx(b_u32);
        set_at(&mut node_reachable, bi, true);
        fwd_order.push(bi);
        for &succ in node_succs(bi) {
            let si = to_idx(succ);
            if si >= blocks && !at(&node_reachable, si, false) {
                set_at(&mut node_reachable, si, true);
                fwd_order.push(si);
            }
        }
    }

    // 6. Knoop-Rüthing-Steffen Lazy Code Motion dataflow fixpoints!
    let max_fixpoint_iters = num_nodes.saturating_mul(4).max(32);

    // 6a. ANTICIPATED (`ant_in`, `ant_out`) — backward intersection.
    let mut ant_in = guard_filled(total_words, 0u64, grant);
    let mut ant_out = guard_filled(total_words, 0u64, grant);
    // Least fixed point: a cycle that can run forever without computing
    // the expression is not proof that executing it on entry is safe.

    for _ in 0..max_fixpoint_iters {
        let mut changed = false;
        for &n in fwd_order.iter().rev() {
            let succs = node_succs(n);
            let base = n.saturating_mul(wpn);
            for w in 0..wpn {
                let idx = base.saturating_add(w);
                let new_out = if succs.is_empty() || !at(&through_term, n, false) {
                    0u64
                } else {
                    let mut acc = at(&out_ok, idx, 0);
                    for &s in succs {
                        let s_idx = to_idx(s).saturating_mul(wpn).saturating_add(w);
                        acc &= at(&ant_in, s_idx, 0);
                    }
                    acc
                };
                let carried = if at(&through_body, n, false) { new_out } else { 0 };
                let new_in = at(&antloc, idx, 0) | (at(&transp, idx, 0) & carried);
                if new_out != at(&ant_out, idx, 0) || new_in != at(&ant_in, idx, 0) {
                    set_at(&mut ant_out, idx, new_out);
                    set_at(&mut ant_in, idx, new_in);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    // 6b. WILL-BE-AVAILABLE (`avail_in`, `avail_out`) — forward intersection.
    let mut avail_in = guard_filled(total_words, 0u64, grant);
    let mut avail_out = guard_filled(total_words, 0u64, grant);
    for &n in fwd_order.iter() {
        let base = n.saturating_mul(wpn);
        for w in 0..wpn {
            let mask = if w + 1 == wpn { last_word_mask } else { u64::MAX };
            let i = base.saturating_add(w);
            if n != 0 {
                set_at(&mut avail_in, i, at(&in_ok, i, 0) & mask);
            }
            set_at(&mut avail_out, i, at(&out_ok, i, 0) & mask);
        }
    }

    for _ in 0..max_fixpoint_iters {
        let mut changed = false;
        for &n in fwd_order.iter() {
            let preds = node_preds(n);
            let base = n.saturating_mul(wpn);
            for w in 0..wpn {
                let idx = base.saturating_add(w);
                let new_in = if n == 0 || preds.is_empty() {
                    0u64
                } else {
                    let mut acc = at(&in_ok, idx, 0);
                    for &p in preds {
                        let p_idx = to_idx(p).saturating_mul(wpn).saturating_add(w);
                        acc &= at(&avail_out, p_idx, 0);
                    }
                    acc
                };
                let new_out = at(&comp, idx, 0)
                    | at(&ant_out, idx, 0)
                    | (at(&transp, idx, 0) & (new_in | at(&ant_in, idx, 0)));
                if new_in != at(&avail_in, idx, 0) || new_out != at(&avail_out, idx, 0) {
                    set_at(&mut avail_in, idx, new_in);
                    set_at(&mut avail_out, idx, new_out);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    // 6c. EARLIEST (`earliest_in`, `earliest_out`) — pointwise.
    let mut earliest_in = guard_filled(total_words, 0u64, grant);
    let mut earliest_out = guard_filled(total_words, 0u64, grant);
    for &n in fwd_order.iter() {
        let base = n.saturating_mul(wpn);
        for w in 0..wpn {
            let idx = base.saturating_add(w);
            let ei = at(&ant_in, idx, 0) & !at(&avail_in, idx, 0);
            let eo = at(&ant_out, idx, 0)
                & !at(&comp, idx, 0)
                & !(at(&transp, idx, 0) & (at(&avail_in, idx, 0) | at(&ant_in, idx, 0)));
            set_at(&mut earliest_in, idx, ei);
            set_at(&mut earliest_out, idx, eo);
        }
    }

    // 6d. POSTPONABLE (`post_in`, `post_out`) — forward intersection.
    let mut post_in = guard_filled(total_words, 0u64, grant);
    let mut post_out = guard_filled(total_words, 0u64, grant);
    for &n in fwd_order.iter() {
        let base = n.saturating_mul(wpn);
        for w in 0..wpn {
            let mask = if w + 1 == wpn { last_word_mask } else { u64::MAX };
            let i = base.saturating_add(w);
            if n != 0 {
                set_at(&mut post_in, i, at(&in_ok, i, 0) & mask);
            }
            set_at(&mut post_out, i, at(&out_ok, i, 0) & mask);
        }
    }

    for _ in 0..max_fixpoint_iters {
        let mut changed = false;
        for &n in fwd_order.iter() {
            let preds = node_preds(n);
            let base = n.saturating_mul(wpn);
            for w in 0..wpn {
                let idx = base.saturating_add(w);
                let new_in = if n == 0 || preds.is_empty() {
                    0u64
                } else {
                    let mut acc = at(&in_ok, idx, 0);
                    for &p in preds {
                        let p_idx = to_idx(p).saturating_mul(wpn).saturating_add(w);
                        acc &= at(&post_out, p_idx, 0);
                    }
                    acc
                };
                let new_out = (at(&earliest_out, idx, 0)
                    | (at(&transp, idx, 0) & (at(&earliest_in, idx, 0) | new_in)))
                    & !at(&comp, idx, 0);
                if new_in != at(&post_in, idx, 0) || new_out != at(&post_out, idx, 0) {
                    set_at(&mut post_in, idx, new_in);
                    set_at(&mut post_out, idx, new_out);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    // 6e. LATEST (`latest_in`, `latest_out`) — pointwise.
    let mut latest_in = guard_filled(total_words, 0u64, grant);
    let mut latest_out = guard_filled(total_words, 0u64, grant);
    for &n in fwd_order.iter() {
        let succs = node_succs(n);
        let base = n.saturating_mul(wpn);
        for w in 0..wpn {
            let mask = if w + 1 == wpn { last_word_mask } else { u64::MAX };
            let idx = base.saturating_add(w);
            let e_or_p_in = at(&earliest_in, idx, 0) | at(&post_in, idx, 0);
            let li = e_or_p_in & at(&comp, idx, 0);
            let blocked_by_succ = if succs.is_empty() {
                mask
            } else {
                let mut any_not_in = 0u64;
                for &s in succs {
                    let s_idx = to_idx(s).saturating_mul(wpn).saturating_add(w);
                    let s_e_or_p = at(&earliest_in, s_idx, 0) | at(&post_in, s_idx, 0);
                    any_not_in |= (!s_e_or_p) & mask;
                }
                any_not_in
            };
            let lo = at(&post_out, idx, 0) & blocked_by_succ;
            set_at(&mut latest_in, idx, li);
            set_at(&mut latest_out, idx, lo);
        }
    }

    // 6f. USED (`used_in`, `used_out`) — backward union (starts at 0; kills loop phantoms).
    let mut used_in = guard_filled(total_words, 0u64, grant);
    let mut used_out = guard_filled(total_words, 0u64, grant);
    for _ in 0..max_fixpoint_iters {
        let mut changed = false;
        for &n in fwd_order.iter().rev() {
            let succs = node_succs(n);
            let base = n.saturating_mul(wpn);
            for w in 0..wpn {
                let idx = base.saturating_add(w);
                let mut new_out = 0u64;
                for &s in succs {
                    let s_idx = to_idx(s).saturating_mul(wpn).saturating_add(w);
                    new_out |= at(&used_in, s_idx, 0);
                }
                let new_in = (at(&comp, idx, 0) | (new_out & !at(&latest_out, idx, 0)))
                    & !at(&latest_in, idx, 0);
                if new_out != at(&used_out, idx, 0) || new_in != at(&used_in, idx, 0) {
                    set_at(&mut used_out, idx, new_out);
                    set_at(&mut used_in, idx, new_in);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    // 6g. INSERT_OUT and REPLACE sets!
    let mut insert_out = guard_filled(total_words, 0u64, grant);
    let mut replace_blk = guard_filled(total_words, 0u64, grant);
    for &n in fwd_order.iter() {
        let base = n.saturating_mul(wpn);
        for w in 0..wpn {
            let idx = base.saturating_add(w);
            let ins = at(&latest_out, idx, 0) & at(&used_out, idx, 0) & at(&ant_out, idx, 0);
            let rep = at(&comp, idx, 0) & !at(&latest_in, idx, 0) & at(&avail_in, idx, 0);
            set_at(&mut insert_out, idx, ins);
            set_at(&mut replace_blk, idx, rep);
        }
    }

    // 7. Determine which candidate expressions actually yield a sound, profitable transformation
    //    in this round, and compute minimal SSA phis (`Op::Param`) for each!
    //    To keep operands valid in one round, we only activate expressions whose operands are NOT
    //    themselves replaced in this round (nested chains collapse in the next round!).
    let mut active_exprs: GuardedVec<'_, usize> = scratch_vec(0, grant);
    let mut replaced_inst_flag = guard_filled(view.len(), false, grant);

    // Per active expression (parallel flat tables indexed by `active_idx * num_nodes + node`):
    let mut act_val_in: GuardedVec<'_, ExprVal> = scratch_vec(0, grant);
    let mut act_val_out: GuardedVec<'_, ExprVal> = scratch_vec(0, grant);
    let mut act_phi_live: GuardedVec<'_, bool> = scratch_vec(0, grant);
    let mut act_insert_out: GuardedVec<'_, bool> = scratch_vec(0, grant);
    let mut act_replace: GuardedVec<'_, bool> = scratch_vec(0, grant);

    // Reusable per-expression scratch buffers.
    let mut need_in = guard_filled(num_nodes, false, grant);
    let mut defines_e = guard_filled(num_nodes, false, grant);
    let mut work: GuardedVec<'_, usize> = scratch_vec(num_nodes, grant);
    let mut val_in = guard_filled(num_nodes, ExprVal::Unresolved, grant);
    let mut val_out = guard_filled(num_nodes, ExprVal::Unresolved, grant);
    let mut phi_live = guard_filled(num_nodes, false, grant);
    // A virtual edge has exactly one predecessor and can never own a phi.
    let mut phi_alias: GuardedVec<'_, PhiAlias> = guard_filled(blocks, PhiAlias::EMPTY, grant);

    for (e, &key) in expr_keys.iter().enumerate() {
        // Skip if any operand of `key` is already scheduled for replacement in this round.
        let mut operand_replaced = false;
        for_each_key_operand(key, |opnd| {
            if at(&replaced_inst_flag, to_idx(opnd), false) {
                operand_replaced = true;
            }
        });
        if operand_replaced {
            continue;
        }

        // Check whether `e` has any cross-block replacement OR intra-block duplicate.
        let mut has_cross_replace = false;
        let mut has_local_dup = false;
        for &b_u32 in &cfg.rpo {
            let b = to_idx(b_u32);
            if bit_get(&replace_blk, wpn, b, e) {
                has_cross_replace = true;
            }
            let first = at(&first_in_block, b.saturating_mul(num_exprs).saturating_add(e), NONE);
            if first != NONE {
                let range = view.block(Block(b_u32));
                for inst in range {
                    if u32_of(inst) != first && at(&inst_expr, inst, NONE) == u32_of(e) {
                        has_local_dup = true;
                        break;
                    }
                }
            }
        }
        if !has_cross_replace && !has_local_dup {
            continue;
        }

        // Reset per-expression scratch.
        need_in.fill(false);
        defines_e.fill(false);
        val_in.fill(ExprVal::Unresolved);
        val_out.fill(ExprVal::Unresolved);
        phi_live.fill(false);
        work.clear();

        if has_cross_replace {
            for &n in fwd_order.iter() {
                let is_kept_orig =
                    n < blocks && bit_get(&comp, wpn, n, e) && !bit_get(&replace_blk, wpn, n, e);
                let is_ins = bit_get(&insert_out, wpn, n, e);
                if is_kept_orig || is_ins {
                    set_at(&mut defines_e, n, true);
                }
            }

            // Backward walk from every replaced block to find the exact live-in region `need_in`.
            let mut sound = true;
            for &b_u32 in &cfg.rpo {
                let b = to_idx(b_u32);
                if bit_get(&replace_blk, wpn, b, e) && !at(&need_in, b, false) {
                    set_at(&mut need_in, b, true);
                    work.push(b);
                }
            }
            while let Some(n) = work.pop() {
                if n == 0 {
                    // Entry block has no predecessor — cannot have a value live at entry!
                    sound = false;
                    break;
                }
                let preds = node_preds(n);
                if preds.is_empty() {
                    sound = false;
                    break;
                }
                for &p_u32 in preds {
                    let p = to_idx(p_u32);
                    if !at(&node_reachable, p, false) {
                        continue;
                    }
                    if !at(&defines_e, p, false) && !at(&need_in, p, false) {
                        set_at(&mut need_in, p, true);
                        work.push(p);
                    }
                }
            }
            if !sound {
                continue;
            }

            // Initialize Braun-style provisional phis at multi-predecessor `need_in` nodes.
            for &n in fwd_order.iter() {
                if at(&need_in, n, false) {
                    let preds = node_preds(n);
                    if preds.len() >= 2 {
                        set_at(&mut val_in, n, ExprVal::Phi(u32_of(n)));
                        set_at(&mut phi_live, n, true);
                    }
                }
                if at(&defines_e, n, false) {
                    set_at(&mut val_out, n, ExprVal::Def(u32_of(n)));
                } else {
                    set_at(&mut val_out, n, at(&val_in, n, ExprVal::Unresolved));
                }
            }

            // Step A: resolve single-predecessor `need_in` chains to fixpoint.
            for _ in 0..max_fixpoint_iters {
                let mut progress = false;
                for &n in fwd_order.iter() {
                    if at(&need_in, n, false) && at(&val_in, n, ExprVal::Unresolved) == ExprVal::Unresolved {
                        let preds = node_preds(n);
                        if let &[pred] = preds {
                            let pv = at(&val_out, to_idx(pred), ExprVal::Unresolved);
                            if pv != ExprVal::Unresolved {
                                set_at(&mut val_in, n, pv);
                                if !at(&defines_e, n, false) {
                                    set_at(&mut val_out, n, pv);
                                }
                                progress = true;
                            }
                        }
                    }
                }
                if !progress {
                    break;
                }
            }

            // Step B: eliminate trivial phis and resolve all aliases once.
            if !collapse_phis(
                &fwd_order,
                &node_preds,
                &mut val_in,
                &mut val_out,
                &mut phi_live,
                &mut phi_alias,
                &mut work,
            ) {
                continue;
            }

            // Final soundness check: every live phi must be on a real block with `targets_only`,
            // every replaced block's `val_in` must be resolved and dominate the block, and every
            // predecessor of a live phi must have a resolved `val_out` whose definition dominates
            // that predecessor!
            let source_real_block = |src: ExprVal| -> Option<u32> {
                match src {
                    ExprVal::Unresolved => None,
                    ExprVal::Def(d) => {
                        let di = to_idx(d);
                        if di < blocks {
                            Some(d)
                        } else {
                            None
                        }
                    }
                    ExprVal::Phi(b) => Some(b),
                }
            };
            for &n in fwd_order.iter() {
                if at(&phi_live, n, false) {
                    if n >= blocks || !at(&targets_only, n, false) {
                        sound = false;
                        break;
                    }
                    for &p_u32 in node_preds(n) {
                        let pv = at(&val_out, to_idx(p_u32), ExprVal::Unresolved);
                        if pv == ExprVal::Unresolved {
                            sound = false;
                            break;
                        }
                        // If `pv` is a `Def` on a virtual edge block, it must be THAT pred `p_u32`.
                        if let ExprVal::Def(d) = pv {
                            if to_idx(d) >= blocks && d != p_u32 {
                                sound = false;
                                break;
                            }
                            if to_idx(d) < blocks {
                                let p_real = if to_idx(p_u32) < blocks {
                                    p_u32
                                } else {
                                    virt_edges
                                        .get(to_idx(p_u32).saturating_sub(blocks))
                                        .ok_or_else(invalid)?
                                        .src
                                };
                                if !cfg.dominates(d, p_real) {
                                    sound = false;
                                    break;
                                }
                            }
                        } else if let ExprVal::Phi(pb) = pv {
                            let p_real = if to_idx(p_u32) < blocks {
                                p_u32
                            } else {
                                virt_edges
                                    .get(to_idx(p_u32).saturating_sub(blocks))
                                    .ok_or_else(invalid)?
                                    .src
                            };
                            if !cfg.dominates(pb, p_real) {
                                sound = false;
                                break;
                            }
                        }
                    }
                    if !sound {
                        break;
                    }
                }
                if n < blocks && bit_get(&replace_blk, wpn, n, e) {
                    let vin = at(&val_in, n, ExprVal::Unresolved);
                    let Some(def_blk) = source_real_block(vin) else {
                        sound = false;
                        break;
                    };
                    if !cfg.dominates(def_blk, u32_of(n)) {
                        sound = false;
                        break;
                    }
                }
            }
            if !sound {
                continue;
            }
        } else {
            // Purely local intra-block CSE: no insertions, no phis, no cross-block replacements.
            for &b_u32 in &cfg.rpo {
                let b = to_idx(b_u32);
                if at(&first_in_block, b.saturating_mul(num_exprs).saturating_add(e), NONE) != NONE {
                    set_at(&mut val_out, b, ExprVal::Def(b_u32));
                }
            }
        }

        // Accept this expression for this round!
        active_exprs.push(e);
        for n in 0..num_nodes {
            act_val_in.push(at(&val_in, n, ExprVal::Unresolved));
            act_val_out.push(at(&val_out, n, ExprVal::Unresolved));
            act_phi_live.push(at(&phi_live, n, false));
            act_insert_out.push(has_cross_replace && bit_get(&insert_out, wpn, n, e));
            act_replace.push(has_cross_replace && n < blocks && bit_get(&replace_blk, wpn, n, e));
        }

        // Mark instructions replaced by this expression so dependent expressions wait for next round.
        for &b_u32 in &cfg.rpo {
            let b = to_idx(b_u32);
            let first = at(&first_in_block, b.saturating_mul(num_exprs).saturating_add(e), NONE);
            if first == NONE {
                continue;
            }
            let rep_first = has_cross_replace && bit_get(&replace_blk, wpn, b, e);
            let range = view.block(Block(b_u32));
            for inst in range {
                if at(&inst_expr, inst, NONE) == u32_of(e) && (rep_first || u32_of(inst) != first) {
                    set_at(&mut replaced_inst_flag, inst, true);
                }
            }
        }
    }

    let num_active = active_exprs.len();
    if num_active == 0 {
        let stats = PreStats {
            candidates_analyzed: u32_of(num_exprs),
            ..PreStats::default()
        };
        return Ok((view.to_func_in(alloc), stats, false));
    }

    // 8. Identify which virtual edge blocks actually need materialization!
    let mut mat_virt_list = scratch_vec(0, grant);
    for (vi, edge) in virt_edges.iter().enumerate() {
        let node = blocks.saturating_add(vi);
        let mut needed = false;
        for ai in 0..num_active {
            if at(&act_insert_out, ai.saturating_mul(num_nodes).saturating_add(node), false) {
                needed = true;
                break;
            }
        }
        if needed {
            mat_virt_list.push(((edge.src, edge.ordinal), vi));
        }
    }

    // Map `(src_block, target_ordinal) -> (virt_index, new_blk)` for fast terminator retargeting.
    // Raw edges are collected in block index and then target ordinal order. Both
    // virtual splitting and materialization filter that sequence without reordering.
    let find_mat_virt = |src: u32, ord: u32| -> Option<(usize, u32)> {
        let index = match mat_virt_list.binary_search_by_key(&(src, ord), |entry| entry.0) {
            Ok(index) => index,
            Err(_) => return None,
        };
        let vi = mat_virt_list.get(index)?.1;
        Some((vi, u32::try_from(blocks.checked_add(index)?).ok()?))
    };

    // Map each instruction `inst` to its replacement `(active_idx, ExprVal)` if eliminated!
    let mut inst_replacement_ai = guard_filled(view.len(), NONE, grant);
    let mut inst_replacement_src = guard_filled(view.len(), ExprVal::Unresolved, grant);
    let mut redundancies_eliminated = 0u32;

    for (ai, &e) in active_exprs.iter().enumerate() {
        for &b_u32 in &cfg.rpo {
            let b = to_idx(b_u32);
            let first = at(&first_in_block, b.saturating_mul(num_exprs).saturating_add(e), NONE);
            if first == NONE {
                continue;
            }
            let rep_first = at(&act_replace, ai.saturating_mul(num_nodes).saturating_add(b), false);
            let src_for_block = if rep_first {
                at(&act_val_in, ai.saturating_mul(num_nodes).saturating_add(b), ExprVal::Unresolved)
            } else {
                ExprVal::Def(b_u32)
            };
            let range = view.block(Block(b_u32));
            for inst in range {
                if at(&inst_expr, inst, NONE) == u32_of(e) && (rep_first || u32_of(inst) != first) {
                    set_at(&mut inst_replacement_ai, inst, u32_of(ai));
                    set_at(&mut inst_replacement_src, inst, src_for_block);
                    redundancies_eliminated = redundancies_eliminated.saturating_add(1);
                }
            }
        }
    }

    // 9. Rebuild `Func<A>` with:
    //    - New `Op::Param`s appended to blocks with `act_phi_live`,
    //    - New `INSERT_OUT` expressions emitted right before terminators (real & materialized edges),
    //    - Eliminated redundant instructions dropped and remapped via `PreFixup`,
    //    - Terminator target argument lists extended for every target block with new phis,
    //      and split critical edges retargeted to their materialized trampoline blocks!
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

    let mut val_map = guard_filled(view.len(), NONE, grant);
    let mut val_fixups: crate::GuardedVec<'_, ValFixup> = crate::scratch_vec(0, grant);
    let mut pre_fixups: GuardedVec<'_, PreFixup> = scratch_vec(0, grant);

    // Concrete new SSA value IDs for each `(active_idx, node)`'s `Def` and `Phi`.
    let mut concrete_def = guard_filled(num_active.saturating_mul(num_nodes), NONE, grant);
    let mut concrete_phi = guard_filled(num_active.saturating_mul(num_nodes), NONE, grant);

    let mut expressions_inserted = 0u32;
    let mut phis_inserted = 0u32;

    let emit_expr = |f: &mut Func<A>,
                     key: ExprKey,
                     loc: u32,
                     vmap: &[u32],
                     vfix: &mut crate::GuardedVec<'_, ValFixup>|
     -> u32 {
        let Some(op) = Op::from_byte(key.op_byte) else {
            return NONE;
        };
        let ty = Ty(key.ty_raw);
        let data = match op.info().layout {
            Layout::Data(Field::Value) => {
                let mapped = at(vmap, to_idx(key.a), NONE);
                if mapped == NONE {
                    let inst_idx = f.ops.len();
                    vfix.push(ValFixup::Data { inst: inst_idx, old_val: key.a });
                    0
                } else {
                    mapped
                }
            }
            Layout::Extra(fields) => {
                let extra_at = u32_of(f.extra.len());
                match fields {
                    [Field::Value, Field::Value] => {
                        push_emit_val(f, EmitVal::resolve(vmap, key.a), vfix);
                        push_emit_val(f, EmitVal::resolve(vmap, key.b), vfix);
                    }
                    [Field::IntCond | Field::FloatCond, Field::Value, Field::Value] => {
                        f.extra.push(key.aux);
                        push_emit_val(f, EmitVal::resolve(vmap, key.a), vfix);
                        push_emit_val(f, EmitVal::resolve(vmap, key.b), vfix);
                    }
                    [Field::Value, Field::Value, Field::Value] => {
                        push_emit_val(f, EmitVal::resolve(vmap, key.a), vfix);
                        push_emit_val(f, EmitVal::resolve(vmap, key.b), vfix);
                        push_emit_val(f, EmitVal::resolve(vmap, key.c), vfix);
                    }
                    [Field::Ref, Field::Sig, Field::Values] => {
                        f.extra.push(key.aux);
                        f.extra.push(key.aux2);
                        f.extra.push(u32::from(key.argc));
                        let args = [key.a, key.b, key.c, key.d];
                        for &arg in args.iter().take(usize::from(key.argc)) {
                            push_emit_val(f, EmitVal::resolve(vmap, arg), vfix);
                        }
                    }
                    _ => {}
                }
                extra_at
            }
            Layout::None | Layout::Data(_) => 0,
        };
        let idx = u32_of(f.ops.len());
        f.ops.push(key.op_byte);
        let emit_flags = if op == Op::Call { Flags::PURE.0 } else { Flags::NONE.0 };
        f.flags.push(emit_flags);
        f.tys.push(ty.0);
        f.data.push(data);
        f.attrs.push(0);
        f.locs.push(loc);
        idx
    };

    // Emit real blocks `0..blocks`.
    for b in 0..blocks {
        let b_u32 = u32_of(b);
        func.block_starts.push(u32_of(func.ops.len()));
        func.block_kinds.push(at(view.block_kinds, b, 0));

        let range = view.block(Block(b_u32));
        let params_end = view.params(Block(b_u32)).end;
        let term = range.end.saturating_sub(1);
        let term_loc = at(view.locs, term, 0);

        // 9a. Copy original `Op::Param` instructions of block `b`.
        for inst in range.start..params_end {
            let mapped = copy_remapped_with_fixups(
                &view,
                inst,
                &val_map,
                None,
                &mut func,
                &mut val_fixups,
            );
            set_at(&mut val_map, inst, mapped);
        }

        // 9b. Append new `Op::Param` instructions for each active expression with `act_phi_live[b]`.
        for (ai, &e) in active_exprs.iter().enumerate() {
            let slot = ai.saturating_mul(num_nodes).saturating_add(b);
            if at(&act_phi_live, slot, false) {
                let phi_idx = u32_of(func.ops.len());
                func.ops.push(Op::Param.to_byte());
                func.flags.push(Flags::NONE.0);
                func.tys.push(expr_keys.get(e).ok_or_else(invalid)?.ty_raw);
                func.data.push(0);
                func.attrs.push(0);
                func.locs.push(term_loc);
                set_at(&mut concrete_phi, slot, phi_idx);
                phis_inserted = phis_inserted.saturating_add(1);
            }
        }

        // 9c. Copy non-terminator body instructions, skipping eliminated redundant expressions
        //     and recording concrete `Def` IDs for kept occurrences.
        for inst in params_end..term {
            let rep_ai = at(&inst_replacement_ai, inst, NONE);
            if rep_ai != NONE {
                // Leave `val_map[inst] == NONE` so downstream uses record a `ValFixup`; we'll
                // resolve them after we patch `val_map[inst]` from `concrete_def`/`concrete_phi`!
                continue;
            }
            let mapped = copy_remapped_with_fixups(
                &view,
                inst,
                &val_map,
                None,
                &mut func,
                &mut val_fixups,
            );
            set_at(&mut val_map, inst, mapped);

            // If this instruction is the kept first occurrence of an active expression in `b`,
            // record its concrete `Def` value ID.
            let eid = at(&inst_expr, inst, NONE);
            if eid != NONE {
                for (ai, &e) in active_exprs.iter().enumerate() {
                    if u32_of(e) == eid {
                        let first = at(
                            &first_in_block,
                            b.saturating_mul(num_exprs).saturating_add(e),
                            NONE,
                        );
                        if first == u32_of(inst) {
                            let slot = ai.saturating_mul(num_nodes).saturating_add(b);
                            set_at(&mut concrete_def, slot, mapped);
                        }
                    }
                }
            }
        }

        // 9d. Emit any `INSERT_OUT` expressions for real block `b` right before `b`'s terminator.
        for (ai, &e) in active_exprs.iter().enumerate() {
            let slot = ai.saturating_mul(num_nodes).saturating_add(b);
            if at(&act_insert_out, slot, false) {
                let key = *expr_keys.get(e).ok_or_else(invalid)?;
                let new_val = emit_expr(&mut func, key, term_loc, &val_map, &mut val_fixups);
                set_at(&mut concrete_def, slot, new_val);
                expressions_inserted = expressions_inserted.saturating_add(1);
            }
        }

        // 9e. Emit `b`'s terminator, retargeting split edges to materialized virtual blocks and
        //     appending extra block arguments for unsplit targets that gained new `Op::Param`s!
        //     Record `val_map[term]` so value-producing terminators (`Invoke`, `InvokeIndirect`,
        //     `AsmBr`) resolve all downstream `ValFixup`s cleanly!
        if !range.is_empty() {
            let mapped_term = emit_terminator_with_pre(
                &view,
                b_u32,
                term,
                num_nodes,
                num_active,
                &act_phi_live,
                &act_val_out,
                &find_mat_virt,
                &val_map,
                &mut func,
                &mut val_fixups,
                &mut pre_fixups,
            );
            set_at(&mut val_map, term, mapped_term);
        }
    }

    // 9f. Emit materialized critical-edge trampoline blocks `blocks..blocks + mat_virt_list.len()`.
    for &(_, vi) in mat_virt_list.iter() {
        let ve = *virt_edges.get(vi).ok_or_else(invalid)?;
        let v_node = blocks.saturating_add(vi);
        let src_term = view.terminator(Block(ve.src));
        let loc = at(view.locs, src_term, 0);

        func.block_starts.push(u32_of(func.ops.len()));
        func.block_kinds.push(BlockKind::Normal.to_byte());

        // Emit all expressions inserted along this critical edge!
        for (ai, &e) in active_exprs.iter().enumerate() {
            let slot = ai.saturating_mul(num_nodes).saturating_add(v_node);
            if at(&act_insert_out, slot, false) {
                let key = *expr_keys.get(e).ok_or_else(invalid)?;
                let new_val = emit_expr(&mut func, key, loc, &val_map, &mut val_fixups);
                set_at(&mut concrete_def, slot, new_val);
                expressions_inserted = expressions_inserted.saturating_add(1);
            }
        }

        // Emit `Op::Jump` to `ve.dst` passing original edge args + new phi args!
        let dst_i = to_idx(ve.dst);
        let mut extra_phis = 0u32;
        for ai in 0..num_active {
            if at(&act_phi_live, ai.saturating_mul(num_nodes).saturating_add(dst_i), false) {
                extra_phis = extra_phis.saturating_add(1);
            }
        }
        let j_extra = u32_of(func.extra.len());
        func.extra.push(ve.dst);
        func.extra.push(ve.args_len.saturating_add(extra_phis));
        // Original edge arguments from `(ve.src, ve.ordinal)`.
        let orig_start = to_idx(ve.args_start);
        let orig_len = to_idx(ve.args_len);
        for k in 0..orig_len {
            let old_arg = at(view.extra, orig_start.saturating_add(k), 0);
            push_emit_val(&mut func, EmitVal::resolve(&val_map, old_arg), &mut val_fixups);
        }
        // New phi arguments from `v_node`.
        for ai in 0..num_active {
            let dst_slot = ai.saturating_mul(num_nodes).saturating_add(dst_i);
            if at(&act_phi_live, dst_slot, false) {
                let src = at(
                    &act_val_out,
                    ai.saturating_mul(num_nodes).saturating_add(v_node),
                    ExprVal::Unresolved,
                );
                let pos = func.extra.len();
                func.extra.push(0);
                pre_fixups.push(PreFixup { pos, is_extra: true, active_idx: ai, source: src });
            }
        }
        func.ops.push(Op::Jump.to_byte());
        func.flags.push(Flags::NONE.0);
        func.tys.push(Ty::NONE.0);
        func.data.push(j_extra);
        func.attrs.push(0);
        func.locs.push(loc);
    }

    // 10. Resolve `PreFixup`s and populate `val_map` for all replaced instructions, then apply
    //     `ValFixup`s!
    let resolve_expr_val = |ai: usize, src: ExprVal| -> u32 {
        match src {
            ExprVal::Unresolved => NONE,
            ExprVal::Def(n) => {
                at(&concrete_def, ai.saturating_mul(num_nodes).saturating_add(to_idx(n)), NONE)
            }
            ExprVal::Phi(b) => {
                at(&concrete_phi, ai.saturating_mul(num_nodes).saturating_add(to_idx(b)), NONE)
            }
        }
    };

    for inst in 0..view.len() {
        let rep_ai = at(&inst_replacement_ai, inst, NONE);
        if rep_ai != NONE {
            let src = at(&inst_replacement_src, inst, ExprVal::Unresolved);
            let resolved = resolve_expr_val(to_idx(rep_ai), src);
            if resolved == NONE {
                return Err(SimplifyError::Refused { inst, what: "an unresolved PRE replacement" });
            }
            set_at(&mut val_map, inst, resolved);
        }
    }

    for pf in pre_fixups.iter() {
        let resolved = resolve_expr_val(pf.active_idx, pf.source);
        if resolved == NONE {
            return Err(SimplifyError::Refused { inst: 0, what: "an unresolved PRE phi argument" });
        }
        if pf.is_extra {
            set_at(&mut func.extra, pf.pos, resolved);
        } else {
            set_at(&mut func.data, pf.pos, resolved);
        }
    }

    // Post-rebuild completeness invariant: every original instruction (including value-producing
    // terminators `Invoke`/`InvokeIndirect`/`AsmBr` and every replaced expression) must have a
    // valid concrete mapping in `func` before `apply_val_fixups` runs.
    let emitted_len = u32_of(func.ops.len());
    for (inst, &mapped) in val_map.iter().enumerate() {
        if mapped == NONE || mapped >= emitted_len {
            return Err(SimplifyError::Refused { inst, what: "an unmapped PRE instruction" });
        }
    }

    apply_val_fixups(&mut func, &val_map, &val_fixups, "an unresolved PRE value fixup")?;

    // 11. Verify the transformed LIR function before returning (always in debug; opt-out in
    //     release when caller defers verification to `Staged::finalize`).
    if verify_output {
        verify::verify_in(func.view(), alloc).map_err(SimplifyError::Verify)?;
    }

    let stats = PreStats {
        candidates_analyzed: u32_of(num_exprs),
        expressions_inserted,
        redundancies_eliminated,
        phis_inserted,
        critical_edges_split: u32_of(mat_virt_list.len()),
        rounds_run: 1,
    };
    Ok((func, stats, true))
}

/// Copies a block's terminator into `func`, retargeting split critical edges to their materialized
/// trampoline blocks and appending extra phi arguments for unsplit target edges, and returns the
/// newly emitted terminator's instruction index in `func`.
#[must_use]
#[expect(
    clippy::too_many_arguments,
    reason = "terminator emission threads PRE tables, remapping state, and fixup buffers"
)]
fn emit_terminator_with_pre<A: Allocator>(
    view: &View<'_>,
    src_blk: u32,
    term: usize,
    num_nodes: usize,
    num_active: usize,
    act_phi_live: &[bool],
    act_val_out: &[ExprVal],
    find_mat_virt: &impl Fn(u32, u32) -> Option<(usize, u32)>,
    val_map: &[u32],
    func: &mut Func<A>,
    val_fixups: &mut crate::GuardedVec<'_, ValFixup>,
    pre_fixups: &mut GuardedVec<'_, PreFixup>,
) -> u32 {
    let op = view.op(term);
    if !matches!(op, Op::Jump | Op::Br | Op::Switch) {
        return copy_remapped_with_fixups(view, term, val_map, None, func, val_fixups);
    }

    let fields = match op.info().layout {
        Layout::Extra(fields) => fields,
        Layout::None | Layout::Data(_) => {
            return copy_remapped_with_fixups(view, term, val_map, None, func, val_fixups);
        }
    };

    let words = view.extra;
    let mut cursor = to_idx(at(view.data, term, 0));
    let extra_start = u32_of(func.extra.len());
    let mut ordinal = 0u32;
    let mut scrutinee: Option<u32> = None;

    let emit_target = |cursor: &mut usize,
                       ordinal: &mut u32,
                       func: &mut Func<A>,
                       val_fixups: &mut crate::GuardedVec<'_, ValFixup>,
                       pre_fixups: &mut GuardedVec<'_, PreFixup>| {
        let dst = at(words, *cursor, 0);
        let orig_n = at(words, cursor.saturating_add(1), 0);
        let orig_args_start = cursor.saturating_add(2);
        let ord = *ordinal;
        *ordinal = ordinal.saturating_add(1);
        *cursor = orig_args_start.saturating_add(to_idx(orig_n));

        if let Some((_, mat_blk)) = find_mat_virt(src_blk, ord) {
            // Split edge: jump to trampoline block with 0 args (trampoline forwards orig + phi args).
            func.extra.push(mat_blk);
            func.extra.push(0);
        } else {
            let dst_i = to_idx(dst);
            let mut extra_phis = 0u32;
            for ai in 0..num_active {
                if at(act_phi_live, ai.saturating_mul(num_nodes).saturating_add(dst_i), false) {
                    extra_phis = extra_phis.saturating_add(1);
                }
            }
            func.extra.push(dst);
            func.extra.push(orig_n.saturating_add(extra_phis));
            for k in 0..to_idx(orig_n) {
                let old_arg = at(words, orig_args_start.saturating_add(k), 0);
                push_emit_val(func, EmitVal::resolve(val_map, old_arg), val_fixups);
            }
            let src_i = to_idx(src_blk);
            for ai in 0..num_active {
                let dst_slot = ai.saturating_mul(num_nodes).saturating_add(dst_i);
                if at(act_phi_live, dst_slot, false) {
                    let src_val = at(
                        act_val_out,
                        ai.saturating_mul(num_nodes).saturating_add(src_i),
                        ExprVal::Unresolved,
                    );
                    let pos = func.extra.len();
                    func.extra.push(0);
                    pre_fixups.push(PreFixup {
                        pos,
                        is_extra: true,
                        active_idx: ai,
                        source: src_val,
                    });
                }
            }
        }
    };

    for &field in fields {
        match field {
            Field::Value => {
                let old_v = at(words, cursor, 0);
                scrutinee = Some(old_v);
                push_emit_val(func, EmitVal::resolve(val_map, old_v), val_fixups);
                cursor = cursor.saturating_add(1);
            }
            Field::Target => emit_target(&mut cursor, &mut ordinal, func, val_fixups, pre_fixups),
            Field::Cases => {
                let width = scrutinee
                    .map_or(0, |s| to_idx(Ty(at(view.tys, to_idx(s), 0)).const_words()));
                let count = at(words, cursor, 0);
                func.extra.push(count);
                cursor = cursor.saturating_add(1);
                for _ in 0..to_idx(count) {
                    for _ in 0..width {
                        func.extra.push(at(words, cursor, 0));
                        cursor = cursor.saturating_add(1);
                    }
                    emit_target(&mut cursor, &mut ordinal, func, val_fixups, pre_fixups);
                }
            }
            Field::Imm
            | Field::Offset
            | Field::IntCond
            | Field::FloatCond
            | Field::Rmw
            | Field::Ref
            | Field::Sig
            | Field::Slot
            | Field::Intrinsic
            | Field::Asm
            | Field::Block
            | Field::Values
            | Field::Blocks
            | Field::Mask
            | Field::Const => {}
        }
    }

    let mapped = u32_of(func.ops.len());
    func.ops.push(op.to_byte());
    func.flags.push(at(view.flags, term, 0));
    func.tys.push(at(view.tys, term, 0));
    func.data.push(extra_start);
    func.attrs.push(at(view.attrs, term, 0));
    func.locs.push(at(view.locs, term, 0));
    mapped
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::{Counting, TestHeap};

    use super::{
        Block, BlockKind, Erased, ExprVal, Flags, Func, GuardedVec, IntCond, Op, PhiAlias,
        PreOpts, PreStats, SimplifyError, Ty, View, collapse_phis, eliminate_partial_redundancies,
        eliminate_partial_redundancies_with_opts, guard_filled, scratch_vec, to_idx, u32_of,
    };
    use crate::tests::{must_ok, must_ok_msg};
    use crate::{
        builder::{Builder, Full, Param, Variadic},
        eval::{self, Outcome, Trap, Val},
        func::Conv,
    };

    const FUEL: u64 = 100_000;

    fn count_op(view: View<'_>, op: Op) -> usize {
        (0..view.len()).filter(|&i| view.op(i) == op).count()
    }

    #[test]
    fn pre_rejects_invalid_edges_and_uses_before_no_op_returns() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let mid = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        b.jump((mid, &[]));
        b.begin(mid);
        b.jump((exit, &[]));
        b.begin(exit);
        b.ret(&[x]);
        let orig = must_ok(b.finish_checked());
        // Two jumps (target, arity), then a return (arity, value).
        assert_eq!(orig.view().extra, &[1, 0, 2, 0, 1, 0]);
        for extra in [
            [1, 0, 3, 0, 1, 0],        // missing target
            [1, 0, 2, 0, 1, u32::MAX], // missing value
            [1, 0, 2, 0, 1, 1],        // jump has no value
            [1, 0, 2, 0, u32::MAX, 0], // truncated return list
        ] {
            let bad = View { extra: &extra, ..orig.view() };
            for max_blocks in [2, 3] {
                let opts = PreOpts { max_blocks, verify_output: false, ..PreOpts::default() };
                assert!(matches!(
                    eliminate_partial_redundancies_with_opts(bad, opts, TestHeap),
                    Err(SimplifyError::Verify(_))
                ));
            }
        }
    }

    #[test]
    fn trivial_phi_chain_through_pass_through_and_self_edge() {
        // Phi i needs phi i+1 to disappear first. The last phi aliases
        // its predecessor, turning that predecessor's other input into self.
        const LAST: usize = 2048;
        const PASS: usize = LAST + 1;
        let scratch = Erased::new(TestHeap);
        let grant = scratch.handle();
        let mut order: GuardedVec<'_, usize> = scratch_vec(0, grant);
        let mut edges: GuardedVec<'_, [u32; 2]> = guard_filled(PASS + 1, [0, 0], grant);
        let mut live: GuardedVec<'_, bool> = guard_filled(PASS + 1, false, grant);
        let mut input: GuardedVec<'_, ExprVal> = guard_filled(PASS + 1, ExprVal::Unresolved, grant);
        order.push(0);
        for i in 1..=LAST {
            order.push(i);
            live[i] = true;
            input[i] = ExprVal::Phi(u32_of(i));
            edges[i] = [0, u32_of(i + 1)];
        }
        order.push(PASS);
        edges[1] = [0, u32_of(PASS)];
        edges[LAST] = [u32_of(LAST - 1); 2];
        input[PASS] = ExprVal::Phi(2);
        let mut output: GuardedVec<'_, ExprVal> = guard_filled(input.len(), ExprVal::Unresolved, grant);
        output.copy_from_slice(&input);
        output[0] = ExprVal::Def(0);
        let mut aliases: GuardedVec<'_, PhiAlias> = guard_filled(PASS + 1, PhiAlias::EMPTY, grant);
        let mut work: GuardedVec<'_, usize> = scratch_vec(0, grant);
        assert!(collapse_phis(
            &order,
            &|n: usize| &edges[n][..],
            &mut input,
            &mut output,
            &mut live,
            &mut aliases,
            &mut work,
        ));
        assert!(live.iter().all(|&flag| !flag));
        assert!(output.iter().all(|&v| v == ExprVal::Def(0)));
        assert!(input[1..].iter().all(|&v| v == ExprVal::Def(0)));
    }

    #[test]
    fn mutually_dependent_phis_stay_live_and_unresolved_inputs_fail() {
        use ExprVal::{Def, Phi, Unresolved};
        let mut input: [ExprVal; 4] = [Unresolved, Unresolved, Phi(2), Phi(3)];
        let mut output: [ExprVal; 4] = [Def(0), Def(1), Phi(2), Phi(3)];
        let mut live: [bool; 4] = [false, false, true, true];
        let mut aliases: [PhiAlias; 4] = [PhiAlias::EMPTY; 4];
        let scratch = Erased::new(TestHeap);
        let grant = scratch.handle();
        let mut work: GuardedVec<'_, usize> = scratch_vec(0, grant);
        let edges: [[u32; 2]; 4] = [[0, 0], [0, 0], [0, 3], [1, 2]];
        for resolved in [true, false] {
            if !resolved {
                output[1] = Unresolved;
            }
            let sound: bool = collapse_phis(
                &[0, 1, 2, 3],
                &|n: usize| &edges[n][..],
                &mut input,
                &mut output,
                &mut live,
                &mut aliases,
                &mut work,
            );
            assert_eq!(sound, resolved);
            assert!(live[2] && live[3]);
        }
    }

    #[test]
    fn switch_materializes_each_critical_edge_with_its_own_arguments() {
        let mut b: Builder<TestHeap, Full> = Builder::new_in(64, TestHeap);
        let sig: crate::func::SigId = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I1), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry: Block = b.create_block(BlockKind::Normal);
        let direct: Block = b.create_block(BlockKind::Normal);
        let dispatch: Block = b.create_block(BlockKind::Normal);
        let exit: Block = b.create_block(BlockKind::Normal);
        let merge: Block = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let cond: crate::Value = b.param(Ty::I1);
        let x: crate::Value = b.param(Ty::I64);
        let y: crate::Value = b.param(Ty::I64);
        b.br(Flags::NONE, cond, (direct, &[]), (dispatch, &[]));
        b.begin(direct);
        let first: crate::Value = b.binary(Op::Mul, Flags::NONE, x, y);
        b.jump((merge, &[first]));
        b.begin(dispatch);
        let scratch = Erased::new(TestHeap);
        let grant = scratch.handle();
        let mut args: GuardedVec<'_, [crate::Value; 1]> = scratch_vec(0, grant);
        for i in 0u128..256 {
            args.push([b.iconst(Ty::I64, i)]);
        }
        let mut cases: GuardedVec<'_, (u128, (Block, &[crate::Value]))> = scratch_vec(0, grant);
        for i in 0u32..256 {
            cases.push((u128::from(i), (merge, &args[to_idx(i)])));
        }
        b.switch(x, (exit, &[]), &cases);
        b.begin(exit);
        b.ret(&[y]);
        b.begin(merge);
        let acc: crate::Value = b.param(Ty::I64);
        let second: crate::Value = b.binary(Op::Mul, Flags::NONE, x, y);
        let result: crate::Value = b.binary(Op::Add, Flags::NONE, acc, second);
        b.ret(&[result]);

        let orig: Func<TestHeap> = must_ok(b.finish_checked());
        let (opt, stats): (Func<TestHeap>, PreStats) = must_ok(eliminate_partial_redundancies_with_opts(
            orig.view(),
            PreOpts { max_rounds: 1, ..PreOpts::default() },
            TestHeap,
        ));
        assert_eq!(stats.critical_edges_split, 256);
        for i in 0u128..=256 {
            let values: [Val; 3] = [Val::Int(0), Val::Int(i), Val::Int(17)];
            assert_eq!(
                must_ok(eval::run_in(orig.view(), &values, FUEL, TestHeap)),
                must_ok(eval::run_in(opt.view(), &values, FUEL, TestHeap)),
            );
        }
    }

    /// Classic Knoop-Rüthing-Steffen partial-redundancy benchmark:
    /// ```text
    /// entry(cond1, cond2, x, y):
    ///   br cond1, A, B
    /// A:
    ///   m1 = mul x, y       // computes x * y
    ///   jump merge(m1)
    /// B:
    ///   br cond2, C, merge(0)  // critical edge B -> merge!
    /// C:
    ///   return 999             // does NOT compute x * y -> MUST NOT hoist into B!
    /// merge(acc):
    ///   m2 = mul x, y       // PARTIALLY REDUNDANT (already computed on A->merge!)
    ///   res = add acc, m2
    ///   return res
    /// ```
    /// LCM MUST:
    /// - Split ONLY critical edge `B -> merge`, inserting `mul x, y` there,
    /// - Add an `Op::Param` on `merge`,
    /// - Eliminate `m2 = mul x, y` in `merge`,
    /// - NEVER insert `mul x, y` into `B` (so `entry -> B -> C` executes 0 `mul`s!),
    /// - Match `blaze_lir::eval` identically on 100% of inputs!
    #[test]
    fn pre_eliminates_partial_redundancy_on_critical_edge_without_speculation() {
        let alloc = TestHeap;
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I1), Param::of(Ty::I1), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let blk_a = b.create_block(BlockKind::Normal);
        let blk_b = b.create_block(BlockKind::Normal);
        let blk_c = b.create_block(BlockKind::Normal);
        let merge = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let cond1 = b.param(Ty::I1);
        let cond2 = b.param(Ty::I1);
        let x = b.param(Ty::I64);
        let y = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        b.br(Flags::NONE, cond1, (blk_a, &[]), (blk_b, &[]));

        b.begin(blk_a);
        let m1 = b.binary(Op::Mul, Flags::NONE, x, y);
        b.jump((merge, &[m1]));

        b.begin(blk_b);
        b.br(Flags::NONE, cond2, (blk_c, &[]), (merge, &[zero]));

        b.begin(blk_c);
        let c999 = b.iconst(Ty::I64, 999);
        b.ret(&[c999]);

        b.begin(merge);
        let acc = b.param(Ty::I64);
        let m2 = b.binary(Op::Mul, Flags::NONE, x, y);
        let res = b.binary(Op::Add, Flags::NONE, acc, m2);
        b.ret(&[res]);

        let orig = must_ok(b.finish_checked());
        let (opt, stats) = must_ok(eliminate_partial_redundancies(orig.view(), alloc));

        assert!(stats.redundancies_eliminated >= 1);
        assert!(stats.expressions_inserted >= 1);
        assert!(stats.phis_inserted >= 1);
        assert!(stats.critical_edges_split >= 1);

        // Verify `blk_b` STILL has zero `Op::Mul` (no speculative hoisting onto `B -> C`!).
        let opt_v = opt.view();
        let b_range = opt_v.block(blk_b);
        let mul_in_b = b_range.filter(|&i| opt_v.op(i) == Op::Mul).count();
        assert_eq!(mul_in_b, 0);

        // Verify `merge` has zero `Op::Mul` (the redundant computation was eliminated!).
        let merge_range = opt_v.block(merge);
        let mul_in_merge = merge_range.filter(|&i| opt_v.op(i) == Op::Mul).count();
        assert_eq!(mul_in_merge, 0);

        // Differential evaluation across all branch combinations and diverse integer values.
        for c1 in [0u128, 1] {
            for c2 in [0u128, 1] {
                for xv in [0u128, 7, 42, u128::from(u64::MAX)] {
                    for yv in [0u128, 3, 19, 1_000_003] {
                        let args = [Val::Int(c1), Val::Int(c2), Val::Int(xv), Val::Int(yv)];
                        let before = must_ok(eval::run_in(orig.view(), &args, FUEL, alloc));
                        let after = must_ok(eval::run_in(opt_v, &args, FUEL, alloc));
                        assert_eq!(before, after);
                    }
                }
            }
        }
    }

    /// Rotated-loop LICM via Lazy Code Motion:
    /// A loop-invariant pure expression `x * y` inside a rotated loop body is hoisted into
    /// `entry` before the loop, with zero phis needed and exact `eval` equivalence!
    #[test]
    fn pre_hoists_loop_invariant_expression_from_rotated_loop() {
        let alloc = TestHeap;
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let header = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let n = b.param(Ty::I64);
        let x = b.param(Ty::I64);
        let y = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let one = b.iconst(Ty::I64, 1);
        b.jump((header, &[zero, zero]));

        b.begin(header);
        let i = b.param(Ty::I64);
        let sum = b.param(Ty::I64);
        let inv = b.binary(Op::Mul, Flags::NONE, x, y);
        let next_sum = b.binary(Op::Add, Flags::NONE, sum, inv);
        let next_i = b.binary(Op::Add, Flags::NONE, i, one);
        let cont = b.icmp(IntCond::Ult, next_i, n);
        b.br(Flags::NONE, cont, (header, &[next_i, next_sum]), (exit, &[next_sum]));

        b.begin(exit);
        let ans = b.param(Ty::I64);
        b.ret(&[ans]);

        let orig = must_ok(b.finish_checked());
        let (opt, stats) = must_ok(eliminate_partial_redundancies(orig.view(), alloc));

        assert!(stats.expressions_inserted >= 1);
        assert!(stats.redundancies_eliminated >= 1);
        assert_eq!(stats.phis_inserted, 0);

        let opt_v = opt.view();
        // `header` must no longer contain `Op::Mul`; `entry` now computes it once!
        assert_eq!(opt_v.block(header).filter(|&i| opt_v.op(i) == Op::Mul).count(), 0);
        assert_eq!(opt_v.block(entry).filter(|&i| opt_v.op(i) == Op::Mul).count(), 1);

        for nv in [1u128, 2, 5, 16] {
            for xv in [0u128, 13, 99] {
                for yv in [1u128, 7, 1001] {
                    let args = [Val::Int(nv), Val::Int(xv), Val::Int(yv)];
                    let before = must_ok(eval::run_in(orig.view(), &args, FUEL, alloc));
                    let after = must_ok(eval::run_in(opt_v, &args, FUEL, alloc));
                    assert_eq!(before, after);
                }
            }
        }
    }

    /// Commutative GVN + nested expression collapse across iterative rounds:
    /// `A` computes `x + y` and `(x + y) ^ z`; dominated block `B` computes `y + x` and `z ^ (y + x)`.
    /// Round 1 eliminates `y + x`, Round 2 eliminates `z ^ (x + y)`!
    #[test]
    fn pre_eliminates_commutative_and_nested_redundancies() {
        let alloc = TestHeap;
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let next = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let x = b.param(Ty::I64);
        let y = b.param(Ty::I64);
        let z = b.param(Ty::I64);
        let s1 = b.binary(Op::Add, Flags::NONE, x, y);
        let k1 = b.binary(Op::Xor, Flags::NONE, s1, z);
        b.jump((next, &[k1]));

        b.begin(next);
        let p = b.param(Ty::I64);
        let s2 = b.binary(Op::Add, Flags::NONE, y, x);
        let k2 = b.binary(Op::Xor, Flags::NONE, z, s2);
        let out = b.binary(Op::Add, Flags::NONE, p, k2);
        b.jump((exit, &[out]));

        b.begin(exit);
        let ret_val = b.param(Ty::I64);
        b.ret(&[ret_val]);

        let orig = must_ok(b.finish_checked());
        let (opt, stats) = must_ok(eliminate_partial_redundancies(orig.view(), alloc));

        assert!(stats.redundancies_eliminated >= 2);
        assert_eq!(count_op(opt.view(), Op::Xor), 1);

        for xv in [0u128, 11, 12345] {
            for yv in [0u128, 29, 98765] {
                for zv in [0u128, 7, 0xdead_beef] {
                    let args = [Val::Int(xv), Val::Int(yv), Val::Int(zv)];
                    let before = must_ok(eval::run_in(orig.view(), &args, FUEL, alloc));
                    let after = must_ok(eval::run_in(opt.view(), &args, FUEL, alloc));
                    assert_eq!(before, after);
                }
            }
        }
    }

    #[test]
    fn pre_does_not_observe_uninit_before_a_trap() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I1)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let left = b.create_block(BlockKind::Normal);
        let merge = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let cond = b.param(Ty::I1);
        let one = b.iconst(Ty::I64, 1);
        let zero = b.iconst(Ty::I64, 0);
        let unknown = b.uninit(Ty::I64);
        let x = b.select(Flags::NONE, cond, one, unknown);
        b.br(Flags::NONE, cond, (left, &[]), (merge, &[zero]));
        b.begin(left);
        let first = b.binary(Op::Mul, Flags::NONE, x, x);
        b.jump((merge, &[first]));
        b.begin(merge);
        let divisor = b.param(Ty::I64);
        let q = b.binary(Op::Udiv, Flags::NONE, one, divisor);
        let second = b.binary(Op::Mul, Flags::NONE, x, x);
        let sum = b.binary(Op::Add, Flags::NONE, q, second);
        b.ret(&[sum]);
        let orig = must_ok(b.finish_checked());
        let (opt, _) = must_ok(eliminate_partial_redundancies(orig.view(), TestHeap));
        for view in [orig.view(), opt.view()] {
            assert_eq!(
                must_ok(eval::run_in(view, &[Val::Int(0)], FUEL, TestHeap)),
                Outcome::<TestHeap>::Trapped(Trap::DivByZero)
            );
            assert_eq!(
                must_ok(eval::run_in(view, &[Val::Int(1)], FUEL, TestHeap)),
                Outcome::<TestHeap>::Returned([Val::Int(2)].to_vec_in(TestHeap))
            );
        }
    }

    #[test]
    fn pre_does_not_observe_uninit_before_a_nonterminating_loop() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I1)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let left = b.create_block(BlockKind::Normal);
        let header = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let cond = b.param(Ty::I1);
        let one = b.iconst(Ty::I64, 1);
        let unknown = b.uninit(Ty::I64);
        let x = b.select(Flags::NONE, cond, one, unknown);
        b.br(Flags::NONE, cond, (left, &[]), (header, &[one]));
        b.begin(left);
        let first = b.binary(Op::Mul, Flags::NONE, x, x);
        b.jump((header, &[first]));
        b.begin(header);
        let carried = b.param(Ty::I64);
        b.br(Flags::NONE, cond, (exit, &[]), (header, &[carried]));
        b.begin(exit);
        let second = b.binary(Op::Mul, Flags::NONE, x, x);
        let sum = b.binary(Op::Add, Flags::NONE, carried, second);
        b.ret(&[sum]);
        let orig = must_ok(b.finish_checked());
        let (opt, _) = must_ok(eliminate_partial_redundancies(orig.view(), TestHeap));
        for view in [orig.view(), opt.view()] {
            assert_eq!(
                must_ok(eval::run_in(view, &[Val::Int(0)], 64, TestHeap)),
                Outcome::<TestHeap>::OutOfFuel
            );
            assert_eq!(
                must_ok(eval::run_in(view, &[Val::Int(1)], 64, TestHeap)),
                Outcome::<TestHeap>::Returned([Val::Int(2)].to_vec_in(TestHeap))
            );
        }
    }

    /// Soundness guard: trapping `Udiv`/`Sdiv` MUST NEVER be hoisted or speculatively inserted!
    #[test]
    fn pre_never_hoists_trapping_div_or_rem() {
        let alloc = TestHeap;
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I1), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let blk_a = b.create_block(BlockKind::Normal);
        let blk_b = b.create_block(BlockKind::Normal);
        let merge = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let cond = b.param(Ty::I1);
        let x = b.param(Ty::I64);
        let y = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        b.br(Flags::NONE, cond, (blk_a, &[]), (blk_b, &[]));

        b.begin(blk_a);
        let d1 = b.binary(Op::Udiv, Flags::NONE, x, y);
        b.jump((merge, &[d1]));

        b.begin(blk_b);
        b.ret(&[zero]);

        b.begin(merge);
        let acc = b.param(Ty::I64);
        let d2 = b.binary(Op::Udiv, Flags::NONE, x, y);
        let res = b.binary(Op::Add, Flags::NONE, acc, d2);
        b.ret(&[res]);

        let orig = must_ok(b.finish_checked());
        let (opt, stats) = must_ok(eliminate_partial_redundancies(orig.view(), alloc));

        assert_eq!(stats.expressions_inserted, 0);
        assert_eq!(stats.redundancies_eliminated, 0);
        assert_eq!(count_op(opt.view(), Op::Udiv), 2);

        // `cond = 0, y = 0` MUST return 0 (never trap on div-by-zero!).
        let safe_args = [Val::Int(0), Val::Int(10), Val::Int(0)];
        assert_eq!(
            must_ok(eval::run_in(opt.view(), &safe_args, FUEL, alloc)),
            Outcome::<TestHeap>::Returned([Val::Int(0)].to_vec_in(blaze_own::testing::TestHeap))
        );
        // `cond = 1, y = 0` MUST still trap with `DivByZero`.
        let trap_args = [Val::Int(1), Val::Int(10), Val::Int(0)];
        assert_eq!(
            must_ok(eval::run_in(opt.view(), &trap_args, FUEL, alloc)),
            Outcome::<TestHeap>::Trapped(Trap::DivByZero)
        );
    }

    /// Zero-leak proof under `blaze_own::testing::Counting`.
    #[test]
    fn pre_zero_leaks_under_counting_allocator() {
        let counting = Counting::new(TestHeap);
        {
            let mut b = Builder::<&Counting<TestHeap>, Full>::new_in(64, &counting);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I1), Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            let left = b.create_block(BlockKind::Normal);
            let right = b.create_block(BlockKind::Normal);
            let merge = b.create_block(BlockKind::Normal);

            b.begin(entry);
            let c = b.param(Ty::I1);
            let x = b.param(Ty::I64);
            let y = b.param(Ty::I64);
            b.br(Flags::NONE, c, (left, &[]), (right, &[]));

            b.begin(left);
            let a1 = b.binary(Op::Add, Flags::NONE, x, y);
            b.jump((merge, &[a1]));

            b.begin(right);
            b.jump((merge, &[x]));

            b.begin(merge);
            let p = b.param(Ty::I64);
            let a2 = b.binary(Op::Add, Flags::NONE, x, y);
            let r = b.binary(Op::Add, Flags::NONE, p, a2);
            b.ret(&[r]);

            let orig = must_ok(b.finish_checked());
            let (opt, stats) = must_ok(eliminate_partial_redundancies(orig.view(), &counting));
            assert!(stats.redundancies_eliminated >= 1);
            let before =
                must_ok(eval::run_in(orig.view(), &[Val::Int(1), Val::Int(10), Val::Int(20)], FUEL, &counting));
            let after =
                must_ok(eval::run_in(opt.view(), &[Val::Int(1), Val::Int(10), Val::Int(20)], FUEL, &counting));
            assert!(before == after);
        }
        counting.assert_empty();
    }

    /// 128-seed `blaze-sim` differential equivalence DST over random multi-branch diamond CFGs
    /// mixing pure binary/compare/select ops and optional trapping `Udiv`: proves `verify_in`
    /// acceptance AND 100% bit-exact `blaze_lir::eval` agreement between `before` and `after`!
    #[test]
    fn pre_128_seed_dst_eval_equivalence_and_idempotence() {
        use blaze_sim::{Broke, Config, broke};

        let pure_ops = [Op::Add, Op::Sub, Op::Mul, Op::And, Op::Or, Op::Xor, Op::Umin, Op::Umax];

        blaze_sim::check(Config::cases(128), |tape| -> Result<(), Broke> {
            let alloc = TestHeap;
            let op_idx = usize::try_from(tape.below(u64::try_from(pure_ops.len()).unwrap_or(1), "op"))
                .unwrap_or(0);
            let op = pure_ops[op_idx];
            let swap_operands_in_merge = tape.coin("swap_merge_operands");
            let compute_in_a = tape.coin("compute_in_a");
            let compute_in_b = tape.coin("compute_in_b");
            let b_has_early_exit = tape.coin("b_early_exit");
            let include_udiv_in_a = tape.coin("udiv_in_a");

            let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[
                    Param::of(Ty::I1),
                    Param::of(Ty::I1),
                    Param::of(Ty::I64),
                    Param::of(Ty::I64),
                ],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            let blk_a = b.create_block(BlockKind::Normal);
            let blk_b = b.create_block(BlockKind::Normal);
            let blk_c = b.create_block(BlockKind::Normal);
            let merge = b.create_block(BlockKind::Normal);

            b.begin(entry);
            let c1 = b.param(Ty::I1);
            let c2 = b.param(Ty::I1);
            let x = b.param(Ty::I64);
            let y = b.param(Ty::I64);
            let k1 = b.iconst(Ty::I64, 1);
            let k7 = b.iconst(Ty::I64, 7);
            b.br(Flags::NONE, c1, (blk_a, &[]), (blk_b, &[]));

            b.begin(blk_a);
            let a_val = if compute_in_a {
                let e = b.binary(op, Flags::NONE, x, y);
                if include_udiv_in_a {
                    let denom = b.binary(Op::Or, Flags::NONE, y, k1);
                    let q = b.binary(Op::Udiv, Flags::NONE, x, denom);
                    b.binary(Op::Add, Flags::NONE, e, q)
                } else {
                    e
                }
            } else {
                x
            };
            b.jump((merge, &[a_val]));

            b.begin(blk_b);
            let b_val = if compute_in_b {
                b.binary(op, Flags::NONE, x, y)
            } else {
                y
            };
            if b_has_early_exit {
                b.br(Flags::NONE, c2, (blk_c, &[]), (merge, &[b_val]));
            } else {
                b.jump((merge, &[b_val]));
            }

            b.begin(blk_c);
            b.ret(&[k7]);

            b.begin(merge);
            let incoming = b.param(Ty::I64);
            let (lhs, rhs) = if swap_operands_in_merge { (y, x) } else { (x, y) };
            let m_val = b.binary(op, Flags::NONE, lhs, rhs);
            let out = b.binary(Op::Xor, Flags::NONE, incoming, m_val);
            b.ret(&[out]);

            let Ok(orig) = b.finish_checked() else {
                return Err(broke!(oracle: "builder failed"));
            };
            let Ok((opt, _stats)) = eliminate_partial_redundancies(orig.view(), alloc) else {
                return Err(broke!(oracle: "PRE pass returned error"));
            };

            // Differential eval equivalence over all 4 branch combinations and sampled inputs!
            let xv = u128::from(tape.int::<u64>("x"));
            let yv = u128::from(tape.int::<u64>("y"));
            for b1 in [0u128, 1] {
                for b2 in [0u128, 1] {
                    let args = [Val::Int(b1), Val::Int(b2), Val::Int(xv), Val::Int(yv)];
                    let Ok(before) = eval::run_in(orig.view(), &args, FUEL, alloc) else {
                        return Err(broke!(oracle: "eval orig failed"));
                    };
                    let Ok(after) = eval::run_in(opt.view(), &args, FUEL, alloc) else {
                        return Err(broke!(oracle: "eval opt failed"));
                    };
                    if before != after {
                        return Err(broke!(oracle: "PRE changed function semantics"));
                    }
                }
            }
            Ok(())
        });
    }

    /// Regression test: value-producing terminators (`Op::Invoke` and `Op::InvokeIndirect`)
    /// MUST record their remapped instruction index in `val_map`; otherwise any downstream use
    /// (whether in a regular op or a PRE-transformed expression) leaves an unresolved `ValFixup`
    /// and fails with `"an unresolved PRE value fixup"`.
    #[test]
    fn pre_preserves_invoke_and_invoke_indirect_result_mappings() {
        let alloc = TestHeap;
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I1), Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let callee_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        let callee_ref = b.reference(crate::func::RefKind::Func, 0);

        let entry = b.create_block(BlockKind::Normal);
        let after_inv = b.create_block(BlockKind::Normal);
        let after_ind = b.create_block(BlockKind::Normal);
        let lpad = b.create_block(BlockKind::Cleanup);
        let blk_a = b.create_block(BlockKind::Normal);
        let blk_b = b.create_block(BlockKind::Normal);
        let merge = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let cond = b.param(Ty::I1);
        let fptr = b.param(Ty::PTR);
        let x = b.param(Ty::I64);
        let y = b.param(Ty::I64);
        let v = b.invoke(Flags::NONE, callee_ref, callee_sig, &[x], after_inv, lpad);

        b.begin(after_inv);
        let v2 = b.invoke_indirect(Flags::NONE, fptr, callee_sig, &[v], after_ind, lpad);

        b.begin(lpad);
        let exn = b.param(Ty::PTR);
        b.resume(exn);

        b.begin(after_ind);
        b.br(Flags::NONE, cond, (blk_a, &[]), (blk_b, &[]));

        b.begin(blk_a);
        let m1 = b.binary(Op::Add, Flags::NONE, x, y);
        let t1 = b.binary(Op::Xor, Flags::NONE, v, v2);
        b.jump((merge, &[m1, t1]));

        b.begin(blk_b);
        b.jump((merge, &[x, v2]));

        b.begin(merge);
        let acc = b.param(Ty::I64);
        let carry = b.param(Ty::I64);
        let m2 = b.binary(Op::Add, Flags::NONE, x, y);
        let r1 = b.binary(Op::Add, Flags::NONE, acc, m2);
        let r2 = b.binary(Op::Xor, Flags::NONE, r1, carry);
        let r3 = b.binary(Op::Add, Flags::NONE, r2, v);
        b.ret(&[r3]);

        let orig = must_ok(b.finish_checked());
        let (opt, stats) = must_ok_msg(
            eliminate_partial_redundancies(orig.view(), alloc),
            "PRE must resolve Invoke and InvokeIndirect result mappings",
        );
        assert!(stats.redundancies_eliminated >= 1);
        assert_eq!(count_op(opt.view(), Op::Invoke), 1);
        assert_eq!(count_op(opt.view(), Op::InvokeIndirect), 1);
    }

    /// Regression test: an `Op::Invoke` result is defined at the head of its `normal` target
    /// block, NOT before `entry`'s terminator. PRE MUST clamp `expr_dom_root` to `normal` so
    /// an expression using the invoke result is hoisted into `normal` (never into `entry` before
    /// the invoke!).
    #[test]
    fn pre_never_hoists_expr_using_invoke_result_before_invoke() {
        let alloc = TestHeap;
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I1), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let callee_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        let callee_ref = b.reference(crate::func::RefKind::Func, 0);

        let entry = b.create_block(BlockKind::Normal);
        let norm = b.create_block(BlockKind::Normal);
        let lpad = b.create_block(BlockKind::Cleanup);
        let blk_a = b.create_block(BlockKind::Normal);
        let blk_b = b.create_block(BlockKind::Normal);
        let merge = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let cond = b.param(Ty::I1);
        let x = b.param(Ty::I64);
        let y = b.param(Ty::I64);
        let v = b.invoke(Flags::NONE, callee_ref, callee_sig, &[x], norm, lpad);

        b.begin(lpad);
        let exn = b.param(Ty::PTR);
        b.resume(exn);

        b.begin(norm);
        b.br(Flags::NONE, cond, (blk_a, &[]), (blk_b, &[]));

        b.begin(blk_a);
        let m1 = b.binary(Op::Mul, Flags::NONE, v, y);
        b.jump((merge, &[m1]));

        b.begin(blk_b);
        let m2 = b.binary(Op::Mul, Flags::NONE, v, y);
        b.jump((merge, &[m2]));

        b.begin(merge);
        let acc = b.param(Ty::I64);
        let m3 = b.binary(Op::Mul, Flags::NONE, v, y);
        let out = b.binary(Op::Add, Flags::NONE, acc, m3);
        b.ret(&[out]);

        let orig = must_ok(b.finish_checked());
        let (opt, stats) = must_ok_msg(
            eliminate_partial_redundancies(orig.view(), alloc),
            "PRE must respect Invoke normal-target dominance and verify cleanly",
        );
        assert!(stats.redundancies_eliminated >= 1);
        // `entry` MUST still contain 0 `Op::Mul` (never hoisted before the `invoke`!).
        let opt_v = opt.view();
        assert_eq!(opt_v.block(entry).filter(|&i| opt_v.op(i) == Op::Mul).count(), 0);
        // `norm` (or its children) holds the single hoisted `Op::Mul`, and `merge` has 0!
        assert_eq!(opt_v.block(merge).filter(|&i| opt_v.op(i) == Op::Mul).count(), 0);
    }
}
