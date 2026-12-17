//! Outline the frame-using suffix after inlining. The original entry keeps
//! every non-cold path to a leaf return. Only exits pay for a tail call.

use alloc::vec::Vec;
use core::alloc::Allocator;

use blaze_hash::{FixedState, Set, SetOpts};
use blaze_own::{Alloc, Erased, cap};
use crate::{GuardedVec, guard_filled, guard_vec};

use crate::{
    Block, BlockKind, Flags, Func, IntCond, Op, Ty, Value, View,
    body::BodyId,
    cfg::CfgAnalysis,
    func::{
        Conv, FnAttrs, Inline, NONE, ParamKind, ParamRec, RefId, RefKind, RefRec, SigId,
        SigRec, SlotKind, SlotRec,
    },
    inline::{ImportedRef, local_data_stays_private},
    lto::{ModuleLto, OptimizedBody},
    simplify::{
        SimplifyError,
        dce::{EmitVal, apply_val_fixups, copy_remapped_with_fixups, push_emit_val},
        dead, scalar_replace,
    },
    summary::FnSummary,
    verify::verify_in,
};

#[derive(Clone, Copy, Debug)]
pub struct FastpathOpts {
    pub cost_budget: usize,
    pub shared_budget: usize,
    pub max_int_regs: usize,
    pub max_fp_regs: usize,
    pub win64: bool,
    pub target_shrink_wrap: bool,
}

impl FastpathOpts {
    pub const fn aarch64() -> Self {
        Self {
            cost_budget: 8, shared_budget: 0, max_int_regs: 8, max_fp_regs: 8,
            win64: false, target_shrink_wrap: true,
        }
    }

    pub const fn x86_64_sysv() -> Self {
        Self { max_int_regs: 6, ..Self::aarch64() }
    }

    pub const fn win64() -> Self {
        Self { max_int_regs: 4, win64: true, ..Self::aarch64() }
    }
}

impl Default for FastpathOpts {
    fn default() -> Self {
        Self::aarch64()
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FastpathStats {
    pub splits: usize,
    pub targets: usize,
    pub shared_insts: usize,
    pub kept_insts: usize,
    pub cold_targets: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FastpathSplitRecord {
    pub parent_id: BodyId,
    pub slow_id: BodyId,
    pub slow_ref: RefId,
}

pub struct FastpathSplit<A: Allocator> {
    pub fast: Func<A>,
    pub slow: Func<A>,
    pub slow_ref: RefId,
    pub stats: FastpathStats,
}

pub struct FastpathModuleResult<A: Allocator> {
    splits: cap::Vec<FastpathSplitRecord>,
    arena: Erased<A>,
    pub stats: FastpathStats,
}

impl<A: Allocator> FastpathModuleResult<A> {
    pub fn splits(&self) -> &[FastpathSplitRecord] {
        self.splits.as_slice()
    }
}

impl<A: Allocator> Drop for FastpathModuleResult<A> {
    fn drop(&mut self) {
        with alloc = self.arena.handle() { self.splits.clear_and_free() }
    }
}

fn needs_frame(view: View<'_>, inst: usize) -> bool {
    match view.op(inst) {
        Op::Call | Op::CallIndirect | Op::Invoke | Op::InvokeIndirect | Op::TailCall
        | Op::TailCallIndirect | Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp | Op::TlsAddr
        | Op::Resume | Op::Asm | Op::AsmBr | Op::Suspend | Op::Cancelled | Op::DynAlloca
        | Op::StackSave | Op::StackRestore | Op::StackPointer | Op::FrameAddress
        | Op::ReturnAddress | Op::Frem => true,
        Op::Add | Op::Sub | Op::Mul | Op::Neg | Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem
        | Op::And | Op::Or | Op::Xor | Op::Not | Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl
        | Op::Rotr | Op::Umulhi | Op::Smulhi | Op::UaddSat | Op::SaddSat | Op::UsubSat
        | Op::SsubSat | Op::Umin | Op::Umax | Op::Smin | Op::Smax | Op::UaddOverflow
        | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow | Op::UmulOverflow
        | Op::SmulOverflow | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev | Op::Icmp
        | Op::Fcmp | Op::Select | Op::Zext | Op::Sext | Op::Trunc | Op::Fpext | Op::Fptrunc
        | Op::FptoUi | Op::FptoSi | Op::UitoFp | Op::SitoFp | Op::Bitcast | Op::Fadd | Op::Fsub
        | Op::Fmul | Op::Fdiv | Op::FminNum | Op::FmaxNum | Op::Fminimum | Op::Fmaximum
        | Op::Fcopysign | Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil | Op::Ftrunc
        | Op::Nearest | Op::Fround | Op::Fma | Op::Fmuladd | Op::AtomicLoad | Op::AtomicStore
        | Op::AtomicRmw | Op::Cmpxchg => {
            let wide = |ty: Ty| ty == Ty::I128 || ty == Ty::F128;
            let Some(&ty) = view.tys.get(inst) else { return true };
            let mut helper = wide(Ty(ty));
            view.each_value(inst, |v| helper |= wide(view.ty(Value(v))));
            helper
        }
        Op::Param | Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst
        | Op::Null | Op::Uninit | Op::Freeze | Op::Assume | Op::PtrAdd | Op::PtrAddr | Op::Expose
        | Op::FromExposed | Op::PtrWithAddr | Op::FuncAddr | Op::DataAddr | Op::SlotAddr
        | Op::SlotLive | Op::SlotDead | Op::Load | Op::Store | Op::Fence | Op::Splat | Op::Extract
        | Op::Insert | Op::Shuffle | Op::Swizzle | Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd
        | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmin | Op::ReduceUmax | Op::ReduceSmin
        | Op::ReduceSmax | Op::ReduceFadd | Op::ReduceFmul | Op::ReduceFmin | Op::ReduceFmax
        | Op::Bitmask | Op::MaskedLoad | Op::MaskedStore | Op::Gather | Op::Scatter
        | Op::TargetIntrinsic | Op::Project | Op::Jump | Op::Br | Op::Switch | Op::Return
        | Op::Unreachable | Op::Trap | Op::AddrSpaceCast | Op::GpuBarrier | Op::SubgroupOp
        | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv | Op::TexSample | Op::RayQuery => false,
    }
}

fn constant(op: Op) -> bool {
    matches!(op, Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst | Op::Null)
}

fn remat(op: Op) -> bool {
    constant(op) || matches!(op, Op::DataAddr | Op::FuncAddr | Op::SlotAddr)
}

fn trivial(v: View<'_>, i: usize, depth: u8) -> bool {
    let op = v.op(i);
    if remat(op) || i < v.sig(SigId(v.head.sig)).params.len() {
        return true;
    }
    if depth == 0 {
        return false;
    }
    let mut o = v.operands(i);
    if matches!(op, Op::Zext | Op::Sext | Op::Trunc | Op::Bitcast) {
        return trivial(v, o.value().index(), depth - 1);
    }
    if op == Op::Select {
        o.value();
        return trivial(v, o.value().index(), depth - 1) && trivial(v, o.value().index(), depth - 1);
    }
    if op == Op::Add {
        let a = o.value().index();
        let b = o.value().index();
        let flag = |x| v.op(x) == Op::Icmp || (v.op(x) == Op::Zext
            && matches!(v.ty(v.operands(x).value()), Ty::I1 | Ty::I8));
        return (constant(v.op(a)) && flag(b)) || (constant(v.op(b)) && flag(a));
    }
    false
}

fn root(v: View<'_>, mut i: usize) -> usize {
    for _ in 0..8 {
        let mut o = v.operands(i);
        if v.op(i) == Op::Bitcast {
            i = o.value().index();
        } else if matches!(v.op(i), Op::PtrAdd | Op::Add | Op::Sub) {
            let a = o.value().index();
            let b = o.value().index();
            if constant(v.op(b)) {
                i = a;
            } else if constant(v.op(a)) {
                i = b;
            } else {
                break;
            }
        } else {
            break;
        }
    }
    i
}

fn flood<A: Allocator + Copy>(
    cfg: &CfgAnalysis<A>, seen: &mut [bool], allowed: &[bool], reverse: bool, scratch: Alloc<'_>,
) -> Option<()> {
    let mut work = guard_vec(cap::Vec::new(), scratch);
    for (i, &seed) in seen.iter().enumerate() {
        if seed {
            work.push(u32::try_from(i).ok()?);
        }
    }
    while let Some(b) = work.pop() {
        let edges = if reverse { cfg.preds(b) } else { cfg.succs(b) };
        for &s in edges {
            let i = crate::index(s);
            let visited = seen.get_mut(i)?;
            if !*visited && *allowed.get(i)? {
                *visited = true;
                work.push(s);
            }
        }
    }
    Some(())
}

struct Partition<'a> {
    keep: GuardedVec<'a, bool>,
    rest: GuardedVec<'a, bool>,
    targets: GuardedVec<'a, usize>,
    stats: FastpathStats,
}

// A trivial guard can already avoid a prologue by machine shrink-wrapping.
// Count stores only on the return side, excluding setup shared with the call.
fn trivial_exit<A: Allocator + Copy>(
    v: View<'_>, cfg: &CfgAnalysis<A>, p: &Partition<'_>, scratch: Alloc<'_>,
) -> Option<bool> {
    let mut to_rest = guard_filled(v.blocks(), false, scratch);
    for &t in p.targets.iter() {
        *to_rest.get_mut(t)? = true;
    }
    flood(cfg, &mut to_rest, &p.keep, true, scratch)?;
    let own = v.sig(SigId(v.head.sig)).params;
    let mut stored = false;
    let mut size = 0;
    for b in 0..v.blocks() {
        let block = Block(u32::try_from(b).ok()?);
        if *p.rest.get(b)? {
            size += v.block(block).len();
        }
        if !*p.keep.get(b)? {
            continue;
        }
        let term = v.terminator(block);
        if v.op(term) == Op::Return && v.operands(term).values().iter().any(|x| !trivial(v, x.index(), 4)) {
            return Some(false);
        }
        if *to_rest.get(b)? || *p.rest.get(b)? {
            continue;
        }
        for i in v.block(block) {
            if matches!(v.op(i), Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::MaskedStore | Op::Scatter) {
                return Some(false);
            }
            if v.op(i) == Op::Store {
                let mut o = v.operands(i);
                let x = o.value().index();
                let dst = root(v, o.value().index());
                let Some(param) = own.get(dst) else { return Some(false) };
                let copy = param.kind == ParamKind::Sret.to_byte() && (trivial(v, x, 4)
                    || (v.op(x) == Op::Load && root(v, v.operands(x).value().index()) < own.len()));
                if !copy && !constant(v.op(x)) {
                    return Some(false);
                }
                stored = true;
            }
        }
    }
    if !stored || size > 16 {
        return Some(true);
    }
    // The small-store exception applies only to an acyclic suffix.
    let mut degree = guard_filled(v.blocks(), 0usize, scratch);
    let mut work = guard_vec(cap::Vec::new(), scratch);
    for b in 0..v.blocks() {
        if *p.rest.get(b)? {
            let d = degree.get_mut(b)?;
            *d = cfg.preds(u32::try_from(b).ok()?).iter().filter(|&&x| p.rest.get(crate::index(x)) == Some(&true)).count();
            if *d == 0 {
                work.push(b);
            }
        }
    }
    while let Some(b) = work.pop() {
        for &s in cfg.succs(u32::try_from(b).ok()?) {
            let d = degree.get_mut(crate::index(s))?;
            *d = d.checked_sub(1)?;
            if *d == 0 {
                work.push(crate::index(s));
            }
        }
    }
    Some(degree.iter().any(|&d| d != 0))
}

fn partition<'a, A: Allocator + Copy>(
    v: View<'_>, cfg: &CfgAnalysis<A>, opts: FastpathOpts, scratch: Alloc<'a>,
) -> Option<Partition<'a>> {
    let n = v.blocks();
    let mut clean = guard_filled(n, false, scratch);
    let mut frame = guard_filled(n, false, scratch);
    for b in 0..n {
        let block = Block(u32::try_from(b).ok()?);
        *frame.get_mut(b)? = v.block(block).any(|i| needs_frame(v, i));
        *clean.get_mut(b)? = !*frame.get(b)? && v.block_kind(block) == BlockKind::Normal;
    }
    let mut keep = guard_filled(n, false, scratch);
    for round in 0..4 {
        if !*clean.first()? {
            return None;
        }
        keep.fill(false);
        *keep.first_mut()? = true;
        flood(cfg, &mut keep, &clean, false, scratch)?;
        let reachable = guard_vec(with alloc = scratch { cap::Vec::from_slice(&keep) }, scratch);
        for b in 0..n {
            *keep.get_mut(b)? &= v.op(v.terminator(Block(u32::try_from(b).ok()?))) == Op::Return;
        }
        flood(cfg, &mut keep, &reachable, true, scratch)?;
        if !*keep.first()? {
            return None;
        }
        // Computing an address for the suffix is fine. A kept use would
        // instead expose the caller's frame across the tail transfer.
        let mut changed = false;
        if !v.slots.is_empty() {
            for b in 0..n {
                if *keep.get(b)? {
                    let eligible = clean.get_mut(b)?;
                    for i in v.block(Block(u32::try_from(b).ok()?)) {
                        v.each_value(i, |x| {
                            if v.op(crate::index(x)) == Op::SlotAddr {
                                *eligible = false;
                                changed = true;
                            }
                        });
                    }
                }
            }
        }
        if !changed {
            break;
        }
        if round == 3 {
            return None;
        }
    }
    let mut targets = guard_vec(cap::Vec::new(), scratch);
    let mut rest = guard_filled(n, false, scratch);
    let mut stats = FastpathStats { splits: 1, ..FastpathStats::default() };
    for b in 0..n {
        let block = Block(u32::try_from(b).ok()?);
        if *keep.get(b)? {
            stats.kept_insts += v.block(block).len();
        } else if cfg.preds(u32::try_from(b).ok()?).iter().any(|&x| keep.get(crate::index(x)) == Some(&true)) {
            if v.block_kind(block).is_landing() {
                return None;
            }
            let cold = v.block_kind(block) == BlockKind::Cold || v.block(block).any(|i| {
                v.op(i) == Op::Trap || (matches!(v.op(i), Op::Call | Op::Invoke)
                    && v.flags(i).contains(Flags::COLD))
            });
            stats.cold_targets += usize::from(cold);
            *rest.get_mut(b)? = true;
            targets.push(b);
        }
    }
    stats.targets = targets.len();
    if targets.is_empty() || targets.len() > opts.cost_budget / 3 {
        return None;
    }
    clean.fill(true);
    flood(cfg, &mut rest, &clean, false, scratch)?;
    if !rest.iter().zip(frame.iter()).any(|(&r, &f)| r && f) {
        return None;
    }
    for b in 0..n {
        if *keep.get(b)? && *rest.get(b)? {
            stats.shared_insts += v.block(Block(u32::try_from(b).ok()?)).len();
        }
    }
    if stats.shared_insts > opts.shared_budget || stats.shared_insts > opts.cost_budget - 3 * targets.len() {
        return None;
    }
    let p = Partition { keep, rest, targets, stats };
    if opts.target_shrink_wrap && !opts.win64 && stats.cold_targets != stats.targets
        && trivial_exit(v, cfg, &p, scratch)?
    {
        return None;
    }
    Some(p)
}

struct Way<'a> {
    block: usize,
    // (old instruction, slow argument position), including target params last.
    args: GuardedVec<'a, (usize, usize)>,
    live: usize,
}

struct Layout<'a> {
    params: GuardedVec<'a, ParamRec>,
    ways: GuardedVec<'a, Way<'a>>,
    rematerialize: GuardedVec<'a, usize>,
    home: GuardedVec<'a, u32>,
}

fn plain(ty: u16) -> ParamRec {
    ParamRec { ty, ..ParamRec::default() }
}

fn fits(params: &[ParamRec], selector: bool, opts: FastpathOpts) -> bool {
    let mut ints = usize::from(selector);
    let mut fps = 0;
    for p in params {
        let ty = Ty(p.ty);
        if p.kind == ParamKind::Byval.to_byte() || ty == Ty::I128 || ty == Ty::F128
            || !(ty.is_int() || ty.is_float() || ty == Ty::PTR)
            || (ty.is_vector() && (opts.win64 || ty.const_words() == 0 || ty.bits(64) > 128))
        {
            return false;
        }
        if opts.win64 || !(ty.is_float() || ty.is_vector()) {
            ints += 1;
        } else {
            fps += 1;
        }
    }
    ints <= opts.max_int_regs && fps <= opts.max_fp_regs && (!opts.win64 || ints <= 4)
}

fn layout<'a, A: Allocator + Copy>(
    v: View<'_>, cfg: &CfgAnalysis<A>, p: &Partition<'_>, opts: FastpathOpts, scratch: Alloc<'a>,
) -> Option<Layout<'a>> {
    let mut home = guard_filled(v.len(), NONE, scratch);
    for b in 0..v.blocks() {
        if *p.keep.get(b)? {
            let id = u32::try_from(b).ok()?;
            home.get_mut(v.block(Block(id)))?.fill(id);
        }
    }
    // At most 64 distinct candidates, including loop definitions. Stop
    // liveness at a redefinition in the copy, even for a block parameter.
    let mut candidates = guard_vec(cap::Vec::new(), scratch);
    let mut rematerialize = guard_vec(cap::Vec::new(), scratch);
    let mut index = guard_filled(v.len(), NONE, scratch);
    let mut live = guard_filled(v.blocks(), 0u64, scratch);
    let mut kill = guard_filled(v.blocks(), 0u64, scratch);
    for b in 0..v.blocks() {
        if !*p.rest.get(b)? {
            continue;
        }
        for i in v.block(Block(u32::try_from(b).ok()?)) {
            let mut record = |x: usize| -> Option<()> {
                let h = *home.get(x)?;
                if h == NONE {
                    return Some(());
                }
                let k = index.get_mut(x)?;
                if *k == NONE {
                    if remat(v.op(x)) {
                        rematerialize.push(x);
                        *k = 64;
                    } else {
                        if candidates.len() >= 64 {
                            return None;
                        }
                        *k = u32::try_from(candidates.len()).ok()?;
                        candidates.push(x);
                    }
                }
                if *k < 64 {
                    let bit = 1u64 << *k;
                    *kill.get_mut(crate::index(h))? |= bit;
                    if crate::index(h) != b {
                        *live.get_mut(b)? |= bit;
                    }
                }
                Some(())
            };
            let mut valid = true;
            v.try_each_value(i, |x| valid = valid && record(crate::index(x)).is_some())?;
            if !valid {
                return None;
            }
        }
    }
    let mut work = guard_vec(cap::Vec::new(), scratch);
    for b in 0..v.blocks() {
        if *live.get(b)? != 0 {
            work.push(b);
        }
    }
    while let Some(b) = work.pop() {
        for &pred in cfg.preds(u32::try_from(b).ok()?) {
            let a = crate::index(pred);
            let source = *live.get(b)?;
            let dest = live.get_mut(a)?;
            let add = source & !*kill.get(a)? & !*dest;
            if *p.rest.get(a)? && add != 0 {
                *dest |= add;
                work.push(a);
            }
        }
    }

    let own = v.sig(SigId(v.head.sig)).params;
    let mut params = guard_vec(with alloc = scratch { cap::Vec::from_slice(own) }, scratch);
    let mut ways = guard_vec(cap::Vec::new(), scratch);
    let mut bound = guard_filled(own.len(), false, scratch);
    for &block in p.targets.iter() {
        let mut used = guard_filled(params.len(), false, scratch);
        let mut args = guard_vec(cap::Vec::new(), scratch);
        let mask = *live.get(block)?;
        let mine = candidates.iter().enumerate().filter_map(|(k, &x)| {
            (mask & (1u64 << k) != 0).then_some(x)
        });
        // Entry parameters are the first instructions. Always forward
        // sret, even when the IR does not read the pointer on this edge.
        for x in mine.clone().filter(|&x| x < own.len()) {
            *used.get_mut(x)? = true;
            args.push((x, x));
        }
        for (j, param) in own.iter().enumerate() {
            if param.kind == ParamKind::Sret.to_byte() && !*used.get(j)? {
                *used.get_mut(j)? = true;
                args.push((j, j));
            }
        }
        let xfer = v.params(Block(u32::try_from(block).ok()?));
        let count = xfer.len();
        let capacity = if opts.win64 {
            opts.max_int_regs.min(4)
        } else {
            opts.max_int_regs.saturating_add(opts.max_fp_regs)
        };
        if count > capacity {
            return None;
        }
        for x in mine.filter(|&x| x >= own.len()).chain(xfer) {
            let param = plain(*v.tys.get(x)?);
            let free = (own.len()..params.len()).chain(0..own.len())
                .find(|&j| used.get(j) == Some(&false) && params.get(j) == Some(&param));
            let j = free.unwrap_or_else(|| {
                params.push(param);
                used.push(false);
                params.len() - 1
            });
            *used.get_mut(j)? = true;
            args.push((x, j));
        }
        bound.resize(params.len(), false);
        for &(_, j) in args.iter() {
            *bound.get_mut(j)? = true;
        }
        ways.push(Way { block, live: args.len() - count, args });
    }
    let selector = ways.len() > 1;
    if !fits(&params, selector, opts) {
        let mut renumber = guard_filled(params.len(), 0usize, scratch);
        let mut kept = guard_vec(cap::Vec::new(), scratch);
        for (j, &param) in params.iter().enumerate() {
            if *bound.get(j)? {
                *renumber.get_mut(j)? = kept.len();
                kept.push(if param.kind == ParamKind::Sret.to_byte() { param } else { plain(param.ty) });
            }
        }
        if !fits(&kept, selector, opts) {
            return None;
        }
        for way in ways.iter_mut() {
            for (_, j) in way.args.iter_mut() {
                *j = *renumber.get(*j)?;
            }
        }
        params = kept;
    }
    if selector {
        params.push(plain(Ty::I32.0));
    }
    u16::try_from(params.len()).ok()?;
    Some(Layout { params, ways, rematerialize, home })
}

const INVALID_LAYOUT: SimplifyError = SimplifyError::Refused {
    inst: 0, what: "out-of-range fast path layout index",
};

fn column_index(index: usize) -> Result<u32, SimplifyError> {
    let Ok(index) = u32::try_from(index) else { return Err(INVALID_LAYOUT) };
    Ok(index)
}

// Preserve table indices (including self calls with the original signature),
// but rebuild all instruction columns and the packed extra stream together.
fn shell<A: Allocator + Copy>(v: View<'_>, layout: &Layout<'_>, alloc: A) -> Result<Func<A>, SimplifyError> {
    let mut f = View {
        ops: &[], flags: &[], tys: &[], data: &[], attrs: &[], locs: &[], extra: &[],
        block_starts: &[], block_kinds: &[], ..v
    }.to_func_in(alloc);
    let sig = *v.sigs.get(crate::index(v.head.sig)).ok_or(INVALID_LAYOUT)?;
    let Ok(params) = u16::try_from(layout.params.len()) else { return Err(INVALID_LAYOUT) };
    f.sigs.push(SigRec {
        first: column_index(f.sig_params.len())?,
        params,
        ..sig
    });
    f.sig_params.extend_from_slice(&layout.params);
    f.sig_params.extend_from_slice(v.sig(SigId(v.head.sig)).rets);
    Ok(f)
}

fn begin<A: Allocator>(f: &mut Func<A>, kind: BlockKind) -> Result<(), SimplifyError> {
    f.block_starts.push(column_index(f.ops.len())?);
    f.block_kinds.push(kind.to_byte());
    Ok(())
}

fn emit<A: Allocator>(f: &mut Func<A>, op: Op, ty: Ty, data: u32) -> Result<u32, SimplifyError> {
    let i = column_index(f.ops.len())?;
    f.ops.push(op.to_byte());
    f.flags.push(Flags::NONE.0);
    f.tys.push(ty.0);
    f.data.push(data);
    f.attrs.push(0);
    f.locs.push(0);
    Ok(i)
}

fn extra<A: Allocator>(f: &mut Func<A>, op: Op, ty: Ty, words: &[u32]) -> Result<u32, SimplifyError> {
    let start = column_index(f.extra.len())?;
    f.extra.extend_from_slice(words);
    emit(f, op, ty, start)
}

fn zero<A: Allocator>(f: &mut Func<A>, ty: Ty) -> Result<u32, SimplifyError> {
    if ty.is_vector() || ty == Ty::F64 {
        let op = if ty.is_vector() { Op::Vconst } else { Op::FconstWide };
        extra(f, op, ty, [0; 4].get(..crate::index(ty.const_words())).ok_or(INVALID_LAYOUT)?)
    } else {
        let op = if ty.is_float() { Op::Fconst } else if ty.is_ptr() { Op::Null } else { Op::Iconst };
        emit(f, op, ty, 0)
    }
}

fn fast_half<A: Allocator + Copy>(
    v: View<'_>, p: &Partition<'_>, layout: &Layout<'_>, sym: u32, alloc: A,
) -> Result<(Func<A>, RefId), SimplifyError> {
    let arena = Erased::new(&alloc);
    let scratch = arena.handle();
    let mut f = shell(v, layout, alloc)?;
    let slow_ref = RefId(column_index(f.refs.len())?);
    f.refs.push(RefRec { place: sym, kind: RefKind::Func.to_word() });
    let sig = column_index(v.sigs.len())?;
    let mut blocks = guard_filled(v.blocks(), NONE, scratch);
    let mut next = 0u32;
    for b in 0..v.blocks() {
        if *p.keep.get(b).ok_or(INVALID_LAYOUT)? || p.targets.binary_search(&b).is_ok() {
            *blocks.get_mut(b).ok_or(INVALID_LAYOUT)? = next;
            next = next.checked_add(1).ok_or(INVALID_LAYOUT)?;
        }
    }
    let mut values = guard_filled(v.len(), NONE, scratch);
    let mut fixups = crate::scratch_vec(0, scratch);
    for b in 0..v.blocks() {
        if *blocks.get(b).ok_or(INVALID_LAYOUT)? == NONE {
            continue;
        }
        let block = Block(column_index(b)?);
        begin(&mut f, v.block_kind(block))?;
        let range = if *p.keep.get(b).ok_or(INVALID_LAYOUT)? { v.block(block) } else { v.params(block) };
        for i in range {
            if !matches!(v.op(i), Op::SlotAddr | Op::SlotLive | Op::SlotDead) {
                let mapped = copy_remapped_with_fixups(&v, i, &values, Some(&blocks), &mut f, &mut fixups);
                *values.get_mut(i).ok_or(INVALID_LAYOUT)? = mapped;
            }
        }
        if *p.keep.get(b).ok_or(INVALID_LAYOUT)? {
            continue;
        }
        let Ok(ti) = p.targets.binary_search(&b) else {
            return Err(SimplifyError::Refused {
                inst: v.terminator(block), what: "a fast path exit without a target",
            });
        };
        let way = layout.ways.get(ti).ok_or(SimplifyError::Refused {
            inst: v.terminator(block), what: "a fast path exit without an argument layout",
        })?;
        // Values can be defined later in layout order. Defer those
        // operands until the final map is complete, just like copied edges.
        let mut args = guard_vec(cap::Vec::new(), scratch);
        let own = v.sig(SigId(v.head.sig)).params;
        for (j, &param) in layout.params.iter().enumerate() {
            let arg = if layout.ways.len() > 1 && j + 1 == layout.params.len() {
                EmitVal::New(emit(&mut f, Op::Iconst, Ty::I32, column_index(ti)?)?)
            } else if let Some(&(x, _)) = way.args.iter().find(|pair| pair.1 == j) {
                EmitVal::resolve(&values, column_index(x)?)
            } else if own.get(j) == Some(&param) {
                EmitVal::New(*values.get(j).ok_or(INVALID_LAYOUT)?)
            } else {
                EmitVal::New(zero(&mut f, Ty(param.ty))?)
            };
            args.push(arg);
        }
        let start = column_index(f.extra.len())?;
        f.extra.extend_from_slice(&[slow_ref.0, sig, column_index(args.len())?]);
        for &arg in args.iter() {
            push_emit_val(&mut f, arg, &mut fixups);
        }
        emit(&mut f, Op::TailCall, Ty::NONE, start)?;
    }
    apply_val_fixups(&mut f, &values, &fixups, "fast path uses an outlined definition")?;
    f.variables.clear();
    f.slots.clear();
    // dead requires valid input and verifies its compacted output.
    verify_in(f.view(), alloc).map_err(SimplifyError::Verify)?;
    let fast = dead(f.view(), alloc)?;
    Ok((fast, slow_ref))
}

fn target<A: Allocator>(f: &mut Func<A>, way: &Way<'_>, blocks: &[u32]) -> Result<(), SimplifyError> {
    f.extra.push(*blocks.get(way.block).ok_or(INVALID_LAYOUT)?);
    let args = way.args.get(way.live..).ok_or(INVALID_LAYOUT)?;
    f.extra.push(column_index(args.len())?);
    for &(_, j) in args {
        f.extra.push(column_index(j)?);
    }
    Ok(())
}

fn dispatch<A: Allocator>(f: &mut Func<A>, layout: &Layout<'_>, blocks: &[u32], pads: bool) -> Result<(), SimplifyError> {
    let n = layout.ways.len();
    let dest = |f: &mut Func<A>, i: usize| -> Result<(), SimplifyError> {
        if pads {
            f.extra.extend_from_slice(&[column_index(i)?.checked_add(1).ok_or(INVALID_LAYOUT)?, 0]);
        } else {
            target(f, layout.ways.get(i).ok_or(INVALID_LAYOUT)?, blocks)?;
        }
        Ok(())
    };
    if n == 1 {
        let start = column_index(f.extra.len())?;
        dest(f, 0)?;
        emit(f, Op::Jump, Ty::NONE, start)?;
    } else {
        let selector = column_index(layout.params.len())?.checked_sub(1).ok_or(INVALID_LAYOUT)?;
        if n == 2 {
            // Blaze Br takes i1, while the ABI selector is i32.
            let one = emit(f, Op::Iconst, Ty::I32, 1)?;
            let cond = extra(f, Op::Icmp, Ty::I1, &[IntCond::Eq.word(), selector, one])?;
            let start = column_index(f.extra.len())?;
            f.extra.push(cond);
            dest(f, 1)?;
            dest(f, 0)?;
            emit(f, Op::Br, Ty::NONE, start)?;
        } else {
            let start = column_index(f.extra.len())?;
            f.extra.push(selector);
            let last = n.checked_sub(1).ok_or(INVALID_LAYOUT)?;
            dest(f, last)?;
            f.extra.push(column_index(last)?);
            for i in 0..last {
                f.extra.push(column_index(i)?);
                dest(f, i)?;
            }
            emit(f, Op::Switch, Ty::NONE, start)?;
        }
    }
    Ok(())
}

fn slow_half<A: Allocator + Copy>(
    v: View<'_>, p: &Partition<'_>, layout: &Layout<'_>, alloc: A,
) -> Result<Func<A>, SimplifyError> {
    let arena = Erased::new(&alloc);
    let scratch = arena.handle();
    let mut f = shell(v, layout, alloc)?;
    f.head.sig = column_index(v.sigs.len())?;
    f.head.attrs = FnAttrs(v.head.attrs).with_inline(Inline::Never).0;
    begin(&mut f, BlockKind::Normal)?;
    for param in layout.params.iter() {
        emit(&mut f, Op::Param, Ty(param.ty), 0)?;
    }
    let mut values = guard_filled(v.len(), NONE, scratch);
    let mut fixups = crate::scratch_vec(0, scratch);
    for &x in layout.rematerialize.iter() {
        let mapped = copy_remapped_with_fixups(&v, x, &values, None, &mut f, &mut fixups);
        *values.get_mut(x).ok_or(INVALID_LAYOUT)? = mapped;
    }

    // Direct substitution works unless a loop redefines the value or two
    // ways pack it differently. In those cases use a private slot, subsequently
    // promoted to SSA by scalar_replace.
    let mut addr = guard_filled(v.len(), NONE, scratch);
    let mut spills = false;
    for way in layout.ways.iter() {
        for &(x, j) in way.args.get(..way.live).ok_or(INVALID_LAYOUT)? {
            if *addr.get(x).ok_or(INVALID_LAYOUT)? != NONE {
                continue;
            }
            let home = crate::index(*layout.home.get(x).ok_or(INVALID_LAYOUT)?);
            let value = values.get_mut(x).ok_or(INVALID_LAYOUT)?;
            let param = column_index(j)?;
            if !*p.rest.get(home).ok_or(INVALID_LAYOUT)? && (*value == NONE || *value == param) {
                *value = param;
            } else {
                spills = true;
                let size = crate::arith::ceil_div_u32(Ty(*v.tys.get(x).ok_or(INVALID_LAYOUT)?).bits(v.head.ptr_bits), 8);
                let slot = column_index(f.slots.len())?;
                let Ok(align) = u8::try_from(size.trailing_zeros()) else { return Err(INVALID_LAYOUT) };
                f.slots.push(SlotRec {
                    size,
                    align,
                    kind: SlotKind::Temp.to_byte(),
                    pad: [0; 2],
                });
                *addr.get_mut(x).ok_or(INVALID_LAYOUT)? = emit(&mut f, Op::SlotAddr, Ty::PTR, slot)?;
            }
        }
    }
    let pads = spills && layout.ways.len() > 1;
    let mut next = if pads {
        column_index(layout.ways.len())?.checked_add(1).ok_or(INVALID_LAYOUT)?
    } else {
        1
    };
    let mut blocks = guard_filled(v.blocks(), NONE, scratch);
    for b in 0..v.blocks() {
        if *p.rest.get(b).ok_or(INVALID_LAYOUT)? {
            *blocks.get_mut(b).ok_or(INVALID_LAYOUT)? = next;
            next = next.checked_add(1).ok_or(SimplifyError::Refused {
                inst: v.terminator(Block(column_index(b)?)), what: "too many outlined blocks",
            })?;
        }
    }
    if pads {
        dispatch(&mut f, layout, &blocks, true)?;
    }
    if spills {
        for way in layout.ways.iter() {
            if pads {
                begin(&mut f, v.block_kind(Block(column_index(way.block)?)))?;
            }
            for &(x, j) in way.args.get(..way.live).ok_or(INVALID_LAYOUT)? {
                let address = *addr.get(x).ok_or(INVALID_LAYOUT)?;
                if address != NONE {
                    extra(&mut f, Op::Store, Ty::NONE, &[column_index(j)?, address, 0])?;
                }
            }
            if pads {
                let start = column_index(f.extra.len())?;
                target(&mut f, way, &blocks)?;
                emit(&mut f, Op::Jump, Ty::NONE, start)?;
            }
        }
    }
    if !pads {
        dispatch(&mut f, layout, &blocks, false)?;
    }

    for b in 0..v.blocks() {
        if !*p.rest.get(b).ok_or(INVALID_LAYOUT)? {
            continue;
        }
        let block = Block(column_index(b)?);
        begin(&mut f, v.block_kind(block))?;
        for i in v.params(block) {
            let mapped = copy_remapped_with_fixups(&v, i, &values, Some(&blocks), &mut f, &mut fixups);
            *values.get_mut(i).ok_or(INVALID_LAYOUT)? = mapped;
        }
        // All parameters precede even the first spill store.
        if spills {
            for i in v.params(block) {
                let address = *addr.get(i).ok_or(INVALID_LAYOUT)?;
                if address != NONE {
                    extra(&mut f, Op::Store, Ty::NONE, &[*values.get(i).ok_or(INVALID_LAYOUT)?, address, 0])?;
                }
            }
        }
        for i in v.params(block).end..v.block(block).end {
            if remat(v.op(i)) && *values.get(i).ok_or(INVALID_LAYOUT)? != NONE {
                continue;
            }
            if spills {
                let mut reload = |x: usize| -> Result<(), SimplifyError> {
                    let address = *addr.get(x).ok_or(INVALID_LAYOUT)?;
                    if address != NONE {
                        let ty = Ty(*v.tys.get(x).ok_or(INVALID_LAYOUT)?);
                        *values.get_mut(x).ok_or(INVALID_LAYOUT)? = extra(&mut f, Op::Load, ty, &[address, 0])?;
                    }
                    Ok(())
                };
                let mut result = Ok(());
                v.try_each_value(i, |x| {
                    if result.is_ok() {
                        result = reload(crate::index(x));
                    }
                }).ok_or(INVALID_LAYOUT)?;
                result?;
            }
            let mapped = copy_remapped_with_fixups(&v, i, &values, Some(&blocks), &mut f, &mut fixups);
            *values.get_mut(i).ok_or(INVALID_LAYOUT)? = mapped;
            let address = *addr.get(i).ok_or(INVALID_LAYOUT)?;
            if address != NONE {
                extra(&mut f, Op::Store, Ty::NONE, &[*values.get(i).ok_or(INVALID_LAYOUT)?, address, 0])?;
            }
        }
    }
    apply_val_fixups(&mut f, &values, &fixups, "slow path uses an unbound live-in")?;
    verify_in(f.view(), alloc).map_err(SimplifyError::Verify)?;
    if spills {
        f = scalar_replace(f.view(), alloc)?;
    }
    dead(f.view(), alloc)
}

/// Split a verified function. The caller assigns the new function's symbol
/// and resolves the returned reference in the fast half to the slow half.
pub fn split_leaf_fastpath<A: Allocator + Copy>(
    view: View<'_>, slow_ref_sym: u32, mut opts: FastpathOpts, alloc: A,
) -> Result<Option<FastpathSplit<A>>, SimplifyError> {
    let excluded = FnAttrs::COLD | FnAttrs::NORETURN | FnAttrs::OPT_SIZE | FnAttrs::NAKED | FnAttrs::OPT_NONE;
    if view.blocks() < 3 || view.head.attrs & excluded != 0 {
        return Ok(None);
    }
    // The public input is a raw view. The CFG and dense value maps below
    // require valid edges, operand indices and matching entry parameters.
    let view = verify_in(view, alloc).map_err(SimplifyError::Verify)?.view();
    if view.refs.len() >= crate::index(NONE) || view.sigs.len() >= crate::index(NONE) {
        return Ok(None);
    }
    let sig = view.sig(SigId(view.head.sig));
    if sig.bits & SigRec::VARIADIC != 0 || view.block(Block(0)).any(|i| needs_frame(view, i)) {
        return Ok(None);
    }
    match Conv::from_byte(sig.conv) {
        // Both halves retain the signature's convention and return lanes.
        // A tail transfer forwards carry without materializing the error.
        Some(Conv::C | Conv::Aapcs | Conv::BlazeResult) => {}
        Some(Conv::Win64) => {
            opts.win64 = true;
            opts.max_int_regs = opts.max_int_regs.min(4);
        }
        Some(Conv::SysV64) => {
            opts.max_int_regs = if opts.win64 { 6 } else { opts.max_int_regs.min(6) };
            opts.win64 = false;
        }
        Some(Conv::PreserveMost | Conv::GpuVertex | Conv::GpuFragment
            | Conv::GpuKernel | Conv::GpuDevice) | None => return Ok(None),
    }
    // Suspension changes the identity of the frame the coroutine pass owns.
    if view.ops.contains(&Op::Suspend.to_byte()) || view.ops.contains(&Op::Cancelled.to_byte()) {
        return Ok(None);
    }
    // The two halves would own distinct copies of each local allocation.
    if !local_data_stays_private(view) {
        return Ok(None);
    }
    let cfg = CfgAnalysis::build(&view, alloc);
    if !cfg.dom_settled {
        return Err(SimplifyError::Refused { inst: 0, what: "incomplete fast path dominator analysis" });
    }
    let arena = Erased::new(&alloc);
    let scratch = arena.handle();
    let Some(p) = partition(view, &cfg, opts, scratch) else { return Ok(None) };
    let Some(layout) = layout(view, &cfg, &p, opts, scratch) else { return Ok(None) };
    let (fast, slow_ref) = fast_half(view, &p, &layout, slow_ref_sym, alloc)?;
    let slow = slow_half(view, &p, &layout, alloc)?;
    Ok(Some(FastpathSplit { fast, slow, slow_ref, stats: p.stats }))
}

// Domain-separate the parent's opaque identity, then probe the whole
// 256-bit space. The set includes earlier splits as well as all originals.
fn slow_identity<A: Allocator + Copy>(
    parent: BodyId, ids: &mut Set<BodyId, FixedState, A>,
) -> BodyId {
    let mut h = blaze_ids::Hasher::new("blaze v2 lir fastpath slow 1");
    h.update(&parent.0);
    let mut id = BodyId(h.finish().0);
    while !ids.insert(id) {
        for byte in id.0.iter_mut().rev() {
            let (next, carry) = byte.overflowing_add(1);
            *byte = next;
            if !carry {
                break;
            }
        }
    }
    id
}

/// Outline once, in input order. Existing reference numbers stay local to
/// their parent, so the copy forwards their origins through ImportedRef.
/// On error no bodies or imports are published. Reserved capacity may grow.
pub fn split_leaf_fastpaths<A: Allocator + Copy>(
    module: &mut ModuleLto<A>, opts: FastpathOpts, alloc: A,
) -> Result<FastpathModuleResult<A>, SimplifyError> {
    let bodies = &mut module.bodies;
    let arena = Erased::new(&alloc);
    let scratch = arena.handle();
    let orig_len = bodies.len();
    let mut ids = Set::try_new(SetOpts { hasher: FixedState, alloc, capacity: Some(orig_len) })
        .map_err(|cause| SimplifyError::allocation(0, "LTO body identities", cause))?;
    for body in bodies.iter() {
        if !ids.insert(body.id) {
            return Err(SimplifyError::Refused { inst: 0, what: "duplicate LTO body identity" });
        }
    }
    // A later malformed body or refused allocation must not leave a tail call
    // behind without the corresponding split record. Stage only actual splits.
    let mut pending = guard_vec(cap::Vec::new(), scratch);
    let mut splits = guard_vec(cap::Vec::new(), scratch);
    let mut stats = FastpathStats::default();
    for i in 0..orig_len {
        let parent = bodies.get_mut(i).ok_or(INVALID_LAYOUT)?;
        let v = parent.func.view();
        let mut sym = 0;
        for rec in v.refs {
            if rec.kind == RefKind::Func.to_word() {
                sym = sym.max(rec.place.saturating_add(1));
            }
        }
        if sym == NONE {
            // Sparse symbol numbers may already include u32::MAX.
            let len = v.refs.len().checked_add(1).ok_or(INVALID_LAYOUT)?;
            let mut used = guard_vec(
                (with alloc = scratch { cap::Vec::try_from_elem(false, len) })
                    .map_err(|cause| SimplifyError::allocation(i, "occupied symbol numbers", cause))?,
                scratch,
            );
            for rec in v.refs {
                if let Some(bit) = used.get_mut(crate::index(rec.place)) {
                    *bit = true;
                }
            }
            let Some(free) = used.iter().position(|&x| !x) else { continue };
            let Ok(place) = u32::try_from(free) else { continue };
            sym = place;
        }
        let Some(split) = split_leaf_fastpath(v, sym, opts, alloc)? else { continue };
        let parent_id = parent.id;
        ids.try_reserve(1)
            .map_err(|cause| SimplifyError::allocation(i, "slow path body identity", cause))?;
        let slow_id = slow_identity(parent_id, &mut ids);
        let slow_ref = split.slow_ref;
        let mut imported_refs = Vec::new_in(alloc);
        crate::simplify::reserve_column(&mut imported_refs, v.refs.len(), i, "slow path references")?;
        for (j, &rec) in v.refs.iter().enumerate() {
            if rec.kind != RefKind::Data.to_word() {
                let caller_ref = RefId(column_index(j)?);
                imported_refs.push(ImportedRef {
                    caller_ref, source_body: parent_id, source_ref: caller_ref, rec,
                });
            }
        }
        let summary = FnSummary::try_compute(split.slow.view(), &alloc)?;
        let fast_summary = FnSummary::try_compute(split.fast.view(), &alloc)?;
        let mut read = Vec::new_in(alloc);
        crate::simplify::reserve_column(&mut read, parent.read.len(), i, "slow path dependencies")?;
        read.extend_from_slice(&parent.read);
        let slow = OptimizedBody {
            id: slow_id,
            func: split.slow,
            prev_summary: summary,
            summary,
            read,
            imported_refs,
            summary_changed: false,
        };
        let rec = *split.fast.refs.get(slow_ref.index()).ok_or(SimplifyError::Refused {
            inst: 0, what: "a fast path missing its outlined function reference",
        })?;
        splits.try_push(FastpathSplitRecord { parent_id, slow_id, slow_ref })
            .map_err(|failure| SimplifyError::allocation(i, "fast path split records", failure.why))?;
        crate::simplify::reserve_column(&mut parent.imported_refs, 1, i, "fast path references")?;
        let import = ImportedRef {
            caller_ref: slow_ref, source_body: slow_id, source_ref: ImportedRef::DIRECT_BODY_REF,
            rec,
        };
        pending.try_push((i, split.fast, import, fast_summary, slow))
            .map_err(|failure| SimplifyError::allocation(i, "pending fast path splits", failure.why))?;
        stats.splits += 1;
        stats.targets += split.stats.targets;
        stats.shared_insts += split.stats.shared_insts;
        stats.kept_insts += split.stats.kept_insts;
        stats.cold_targets += split.stats.cold_targets;
    }
    bodies.try_reserve_exact(pending.len())
        .map_err(|cause| SimplifyError::allocation(0, "outlined LTO bodies", cause))?;
    // Indices came from the unchanged original prefix. Append in record order.
    pending.as_mut_slice().reverse();
    while let Some((i, fast, import, summary, slow)) = pending.pop() {
        let parent = bodies.get_mut(i).ok_or(INVALID_LAYOUT)?;
        parent.func = fast;
        parent.imported_refs.push(import);
        parent.summary = summary;
        parent.summary_changed = summary.summary_hash != parent.prev_summary.summary_hash;
        bodies.push(slow);
    }
    Ok(FastpathModuleResult { splits: splits.into_inner(), arena: Erased::new(alloc), stats })
}

#[cfg(test)]
mod tests {
    use core::alloc::Allocator;

    use crate::tests::{must_ok, must_ok_msg, must_some};
    use super::{FastpathOpts, split_leaf_fastpath};
    use crate::{
        Block, BlockKind, Flags, Func, IntCond, Op, Ty, View,
        body::{Bodies, BodyId},
        builder::{Builder, Full, MemAttrs, Param, Variadic},
        eval::{self, Outcome, Val},
        func::{Conv, FnAttrs, Inline, ParamKind, RefId, RefKind, SigId, SlotKind},
        lto::for_eval,
        verify,
    };

    const ROOT: BodyId = BodyId([1; 32]);
    const SLOW: BodyId = BodyId([2; 32]);
    const DOUBLE: BodyId = BodyId([3; 32]);

    struct Bank<'a> {
        slow_ref: RefId,
        slow: View<'a>,
        double: View<'a>,
    }

    impl Bodies for Bank<'_> {
        fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
            if from == ROOT && reference == self.slow_ref {
                return Some((SLOW, self.slow));
            }
            ((from == ROOT || from == SLOW) && reference == RefId(0)).then_some((DOUBLE, self.double))
        }
    }

    // Each tag carries a block argument. The slow path also needs an entry constant.
    fn tagged<const N: usize, A: Allocator + Copy>(alloc: A) -> Func<A> {
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let p = [Param::of(Ty::I64)];
        let sig = b.sig(Conv::C, Variadic::No, &p, &p);
        b.set_signature(sig);
        let double = b.reference(RefKind::Func, 0);
        let [entry, hit] = [(); 2].map(|_| b.create_block(BlockKind::Normal));
        let misses = [(); N].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let tag = b.param(Ty::I64);
        let ten = b.iconst(Ty::I64, 10);
        let payload = [b.binary(Op::Add, Flags::NONE, tag, ten)];
        let cases = misses.map(|block| (u128::from(block.0 - 2), (block, &payload[..])));
        b.switch(tag, (hit, &[]), &cases);
        b.begin(hit);
        b.ret(&payload);
        for (i, block) in misses.into_iter().enumerate() {
            b.begin(block);
            let x = b.param(Ty::I64);
            let y = b.call(Flags::NONE, double, sig, &[x]);
            let z = b.binary(Op::Add, Flags::NONE, y, ten);
            let offset = b.iconst(Ty::I64, u128::from(crate::size64(i)));
            let result = b.binary(Op::Add, Flags::NONE, z, offset);
            b.ret(&[result]);
        }
        must_ok(b.finish_checked())
    }

    fn doubling<A: Allocator + Copy>(alloc: A) -> Func<A> {
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let p = [Param::of(Ty::I64)];
        let sig = b.sig(Conv::C, Variadic::No, &p, &p);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let twice = b.binary(Op::Add, Flags::NONE, x, x);
        b.ret(&[twice]);
        must_ok(b.finish_checked())
    }

    fn check_tags<const N: usize>(dispatch: Op, cost_budget: usize) {
        let alloc = blaze_own::testing::heap().alloc();
        let input = tagged::<N, _>(alloc);
        let opts = FastpathOpts { cost_budget, ..FastpathOpts::default() };
        let split = must_some(must_ok(split_leaf_fastpath(input.view(), 1, opts, alloc)));
        let fast = must_ok(verify(split.fast.view())).view();
        let slow = must_ok(verify(split.slow.view())).view();
        assert_eq!(FnAttrs(slow.head.attrs).inline(), Inline::Never);
        assert_eq!(slow.op(slow.block(Block(0)).end - 1), dispatch);
        assert_eq!(fast.reference(split.slow_ref).place, 1);
        assert!(fast.slots.is_empty());
        assert!((0..fast.len()).all(|i| !matches!(fast.op(i), Op::Call | Op::SlotAddr)));
        let mut tails = 0;
        for i in (0..fast.len()).filter(|&i| fast.op(i) == Op::TailCall) {
            assert_eq!(fast.operands(i).reference(), split.slow_ref);
            tails += 1;
        }
        assert_eq!(tails, N);

        let double = doubling(alloc);
        let bank = Bank { slow_ref: split.slow_ref, slow, double: double.view() };
        // The evaluator rejects TailCall. Only paths reaching one need its Call + Return form.
        let expanded = for_eval(fast, alloc);
        for tag in 0..=u128::from(crate::size64(N)) {
            let args = [Val::Int(tag)];
            let before = must_ok(eval::run_calls_in(input.view(), ROOT, &args, 1000, &bank, alloc));
            let hit = tag == u128::from(crate::size64(N));
            let after = must_ok(eval::run_calls_in(if hit { fast } else { expanded.view() }, ROOT, &args, 1000, &bank, alloc));
            let expected = if hit { tag + 10 } else { 3 * tag + 30 };
            assert!(matches!(&before, Outcome::Returned(v) if v[..] == [Val::Int(expected)]));
            assert_eq!(before, after, "tag {tag}");
        }
    }

    #[test]
    fn later_invalid_body_does_not_publish_an_earlier_split() {
        let alloc = blaze_own::testing::heap().alloc();
        let original = tagged::<1, _>(alloc);
        let summary = super::FnSummary::compute(original.view(), &alloc);
        let mut bodies = blaze_own::Vec::new_in(alloc);
        for id in [ROOT, DOUBLE] {
            let mut func = original.view().to_func_in(alloc);
            if id == DOUBLE {
                func.flags.clear();
            }
            bodies.push(super::OptimizedBody {
                id, func, prev_summary: summary, summary,
                read: super::Vec::new_in(alloc),
                imported_refs: super::Vec::new_in(alloc),
                summary_changed: false,
            });
        }
        let mut module = super::ModuleLto {
            bodies, fastpath: None, scc_count: 2, total_inlined_bodies: 0,
            simplify_stats: crate::lto::LtoSimplifyStats::default(),
        };
        assert!(matches!(
            super::split_leaf_fastpaths(&mut module, FastpathOpts::default(), alloc),
            Err(super::SimplifyError::Verify(_))
        ));
        assert_eq!(module.bodies.len(), 2);
        let first = must_some(module.bodies.first());
        assert_eq!(first.func.view(), original.view());
        assert!(first.imported_refs.is_empty());
    }

    #[test]
    fn refused_slow_body_append_preserves_parent_and_allows_retry() {
        use blaze_own::testing::{FailAt, TestHeap};

        // Only the module vector uses this allocator, so the refusal targets
        // the final reservation independently of scratch allocation order.
        let storage = FailAt::never(TestHeap);
        let work = FailAt::never(TestHeap);
        let alloc = &work;
        let original = tagged::<1, _>(alloc);
        let summary = super::FnSummary::compute(original.view(), &alloc);
        let mut bodies = blaze_own::Vec::with_capacity_in(1, &storage);
        bodies.push(super::OptimizedBody {
            id: ROOT,
            func: original.view().to_func_in(alloc),
            prev_summary: summary,
            summary,
            read: super::Vec::new_in(alloc),
            imported_refs: super::Vec::new_in(alloc),
            summary_changed: false,
        });
        let mut module = super::ModuleLto {
            bodies, fastpath: None, scc_count: 1, total_inlined_bodies: 0,
            simplify_stats: crate::lto::LtoSimplifyStats::default(),
        };
        storage.fail_at(storage.seen());
        assert!(matches!(
            super::split_leaf_fastpaths(&mut module, FastpathOpts::default(), alloc),
            Err(super::SimplifyError::Build(crate::BuildError::Allocation {
                table: "outlined LTO bodies", cause: blaze_own::AllocFailure::Refused { .. }, ..
            }))
        ));
        assert_eq!(module.bodies.len(), 1);
        let first = must_some(module.bodies.first());
        assert_eq!(first.func.view(), original.view());
        assert!(first.imported_refs.is_empty());
        assert_eq!(first.summary.summary_hash, summary.summary_hash);
        let result = must_ok(super::split_leaf_fastpaths(&mut module, FastpathOpts::default(), alloc));
        assert_eq!(result.splits().len(), 1);
        assert_eq!(module.bodies.len(), 2);
    }

    #[test]
    fn carry_survives_the_outlined_tail_transfer() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let mut cold = Param::of(Ty::PTR);
        cold.facts.deref = 65536;
        let flag = Param::of(Ty::I1);
        let sig = b.sig(Conv::BlazeResult, Variadic::No, &[cold, flag], &[flag]);
        let write_error = b.sig(Conv::C, Variadic::No, &[cold], &[]);
        b.set_signature(sig);
        let helper = b.reference(RefKind::Func, 0);
        let start = b.create_block(BlockKind::Normal);
        let hit = b.create_block(BlockKind::Normal);
        let miss = b.create_block(BlockKind::Cold);
        b.begin(start);
        let slot = b.param(Ty::PTR);
        let failed = b.param(Ty::I1);
        b.br(Flags::NONE, failed, (miss, &[]), (hit, &[]));
        b.begin(hit);
        let clear = b.iconst(Ty::I1, 0);
        b.ret(&[clear]);
        b.begin(miss);
        let _write = b.call(Flags::NONE, helper, write_error, &[slot]);
        let set = b.iconst(Ty::I1, 1);
        b.ret(&[set]);
        let f = must_ok(b.finish_checked());
        for opts in [FastpathOpts::aarch64(), FastpathOpts::x86_64_sysv()] {
            let split = must_some(must_ok(split_leaf_fastpath(f.view(), 1, opts, alloc)));
            let fast = split.fast.view();
            let slow = split.slow.view();
            assert!(fast.sig(SigId(fast.head.sig)).is_blaze_result());
            assert!(slow.sig(SigId(slow.head.sig)).is_blaze_result());
            assert!(fast.ops.contains(&Op::TailCall.to_byte()));
            assert!(fast.slots.is_empty());
        }
    }

    #[test]
    fn both_exits_must_return_the_same_local_address() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I1)], &[Param::of(Ty::PTR)]);
        b.set_signature(sig);
        let hook_sig = b.sig(Conv::C, Variadic::No, &[], &[]);
        let hook = b.reference(RefKind::Func, 0);
        let data = b.data(b"local", 0, &[]);
        let [entry, hit, miss] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let cond = b.param(Ty::I1);
        b.br(Flags::NONE, cond, (hit, &[]), (miss, &[]));
        b.begin(hit);
        let fast = b.data_addr(data);
        b.ret(&[fast]);
        b.begin(miss);
        let _call = b.call(Flags::NONE, hook, hook_sig, &[]);
        let slow = b.data_addr(data);
        b.ret(&[slow]);
        let body = must_ok_msg(b.finish_checked(), "local data return builds");
        let opts = FastpathOpts { target_shrink_wrap: false, ..FastpathOpts::default() };
        assert!(must_ok(split_leaf_fastpath(body.view(), 1, opts, alloc)).is_none());
    }

    #[test]
    fn tag_hit_stays_frameless_and_miss_tail_calls() {
        // dead coalesces the entry jump into its sole successor.
        check_tags::<1>(Op::Return, 8);
    }

    #[test]
    fn shrink_wrap_keeps_a_trivial_guard_unless_the_exit_is_cold() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut f = tagged::<1, _>(alloc);
        let ret = f.view().terminator(Block(1));
        f.extra[crate::index(f.data[ret]) + 1] = 0; // Return the unchanged tag.
        must_ok(verify(f.view()));
        let opts = FastpathOpts::default();
        assert!(must_ok(split_leaf_fastpath(f.view(), 1, opts, alloc)).is_none());
        let off = FastpathOpts { target_shrink_wrap: false, ..opts };
        assert!(must_ok(split_leaf_fastpath(f.view(), 1, off, alloc)).is_some());
        f.block_kinds[2] = BlockKind::Cold.to_byte();
        assert!(must_ok(split_leaf_fastpath(f.view(), 1, opts, alloc)).is_some());
    }

    #[test]
    fn selector_distinguishes_all_entries_within_budget() {
        check_tags::<2>(Op::Br, 8);
        let alloc = blaze_own::testing::heap().alloc();
        let three = tagged::<3, _>(alloc);
        assert!(must_ok(split_leaf_fastpath(three.view(), 1, FastpathOpts::default(), alloc)).is_none());
        check_tags::<3>(Op::Switch, 9);
    }

    #[test]
    fn shared_loop_refreshes_the_value_passed_at_the_first_miss() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let p = [Param::of(Ty::I64)];
        let sig = b.sig(Conv::C, Variadic::No, &p, &p);
        b.set_signature(sig);
        let double_ref = b.reference(RefKind::Func, 0);
        let [entry, header, hit, miss] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let input = b.param(Ty::I64);
        let limit = b.iconst(Ty::I64, 8);
        b.jump((header, &[input]));
        b.begin(header);
        let current = b.param(Ty::I64);
        let small = b.icmp(IntCond::Ult, current, limit);
        b.br(Flags::NONE, small, (miss, &[]), (hit, &[]));
        b.begin(hit);
        let result = b.binary(Op::Add, Flags::NONE, current, limit);
        b.ret(&[result]);
        b.begin(miss);
        let next = b.call(Flags::NONE, double_ref, sig, &[current]);
        b.jump((header, &[next]));
        let original = must_ok(b.finish_checked());
        let opts = FastpathOpts::default();
        assert!(must_ok(split_leaf_fastpath(original.view(), 1, opts, alloc)).is_none());
        let opts = FastpathOpts { shared_budget: 5, ..opts };
        let split = must_some(must_ok(split_leaf_fastpath(original.view(), 1, opts, alloc)));
        assert_eq!(split.stats.shared_insts, 5);
        let double = doubling(alloc);
        let bank = Bank { slow_ref: split.slow_ref, slow: split.slow.view(), double: double.view() };
        let fast = for_eval(split.fast.view(), alloc);
        for x in [1, 3, 8] {
            let args = [Val::Int(x)];
            let before = must_ok(eval::run_calls_in(original.view(), ROOT, &args, 1000, &bank, alloc));
            let after = must_ok(eval::run_calls_in(fast.view(), ROOT, &args, 1000, &bank, alloc));
            assert_eq!(before, after);
        }
    }

    #[test]
    fn trim_dead_arguments_before_enforcing_register_limits() {
        let alloc = blaze_own::testing::heap().alloc();
        for live in 4..=9 {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let p = [Param::of(Ty::I64); 9];
            let sig = b.sig(Conv::C, Variadic::No, &p, &p[..1]);
            let callee = b.sig(Conv::C, Variadic::No, &p[..live], &p[..1]);
            b.set_signature(sig);
            let r = b.reference(RefKind::Func, 0);
            let [entry, hit, miss] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let args = p.map(|_| b.param(Ty::I64));
            let cond = b.icmp(IntCond::Ult, args[0], args[1]);
            b.br(Flags::NONE, cond, (hit, &[]), (miss, &[]));
            b.begin(hit);
            let sum = b.binary(Op::Add, Flags::NONE, args[0], args[1]);
            b.ret(&[sum]);
            b.begin(miss);
            let result = b.call(Flags::NONE, r, callee, &args[..live]);
            b.ret(&[result]);
            let f = must_ok(b.finish_checked());
            for (opts, cap) in [
                (FastpathOpts::aarch64(), 8),
                (FastpathOpts::x86_64_sysv(), 6),
                (FastpathOpts::win64(), 4),
            ] {
                let split = must_ok(split_leaf_fastpath(f.view(), 1, opts, alloc));
                assert_eq!(split.is_some(), live <= cap, "{live} live, cap {cap}");
                if let Some(parts) = split {
                    assert_eq!(parts.slow.view().params(Block(0)).len(), live);
                }
            }
        }
    }

    #[test]
    fn byval_forwards_the_existing_copy_and_preserves_sret() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let ptr = Param::of(Ty::PTR);
        let mut out = Param { kind: ParamKind::Sret, ..ptr };
        out.facts.size = 8;
        let input = Param { kind: ParamKind::Byval, ..out };
        let sig = b.sig(Conv::C, Variadic::No, &[out, input, Param::of(Ty::I1)], &[]);
        let callee = b.sig(Conv::C, Variadic::No, &[ptr, ptr], &[]);
        b.set_signature(sig);
        let r = b.reference(RefKind::Func, 0);
        let entry = b.create_block(BlockKind::Normal);
        let hit = b.create_block(BlockKind::Normal);
        let miss = b.create_block(BlockKind::Cold);
        b.begin(entry);
        let dst = b.param(Ty::PTR);
        let src = b.param(Ty::PTR);
        let cond = b.param(Ty::I1);
        b.br(Flags::NONE, cond, (hit, &[]), (miss, &[]));
        b.begin(hit);
        let zero = b.iconst(Ty::I64, 0);
        b.store(Flags::NONE, zero, dst, 0, MemAttrs::default());
        b.ret(&[]);
        b.begin(miss);
        b.call(Flags::NONE, r, callee, &[dst, src]);
        b.ret(&[]);
        let f = must_ok(b.finish_checked());
        let split = must_some(must_ok(split_leaf_fastpath(f.view(), 1, FastpathOpts::default(), alloc)));
        let slow = split.slow.view();
        let params = slow.sig(SigId(slow.head.sig)).params;
        assert_eq!(params.len(), 2);
        assert_eq!(params[0], f.view().sig(sig).params[0]);
        assert_eq!(params[1], super::plain(Ty::PTR.0));
    }

    #[test]
    fn refuse_all_calling_variadic_and_stack_dependent_paths() {
        let alloc = blaze_own::testing::heap().alloc();
        for (variadic, calls, stack) in [
            (Variadic::No, true, false),
            (Variadic::Yes, false, false),
            (Variadic::No, false, true),
        ] {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let p = [Param::of(Ty::I64)];
            let sig = b.sig(Conv::C, variadic, &p, &p);
            let callee = b.sig(Conv::C, Variadic::No, &p, &p);
            b.set_signature(sig);
            let r = b.reference(RefKind::Func, 0);
            let [entry, hit, miss] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let x = b.param(Ty::I64);
            let one = b.iconst(Ty::I64, 1);
            let cond = b.icmp(IntCond::Eq, x, one);
            b.br(Flags::NONE, cond, (hit, &[]), (miss, &[]));
            b.begin(hit);
            let y = if calls {
                b.call(Flags::NONE, r, callee, &[x])
            } else if stack {
                let slot = b.slot(8, 3, SlotKind::Temp);
                let addr = b.slot_addr(slot);
                b.store(Flags::NONE, x, addr, 0, MemAttrs::aligned(3));
                b.load(Ty::I64, Flags::NONE, addr, 0, MemAttrs::aligned(3))
            } else {
                b.binary(Op::Add, Flags::NONE, x, one)
            };
            b.ret(&[y]);
            b.begin(miss);
            let z = b.call(Flags::NONE, r, callee, &[x]);
            b.ret(&[z]);
            let f = must_ok(b.finish_checked());
            assert!(must_ok(split_leaf_fastpath(f.view(), 1, FastpathOpts::default(), alloc)).is_none());
        }
    }
}
