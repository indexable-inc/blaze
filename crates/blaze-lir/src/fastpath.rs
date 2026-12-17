//! Outline the frame-using suffix after inlining. The original entry keeps
//! every non-cold path to a leaf return. Only exits pay for a tail call.

use alloc::vec::Vec;
use core::alloc::Allocator;

use blaze_hash::{FixedState, Set, SetOpts};
use blaze_own::Vec as OwnVec;

use crate::{
    Block, BlockKind, Flags, Func, IntCond, Op, Ty, Value, View,
    body::BodyId,
    cfg::CfgAnalysis,
    func::{
        Conv, FnAttrs, Inline, NONE, ParamKind, ParamRec, RefId, RefKind, RefRec, SigId,
        SigRec, SlotKind, SlotRec,
    },
    inline::ImportedRef,
    lto::OptimizedBody,
    simplify::{
        SimplifyError,
        dce::{EmitVal, apply_val_fixups, copy_remapped_with_fixups, filled, push_emit_val},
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
    pub splits: OwnVec<FastpathSplitRecord, A>,
    pub stats: FastpathStats,
}

fn needs_frame(view: View<'_>, inst: usize) -> bool {
    use Op::*;
    match view.op(inst) {
        Call | CallIndirect | Invoke | InvokeIndirect | TailCall | TailCallIndirect
        | Memcpy | Memmove | Memset | Memcmp | TlsAddr | Resume | Asm | AsmBr
        | Suspend | Cancelled | DynAlloca | StackSave | StackRestore | StackPointer
        | FrameAddress | ReturnAddress | Frem => true,
        Add | Sub | Mul | Neg | Udiv | Sdiv | Urem | Srem | And | Or | Xor | Not
        | Shl | Lshr | Ashr | Rotl | Rotr | Umulhi | Smulhi | UaddSat | SaddSat
        | UsubSat | SsubSat | Umin | Umax | Smin | Smax | UaddOverflow | SaddOverflow
        | UsubOverflow | SsubOverflow | UmulOverflow | SmulOverflow | Clz | Ctz
        | Popcnt | Bswap | Bitrev | Icmp | Fcmp | Select | Zext | Sext | Trunc
        | Fpext | Fptrunc | FptoUi | FptoSi | UitoFp | SitoFp | Bitcast | Fadd
        | Fsub | Fmul | Fdiv | FminNum | FmaxNum | Fminimum | Fmaximum | Fcopysign
        | Fneg | Fabs | Sqrt | Floor | Ceil | Ftrunc | Nearest | Fround | Fma
        | Fmuladd | AtomicLoad | AtomicStore | AtomicRmw | Cmpxchg => {
            let wide = |ty: Ty| ty == Ty::I128 || ty == Ty::F128;
            let mut helper = wide(Ty(view.tys[inst]));
            view.each_value(inst, |v| helper |= wide(view.ty(Value(v))));
            helper
        }
        Param | Iconst | IconstWide | Fconst | FconstWide | Vconst | Null | Uninit
        | Freeze | Assume | PtrAdd | PtrAddr | Expose | FromExposed | PtrWithAddr
        | FuncAddr | DataAddr | SlotAddr | SlotLive | SlotDead | Load | Store | Fence
        | Splat | Extract | Insert | Shuffle | Swizzle | ReduceAdd | ReduceMul
        | ReduceAnd | ReduceOr | ReduceXor | ReduceUmin | ReduceUmax | ReduceSmin
        | ReduceSmax | ReduceFadd | ReduceFmul | ReduceFmin | ReduceFmax | Bitmask
        | MaskedLoad | MaskedStore | Gather | Scatter | TargetIntrinsic | Project
        | Jump | Br | Switch | Return | Unreachable | Trap | AddrSpaceCast | GpuBarrier
        | SubgroupOp | GpuBuiltin | GpuDiscard | GpuDeriv | TexSample | RayQuery => false,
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
    cfg: &CfgAnalysis<A>, seen: &mut [bool], allowed: &[bool], reverse: bool, alloc: A,
) {
    let mut work = Vec::new_in(alloc);
    for (i, &seed) in seen.iter().enumerate() {
        if seed {
            work.push(i as u32);
        }
    }
    while let Some(b) = work.pop() {
        let edges = if reverse { cfg.preds(b) } else { cfg.succs(b) };
        for &s in edges {
            let i = s as usize;
            if !seen[i] && allowed[i] {
                seen[i] = true;
                work.push(s);
            }
        }
    }
}

struct Partition<A: Allocator> {
    keep: OwnVec<bool, A>,
    rest: OwnVec<bool, A>,
    targets: Vec<usize, A>,
    stats: FastpathStats,
}

// A trivial guard can already avoid a prologue by machine shrink-wrapping.
// Count stores only on the return side, excluding setup shared with the call.
fn trivial_exit<A: Allocator + Copy>(
    v: View<'_>, cfg: &CfgAnalysis<A>, p: &Partition<A>, alloc: A,
) -> bool {
    let mut to_rest = filled(v.blocks(), false, &alloc);
    for &t in &p.targets {
        to_rest[t] = true;
    }
    flood(cfg, &mut to_rest, &p.keep, true, alloc);
    let own = v.sig(SigId(v.head.sig)).params;
    let mut stored = false;
    let mut size = 0;
    for b in 0..v.blocks() {
        let block = Block(b as u32);
        if p.rest[b] {
            size += v.block(block).len();
        }
        if !p.keep[b] {
            continue;
        }
        let term = v.terminator(block);
        if v.op(term) == Op::Return && v.operands(term).values().iter().any(|x| !trivial(v, x.index(), 4)) {
            return false;
        }
        if to_rest[b] || p.rest[b] {
            continue;
        }
        for i in v.block(block) {
            if matches!(v.op(i), Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::MaskedStore | Op::Scatter) {
                return false;
            }
            if v.op(i) == Op::Store {
                let mut o = v.operands(i);
                let x = o.value().index();
                let dst = root(v, o.value().index());
                let Some(param) = own.get(dst) else { return false };
                let copy = param.kind == ParamKind::Sret as u8 && (trivial(v, x, 4)
                    || (v.op(x) == Op::Load && root(v, v.operands(x).value().index()) < own.len()));
                if !copy && !constant(v.op(x)) {
                    return false;
                }
                stored = true;
            }
        }
    }
    if !stored || size > 16 {
        return true;
    }
    // The small-store exception applies only to an acyclic suffix.
    let mut degree = filled(v.blocks(), 0usize, &alloc);
    let mut work = Vec::new_in(alloc);
    for b in 0..v.blocks() {
        if p.rest[b] {
            degree[b] = cfg.preds(b as u32).iter().filter(|&&x| p.rest[x as usize]).count();
            if degree[b] == 0 {
                work.push(b);
            }
        }
    }
    while let Some(b) = work.pop() {
        for &s in cfg.succs(b as u32) {
            degree[s as usize] -= 1;
            if degree[s as usize] == 0 {
                work.push(s as usize);
            }
        }
    }
    degree.iter().any(|&d| d != 0)
}

fn partition<A: Allocator + Copy>(
    v: View<'_>, cfg: &CfgAnalysis<A>, opts: FastpathOpts, alloc: A,
) -> Option<Partition<A>> {
    let n = v.blocks();
    let mut clean = filled(n, false, &alloc);
    let mut frame = filled(n, false, &alloc);
    for b in 0..n {
        let block = Block(b as u32);
        frame[b] = v.block(block).any(|i| needs_frame(v, i));
        clean[b] = !frame[b] && v.block_kind(block) == BlockKind::Normal;
    }
    let mut keep = filled(n, false, &alloc);
    for round in 0..4 {
        if !clean[0] {
            return None;
        }
        keep.fill(false);
        keep[0] = true;
        flood(cfg, &mut keep, &clean, false, alloc);
        let reachable = keep.clone();
        for b in 0..n {
            keep[b] &= v.op(v.terminator(Block(b as u32))) == Op::Return;
        }
        flood(cfg, &mut keep, &reachable, true, alloc);
        if !keep[0] {
            return None;
        }
        // Computing an address for the suffix is fine. A kept use would
        // instead expose the caller's frame across the tail transfer.
        let mut changed = false;
        if !v.slots.is_empty() {
            for b in 0..n {
                if keep[b] {
                    for i in v.block(Block(b as u32)) {
                        v.each_value(i, |x| {
                            if v.op(x as usize) == Op::SlotAddr {
                                clean[b] = false;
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
    let mut targets = Vec::new_in(alloc);
    let mut rest = filled(n, false, &alloc);
    let mut stats = FastpathStats { splits: 1, ..FastpathStats::default() };
    for b in 0..n {
        let block = Block(b as u32);
        if keep[b] {
            stats.kept_insts += v.block(block).len();
        } else if cfg.preds(b as u32).iter().any(|&x| keep[x as usize]) {
            if v.block_kind(block).is_landing() {
                return None;
            }
            let cold = v.block_kind(block) == BlockKind::Cold || v.block(block).any(|i| {
                v.op(i) == Op::Trap || (matches!(v.op(i), Op::Call | Op::Invoke)
                    && v.flags(i).contains(Flags::COLD))
            });
            stats.cold_targets += usize::from(cold);
            rest[b] = true;
            targets.push(b);
        }
    }
    stats.targets = targets.len();
    if targets.is_empty() || targets.len() > opts.cost_budget / 3 {
        return None;
    }
    clean.fill(true);
    flood(cfg, &mut rest, &clean, false, alloc);
    if !(0..n).any(|b| rest[b] && frame[b]) {
        return None;
    }
    for b in 0..n {
        if keep[b] && rest[b] {
            stats.shared_insts += v.block(Block(b as u32)).len();
        }
    }
    if stats.shared_insts > opts.shared_budget || stats.shared_insts > opts.cost_budget - 3 * targets.len() {
        return None;
    }
    let p = Partition { keep, rest, targets, stats };
    if opts.target_shrink_wrap && !opts.win64 && stats.cold_targets != stats.targets
        && trivial_exit(v, cfg, &p, alloc)
    {
        return None;
    }
    Some(p)
}

struct Way<A: Allocator> {
    block: usize,
    // (old instruction, slow argument position), including target params last.
    args: Vec<(usize, usize), A>,
    live: usize,
}

struct Layout<A: Allocator> {
    params: Vec<ParamRec, A>,
    ways: Vec<Way<A>, A>,
    rematerialize: Vec<usize, A>,
    home: OwnVec<u32, A>,
}

fn plain(ty: u16) -> ParamRec {
    ParamRec { ty, ..ParamRec::default() }
}

fn fits(params: &[ParamRec], selector: bool, opts: FastpathOpts) -> bool {
    let mut ints = usize::from(selector);
    let mut fps = 0;
    for p in params {
        let ty = Ty(p.ty);
        if p.kind == ParamKind::Byval as u8 || ty == Ty::I128 || ty == Ty::F128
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

fn layout<A: Allocator + Copy>(
    v: View<'_>, cfg: &CfgAnalysis<A>, p: &Partition<A>, opts: FastpathOpts, alloc: A,
) -> Option<Layout<A>> {
    let mut home = filled(v.len(), NONE, &alloc);
    for b in 0..v.blocks() {
        if p.keep[b] {
            home[v.block(Block(b as u32))].fill(b as u32);
        }
    }
    // At most 64 distinct candidates, including loop definitions. Stop
    // liveness at a redefinition in the copy, even for a block parameter.
    let mut candidates = Vec::new_in(alloc);
    let mut rematerialize = Vec::new_in(alloc);
    let mut index = filled(v.len(), NONE, &alloc);
    let mut live = filled(v.blocks(), 0u64, &alloc);
    let mut kill = filled(v.blocks(), 0u64, &alloc);
    for b in 0..v.blocks() {
        if !p.rest[b] {
            continue;
        }
        for i in v.block(Block(b as u32)) {
            v.each_value(i, |x| {
                let x = x as usize;
                let h = home[x];
                if h == NONE {
                    return;
                }
                if index[x] == NONE {
                    if remat(v.op(x)) {
                        rematerialize.push(x);
                        index[x] = 64;
                    } else {
                        index[x] = candidates.len() as u32;
                        candidates.push(x);
                    }
                }
                if index[x] < 64 {
                    let bit = 1u64 << index[x];
                    kill[h as usize] |= bit;
                    if h as usize != b {
                        live[b] |= bit;
                    }
                }
            });
            if candidates.len() > 64 {
                return None;
            }
        }
    }
    let mut work = Vec::new_in(alloc);
    for b in 0..v.blocks() {
        if live[b] != 0 {
            work.push(b);
        }
    }
    while let Some(b) = work.pop() {
        for &pred in cfg.preds(b as u32) {
            let a = pred as usize;
            let add = live[b] & !kill[a] & !live[a];
            if p.rest[a] && add != 0 {
                live[a] |= add;
                work.push(a);
            }
        }
    }

    let own = v.sig(SigId(v.head.sig)).params;
    let mut params = own.to_vec_in(alloc);
    let mut ways = Vec::new_in(alloc);
    let mut bound = filled(own.len(), false, &alloc);
    for &block in &p.targets {
        let mut used = filled(params.len(), false, &alloc);
        let mut args = Vec::new_in(alloc);
        let mine = candidates.iter().enumerate().filter_map(|(k, &x)| {
            (live[block] & (1u64 << k) != 0).then_some(x)
        });
        // Entry parameters are the first instructions. Always forward
        // sret, even when the IR does not read the pointer on this edge.
        for x in mine.clone().filter(|&x| x < own.len()) {
            used[x] = true;
            args.push((x, x));
        }
        for (j, param) in own.iter().enumerate() {
            if param.kind == ParamKind::Sret as u8 && !used[j] {
                used[j] = true;
                args.push((j, j));
            }
        }
        let xfer = v.params(Block(block as u32));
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
            let param = plain(v.tys[x]);
            let free = (own.len()..params.len()).chain(0..own.len())
                .find(|&j| !used[j] && params[j] == param);
            let j = free.unwrap_or_else(|| {
                params.push(param);
                used.push(false);
                params.len() - 1
            });
            used[j] = true;
            args.push((x, j));
        }
        bound.resize(params.len(), false);
        for &(_, j) in &args {
            bound[j] = true;
        }
        ways.push(Way { block, live: args.len() - count, args });
    }
    let selector = ways.len() > 1;
    if !fits(&params, selector, opts) {
        let mut renumber = filled(params.len(), 0usize, &alloc);
        let mut kept = Vec::new_in(alloc);
        for (j, &param) in params.iter().enumerate() {
            if bound[j] {
                renumber[j] = kept.len();
                kept.push(if param.kind == ParamKind::Sret as u8 { param } else { plain(param.ty) });
            }
        }
        if !fits(&kept, selector, opts) {
            return None;
        }
        for way in &mut ways {
            for (_, j) in &mut way.args {
                *j = renumber[*j];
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

// Preserve table indices (including self calls with the original signature),
// but rebuild all instruction columns and the packed extra stream together.
fn shell<A: Allocator + Copy>(v: View<'_>, layout: &Layout<A>, alloc: A) -> Func<A> {
    let mut f = View {
        ops: &[], flags: &[], tys: &[], data: &[], attrs: &[], locs: &[], extra: &[],
        block_starts: &[], block_kinds: &[], ..v
    }.to_func_in(alloc);
    let sig = v.sigs[v.head.sig as usize];
    f.sigs.push(SigRec {
        first: f.sig_params.len() as u32,
        params: layout.params.len() as u16,
        ..sig
    });
    f.sig_params.extend_from_slice(&layout.params);
    f.sig_params.extend_from_slice(v.sig(SigId(v.head.sig)).rets);
    f
}

fn begin<A: Allocator>(f: &mut Func<A>, kind: BlockKind) {
    f.block_starts.push(f.ops.len() as u32);
    f.block_kinds.push(kind as u8);
}

fn emit<A: Allocator>(f: &mut Func<A>, op: Op, ty: Ty, data: u32) -> u32 {
    let i = f.ops.len() as u32;
    f.ops.push(op.to_byte());
    f.flags.push(Flags::NONE.0);
    f.tys.push(ty.0);
    f.data.push(data);
    f.attrs.push(0);
    f.locs.push(0);
    i
}

fn extra<A: Allocator>(f: &mut Func<A>, op: Op, ty: Ty, words: &[u32]) -> u32 {
    let start = f.extra.len() as u32;
    f.extra.extend_from_slice(words);
    emit(f, op, ty, start)
}

fn zero<A: Allocator>(f: &mut Func<A>, ty: Ty) -> u32 {
    if ty.is_vector() || ty == Ty::F64 {
        let op = if ty.is_vector() { Op::Vconst } else { Op::FconstWide };
        extra(f, op, ty, &[0; 4][..ty.const_words() as usize])
    } else {
        let op = if ty.is_float() { Op::Fconst } else if ty.is_ptr() { Op::Null } else { Op::Iconst };
        emit(f, op, ty, 0)
    }
}

fn fast_half<A: Allocator + Copy>(
    v: View<'_>, p: &Partition<A>, layout: &Layout<A>, sym: u32, alloc: A,
) -> Result<(Func<A>, RefId), SimplifyError> {
    let mut f = shell(v, layout, alloc);
    let slow_ref = RefId(f.refs.len() as u32);
    f.refs.push(RefRec { place: sym, kind: RefKind::Func as u32 });
    let sig = v.sigs.len() as u32;
    let mut blocks = filled(v.blocks(), NONE, &alloc);
    let mut next = 0;
    for b in 0..v.blocks() {
        if p.keep[b] || p.targets.binary_search(&b).is_ok() {
            blocks[b] = next;
            next += 1;
        }
    }
    let mut values = filled(v.len(), NONE, &alloc);
    let mut fixups = OwnVec::new_in(alloc);
    for b in 0..v.blocks() {
        if blocks[b] == NONE {
            continue;
        }
        let block = Block(b as u32);
        begin(&mut f, v.block_kind(block));
        let range = if p.keep[b] { v.block(block) } else { v.params(block) };
        for i in range {
            if !matches!(v.op(i), Op::SlotAddr | Op::SlotLive | Op::SlotDead) {
                values[i] = copy_remapped_with_fixups(&v, i, &values, Some(&blocks), &mut f, &mut fixups);
            }
        }
        if p.keep[b] {
            continue;
        }
        let ti = p.targets.binary_search(&b).map_err(|_| SimplifyError::Refused {
            inst: v.terminator(block), what: "a fast path exit without a target",
        })?;
        let way = layout.ways.get(ti).ok_or(SimplifyError::Refused {
            inst: v.terminator(block), what: "a fast path exit without an argument layout",
        })?;
        // Values can be defined later in layout order. Defer those
        // operands until the final map is complete, just like copied edges.
        let mut args = Vec::new_in(alloc);
        let own = v.sig(SigId(v.head.sig)).params;
        for (j, &param) in layout.params.iter().enumerate() {
            let arg = if layout.ways.len() > 1 && j + 1 == layout.params.len() {
                EmitVal::New(emit(&mut f, Op::Iconst, Ty::I32, ti as u32))
            } else if let Some(&(x, _)) = way.args.iter().find(|pair| pair.1 == j) {
                EmitVal::resolve(&values, x as u32)
            } else if own.get(j) == Some(&param) {
                EmitVal::New(values[j])
            } else {
                EmitVal::New(zero(&mut f, Ty(param.ty)))
            };
            args.push(arg);
        }
        let start = f.extra.len() as u32;
        f.extra.extend_from_slice(&[slow_ref.0, sig, args.len() as u32]);
        for arg in args {
            push_emit_val(&mut f, arg, &mut fixups);
        }
        emit(&mut f, Op::TailCall, Ty::NONE, start);
    }
    apply_val_fixups(&mut f, &values, &fixups, "fast path uses an outlined definition")?;
    f.variables.clear();
    f.slots.clear();
    // dead requires valid input and verifies its compacted output.
    verify_in(f.view(), alloc).map_err(SimplifyError::Verify)?;
    let fast = dead(f.view(), alloc)?;
    Ok((fast, slow_ref))
}

fn target<A: Allocator>(f: &mut Func<A>, way: &Way<A>, blocks: &[u32]) {
    f.extra.push(blocks[way.block]);
    f.extra.push((way.args.len() - way.live) as u32);
    for &(_, j) in &way.args[way.live..] {
        f.extra.push(j as u32);
    }
}

fn dispatch<A: Allocator>(f: &mut Func<A>, layout: &Layout<A>, blocks: &[u32], pads: bool) {
    let n = layout.ways.len();
    let dest = |f: &mut Func<A>, i: usize| {
        if pads {
            f.extra.extend_from_slice(&[1 + i as u32, 0]);
        } else {
            target(f, &layout.ways[i], blocks);
        }
    };
    if n == 1 {
        let start = f.extra.len() as u32;
        dest(f, 0);
        emit(f, Op::Jump, Ty::NONE, start);
    } else {
        let selector = layout.params.len() as u32 - 1;
        if n == 2 {
            // Blaze Br takes i1, while the ABI selector is i32.
            let one = emit(f, Op::Iconst, Ty::I32, 1);
            let cond = extra(f, Op::Icmp, Ty::I1, &[IntCond::Eq as u32, selector, one]);
            let start = f.extra.len() as u32;
            f.extra.push(cond);
            dest(f, 1);
            dest(f, 0);
            emit(f, Op::Br, Ty::NONE, start);
        } else {
            let start = f.extra.len() as u32;
            f.extra.push(selector);
            dest(f, n - 1);
            f.extra.push(n as u32 - 1);
            for i in 0..n - 1 {
                f.extra.push(i as u32);
                dest(f, i);
            }
            emit(f, Op::Switch, Ty::NONE, start);
        }
    }
}

fn slow_half<A: Allocator + Copy>(
    v: View<'_>, p: &Partition<A>, layout: &Layout<A>, alloc: A,
) -> Result<Func<A>, SimplifyError> {
    let mut f = shell(v, layout, alloc);
    f.head.sig = v.sigs.len() as u32;
    f.head.attrs = FnAttrs(v.head.attrs).with_inline(Inline::Never).0;
    begin(&mut f, BlockKind::Normal);
    for param in &layout.params {
        emit(&mut f, Op::Param, Ty(param.ty), 0);
    }
    let mut values = filled(v.len(), NONE, &alloc);
    let mut fixups = OwnVec::new_in(alloc);
    for &x in &layout.rematerialize {
        values[x] = copy_remapped_with_fixups(&v, x, &values, None, &mut f, &mut fixups);
    }

    // Direct substitution works unless a loop redefines the value or two
    // ways pack it differently. In those cases use a private slot, subsequently
    // promoted to SSA by scalar_replace.
    let mut addr = filled(v.len(), NONE, &alloc);
    let mut spills = false;
    for way in &layout.ways {
        for &(x, j) in &way.args[..way.live] {
            if addr[x] != NONE {
                continue;
            }
            if !p.rest[layout.home[x] as usize] && (values[x] == NONE || values[x] == j as u32) {
                values[x] = j as u32;
            } else {
                spills = true;
                let size = crate::arith::ceil_div_u32(Ty(v.tys[x]).bits(v.head.ptr_bits), 8);
                let slot = f.slots.len() as u32;
                f.slots.push(SlotRec {
                    size, align: size.trailing_zeros() as u8, kind: SlotKind::Temp as u8, pad: [0; 2],
                });
                addr[x] = emit(&mut f, Op::SlotAddr, Ty::PTR, slot);
            }
        }
    }
    let pads = spills && layout.ways.len() > 1;
    let mut next = if pads { 1 + layout.ways.len() as u32 } else { 1 };
    let mut blocks = filled(v.blocks(), NONE, &alloc);
    for b in 0..v.blocks() {
        if p.rest[b] {
            blocks[b] = next;
            next = next.checked_add(1).ok_or(SimplifyError::Refused {
                inst: v.terminator(Block(b as u32)), what: "too many outlined blocks",
            })?;
        }
    }
    if pads {
        dispatch(&mut f, layout, &blocks, true);
    }
    if spills {
        for way in &layout.ways {
            if pads {
                begin(&mut f, v.block_kind(Block(way.block as u32)));
            }
            for &(x, j) in &way.args[..way.live] {
                if addr[x] != NONE {
                    extra(&mut f, Op::Store, Ty::NONE, &[j as u32, addr[x], 0]);
                }
            }
            if pads {
                let start = f.extra.len() as u32;
                target(&mut f, way, &blocks);
                emit(&mut f, Op::Jump, Ty::NONE, start);
            }
        }
    }
    if !pads {
        dispatch(&mut f, layout, &blocks, false);
    }

    for b in 0..v.blocks() {
        if !p.rest[b] {
            continue;
        }
        let block = Block(b as u32);
        begin(&mut f, v.block_kind(block));
        for i in v.params(block) {
            values[i] = copy_remapped_with_fixups(&v, i, &values, Some(&blocks), &mut f, &mut fixups);
        }
        // All parameters precede even the first spill store.
        if spills {
            for i in v.params(block) {
                if addr[i] != NONE {
                    extra(&mut f, Op::Store, Ty::NONE, &[values[i], addr[i], 0]);
                }
            }
        }
        for i in v.params(block).end..v.block(block).end {
            if remat(v.op(i)) && values[i] != NONE {
                continue;
            }
            if spills {
                v.each_value(i, |x| {
                    let x = x as usize;
                    if addr[x] != NONE {
                        values[x] = extra(&mut f, Op::Load, Ty(v.tys[x]), &[addr[x], 0]);
                    }
                });
            }
            values[i] = copy_remapped_with_fixups(&v, i, &values, Some(&blocks), &mut f, &mut fixups);
            if addr[i] != NONE {
                extra(&mut f, Op::Store, Ty::NONE, &[values[i], addr[i], 0]);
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
    if view.refs.len() >= NONE as usize || view.sigs.len() >= NONE as usize {
        return Ok(None);
    }
    let sig = view.sig(SigId(view.head.sig));
    if sig.bits & SigRec::VARIADIC != 0 || view.block(Block(0)).any(|i| needs_frame(view, i)) {
        return Ok(None);
    }
    match Conv::from_byte(sig.conv) {
        Some(Conv::C | Conv::Aapcs) => {}
        Some(Conv::Win64) => {
            opts.win64 = true;
            opts.max_int_regs = opts.max_int_regs.min(4);
        }
        Some(Conv::SysV64) => {
            opts.max_int_regs = if opts.win64 { 6 } else { opts.max_int_regs.min(6) };
            opts.win64 = false;
        }
        Some(Conv::PreserveMost | Conv::BlazeResult | Conv::GpuVertex | Conv::GpuFragment
            | Conv::GpuKernel | Conv::GpuDevice) | None => return Ok(None),
    }
    // Suspension changes the identity of the frame the coroutine pass owns.
    if view.ops.contains(&Op::Suspend.to_byte()) || view.ops.contains(&Op::Cancelled.to_byte()) {
        return Ok(None);
    }
    let cfg = CfgAnalysis::build(&view, alloc);
    let Some(p) = partition(view, &cfg, opts, alloc) else { return Ok(None) };
    let Some(layout) = layout(view, &cfg, &p, opts, alloc) else { return Ok(None) };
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
pub fn split_leaf_fastpaths<A: Allocator + Copy>(
    bodies: &mut OwnVec<OptimizedBody<A>, A>, opts: FastpathOpts, alloc: A,
) -> Result<FastpathModuleResult<A>, SimplifyError> {
    let orig_len = bodies.len();
    let mut ids = Set::new(SetOpts { hasher: FixedState, alloc, capacity: Some(orig_len) });
    for body in bodies.iter() {
        if !ids.insert(body.id) {
            return Err(SimplifyError::Refused { inst: 0, what: "duplicate LTO body identity" });
        }
    }
    let mut splits = OwnVec::new_in(alloc);
    let mut stats = FastpathStats::default();
    for i in 0..orig_len {
        let parent = &mut bodies[i];
        let v = parent.func.view();
        let mut sym = 0;
        for rec in v.refs {
            if rec.kind == RefKind::Func as u32 {
                sym = sym.max(rec.place.saturating_add(1));
            }
        }
        if sym == NONE {
            // Sparse symbol numbers may already include u32::MAX.
            let mut used = filled(v.refs.len() + 1, false, &alloc);
            for rec in v.refs {
                if let Some(bit) = used.get_mut(rec.place as usize) {
                    *bit = true;
                }
            }
            let Some(free) = used.iter().position(|&x| !x) else { continue };
            let Ok(place) = u32::try_from(free) else { continue };
            sym = place;
        }
        let Some(split) = split_leaf_fastpath(v, sym, opts, alloc)? else { continue };
        let parent_id = parent.id;
        let slow_id = slow_identity(parent_id, &mut ids);
        let slow_ref = split.slow_ref;
        let mut imported_refs = Vec::with_capacity_in(v.refs.len(), alloc);
        for (j, &rec) in v.refs.iter().enumerate() {
            if rec.kind != RefKind::Data as u32 {
                let caller_ref = RefId(j as u32);
                imported_refs.push(ImportedRef {
                    caller_ref, source_body: parent_id, source_ref: caller_ref, rec,
                });
            }
        }
        let summary = FnSummary::try_compute(split.slow.view(), &alloc)?;
        let fast_summary = FnSummary::try_compute(split.fast.view(), &alloc)?;
        let slow = OptimizedBody {
            id: slow_id,
            func: split.slow,
            prev_summary: summary,
            summary,
            read: parent.read.as_slice().to_vec_in(alloc),
            imported_refs,
            summary_changed: false,
        };
        let rec = *split.fast.refs.get(slow_ref.index()).ok_or(SimplifyError::Refused {
            inst: 0, what: "a fast path missing its outlined function reference",
        })?;
        parent.func = split.fast;
        parent.imported_refs.push(ImportedRef {
            caller_ref: slow_ref, source_body: slow_id, source_ref: ImportedRef::DIRECT_BODY_REF,
            rec,
        });
        parent.summary = fast_summary;
        parent.summary_changed = parent.summary.summary_hash != parent.prev_summary.summary_hash;
        bodies.push(slow);
        splits.push(FastpathSplitRecord { parent_id, slow_id, slow_ref });
        stats.splits += 1;
        stats.targets += split.stats.targets;
        stats.shared_insts += split.stats.shared_insts;
        stats.kept_insts += split.stats.kept_insts;
        stats.cold_targets += split.stats.cold_targets;
    }
    Ok(FastpathModuleResult { splits, stats })
}

#[cfg(test)]
mod tests {
    use core::alloc::Allocator;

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
            let offset = b.iconst(Ty::I64, i as u128);
            let result = b.binary(Op::Add, Flags::NONE, z, offset);
            b.ret(&[result]);
        }
        b.finish_checked().unwrap()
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
        b.finish_checked().unwrap()
    }

    fn check_tags<const N: usize>(dispatch: Op, cost_budget: usize) {
        let alloc = blaze_own::testing::heap().alloc();
        let input = tagged::<N, _>(alloc);
        let opts = FastpathOpts { cost_budget, ..FastpathOpts::default() };
        let split = split_leaf_fastpath(input.view(), 1, opts, alloc).unwrap().unwrap();
        let fast = verify(split.fast.view()).unwrap().view();
        let slow = verify(split.slow.view()).unwrap().view();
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
        for tag in 0..=N as u128 {
            let args = [Val::Int(tag)];
            let before = eval::run_calls_in(input.view(), ROOT, &args, 1000, &bank, alloc).unwrap();
            let hit = tag == N as u128;
            let after = eval::run_calls_in(if hit { fast } else { expanded.view() }, ROOT, &args, 1000, &bank, alloc).unwrap();
            let expected = if hit { tag + 10 } else { 3 * tag + 30 };
            assert!(matches!(&before, Outcome::Returned(v) if v[..] == [Val::Int(expected)]));
            assert_eq!(before, after, "tag {tag}");
        }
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
        f.extra[f.data[ret] as usize + 1] = 0; // Return the unchanged tag.
        verify(f.view()).unwrap();
        let opts = FastpathOpts::default();
        assert!(split_leaf_fastpath(f.view(), 1, opts, alloc).unwrap().is_none());
        let off = FastpathOpts { target_shrink_wrap: false, ..opts };
        assert!(split_leaf_fastpath(f.view(), 1, off, alloc).unwrap().is_some());
        f.block_kinds[2] = BlockKind::Cold as u8;
        assert!(split_leaf_fastpath(f.view(), 1, opts, alloc).unwrap().is_some());
    }

    #[test]
    fn selector_distinguishes_all_entries_within_budget() {
        check_tags::<2>(Op::Br, 8);
        let alloc = blaze_own::testing::heap().alloc();
        let three = tagged::<3, _>(alloc);
        assert!(split_leaf_fastpath(three.view(), 1, FastpathOpts::default(), alloc).unwrap().is_none());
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
        let original = b.finish_checked().unwrap();
        let opts = FastpathOpts::default();
        assert!(split_leaf_fastpath(original.view(), 1, opts, alloc).unwrap().is_none());
        let opts = FastpathOpts { shared_budget: 5, ..opts };
        let split = split_leaf_fastpath(original.view(), 1, opts, alloc).unwrap().unwrap();
        assert_eq!(split.stats.shared_insts, 5);
        let double = doubling(alloc);
        let bank = Bank { slow_ref: split.slow_ref, slow: split.slow.view(), double: double.view() };
        let fast = for_eval(split.fast.view(), alloc);
        for x in [1, 3, 8] {
            let args = [Val::Int(x)];
            let before = eval::run_calls_in(original.view(), ROOT, &args, 1000, &bank, alloc).unwrap();
            let after = eval::run_calls_in(fast.view(), ROOT, &args, 1000, &bank, alloc).unwrap();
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
            let f = b.finish_checked().unwrap();
            for (opts, cap) in [
                (FastpathOpts::aarch64(), 8),
                (FastpathOpts::x86_64_sysv(), 6),
                (FastpathOpts::win64(), 4),
            ] {
                let split = split_leaf_fastpath(f.view(), 1, opts, alloc).unwrap();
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
        let f = b.finish_checked().unwrap();
        let split = split_leaf_fastpath(f.view(), 1, FastpathOpts::default(), alloc).unwrap().unwrap();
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
            let f = b.finish_checked().unwrap();
            assert!(split_leaf_fastpath(f.view(), 1, FastpathOpts::default(), alloc).unwrap().is_none());
        }
    }
}
