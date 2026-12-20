//! The one forward pass of [`crate::emit`]: blocks in layout order, each instruction lowered
//! as it comes, branch and PC-relative fields patched once everything is placed from the list
//! of patches the pass kept (no second walk of the input).

use core::alloc::Allocator;
use blaze_own::{Int, LinearGuard, blaze_int::{Cast, idx}, cap};

use blaze_lir::{
    Block, Flags, IntCond, Op, Scalar, Ty, Value, View,
    func::{Conv, DataId, Ext, NONE, ParamKind, ParamRec, RefId, RefKind, Sig, SigId, SigRec, SlotId},
    op::{Operands, Target},
};

use crate::{
    Code, EmitError, Fixup, Isa, PositionFix, Reloc, RelocTo, Via,
    enc::{self, Cond, FP, Field, LR, Reg, SP, Size, X8, X9, X10, X11, X16, ZR},
    scalar::{align_u32, align_u64},
};

/// `asm!` blocks: operands placed in registers around the template's words (asm.rs).
mod asm;
/// Atomics and fences; its ordering map ([`atomic::sides`]) is the Fast tier's too.
pub(crate) mod atomic;
mod bulk;
mod float;
mod float_width;
pub(crate) mod frame;
mod int;
pub(crate) mod probe;
/// Branches and PC-relative references past a short field's reach: islands and long forms.
mod reach;
mod runtime;
pub(crate) mod sites;
pub(crate) mod stack;
mod target;
/// The indexed thread-local access; its offsets are the Fast tier's template's too.
pub(crate) mod tls_index;
pub(crate) mod unwind;
pub(crate) mod variadic;
mod wide;

pub(super) use crate::scratch_vec;
pub(crate) use float_width::FloatWidth;
pub(crate) use reach::Reach;
#[cfg(test)]
pub(crate) use atomic::WIDE_OFF;

// The exhaustive router narrows each operation before handing it to a lowering helper.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FloatOp {
    Fconst,
    FconstWide,
    Fneg,
    Fcmp,
    Fpext,
    Fptrunc,
    FptoUi,
    FptoSi,
    UitoFp,
    SitoFp,
    Bitcast,
    Load,
    Store,
    Frem,
    Math(FloatMathOp),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FloatMathOp {
    Fabs,
    Sqrt,
    Nearest,
    Ceil,
    Floor,
    Ftrunc,
    Fround,
    Fmul,
    Fdiv,
    Fadd,
    Fsub,
    Fmaximum,
    Fminimum,
    FmaxNum,
    FminNum,
    Fma,
    Fmuladd,
    Fcopysign,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum WideOp {
    Load,
    Iconst,
    IconstWide,
    Neg,
    Not,
    Zext,
    Sext,
    Freeze,
    Select,
    Store,
    Trunc,
    Icmp,
    Alu(WideAlu),
    Shift(WideShift),
    Sat(WideSat),
    Div(Div128Op),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum WideAlu { Add, Sub, Mul, And, Or, Xor }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum WideShift { Shl, Lshr, Ashr }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum WideSat { Uadd, Usub, Sadd, Ssub }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Div128Op { Udiv, Sdiv, Urem, Srem }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum IntBinary { Rotl, Rotr, Umulhi, Smulhi, UaddSat, SaddSat, UsubSat, SsubSat, MinMax(Cond) }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OverflowOp { Uadd, Sadd, Usub, Ssub, Umul, Smul }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BitOp { Clz, Ctz, Popcnt, Bswap, Bitrev }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AtomicOp { Load, Store, Rmw, Cmpxchg, Fence }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BulkOp { Memcpy, Memmove, Memset }

/// `brk` immediates of the traps the pass makes itself; a LIR `trap`'s code is its own `brk`
/// immediate, so codes from here up are refused. Their one home is blaze-code trap.rs, which
/// says what each means when a run stops on it.
pub(crate) const BRK_DIV_ZERO: u32 = blaze_code::trap::DIV_ZERO;
pub(crate) const BRK_DIV_OVERFLOW: u32 = blaze_code::trap::DIV_OVERFLOW;
pub(crate) const BRK_UNREACHABLE: u32 = blaze_code::trap::UNREACHABLE;

/// The frame's bound: every `sp` offset is reached by at most two `add`s of 12 bits.
pub(crate) const FRAME_LIMIT: u64 = 1 << 24;

/// The register a memory access past its immediate's reach is addressed through: a frame
/// cell or slot past `sp + 32 KiB` (the 2048th value's cell on), and `mem`'s far offsets.
/// `x16` (IP0), because no value an instruction computes is ever held in it: it is written
/// only by such an address, a callee's address loaded right before its `blr`, and a landing
/// block's `sp` restore, each consumed at once. So a far access clobbers no operand, result
/// or flag the instruction is still holding.
///
/// Before 2026-11-21 it was `x12`, which instructions also hold values in: an overflow
/// operation keeps its flag in `x12` across its result's store (pass/int.rs `overflow`), so
/// past the 2048th value every checked `+`, `-` and `*` stored an address as its flag and
/// panicked with "attempt to add with overflow" (61 of tempo's tests); a `cmpxchg` stored
/// the address over its old value (pass/atomic.rs). Pinned by `int_tests::far_cells_*`.
pub(crate) const FAR: Reg = X16;
/// The most alignment a stack slot may ask: a page.
const MOST_SLOT_ALIGN: u8 = 12;

/// The most alignment a data row may ask, as log2: a 4 KiB page, the most a code record's part
/// may ask of its placement (blaze-code record.rs `MOST_PART_ALIGN`). A row is placed at a
/// multiple of its alignment from its part's first byte, and the part asks the most of its
/// rows' alignments of placement: [`crate::Code::align`] in the literal-word form, the
/// record's `code_align` and `relro_align` in the record form (pass/sites.rs, and the Fast
/// tier's compose/emit.rs `place_rows`).
pub(crate) const MOST_DATA_ALIGN: u32 = Cast::<u8, u32>::widen(blaze_code::record::MOST_PART_ALIGN);
/// The refusal of a row aligned past [`MOST_DATA_ALIGN`].
pub(crate) const DATA_ALIGN_PAST: &str = "data aligned past a 4 KiB page (the most a code record's part asks of its placement)";

/// What a patched field reaches.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Label {
    Block(u32),
    /// The literal word of `out.fixups[i]`.
    Literal(u32),
    /// The data row placed `i`th.
    Data(u32),
    /// The literal word placement fills for `words[i]`.
    Word(u32),
    /// Byte `at` of the code, already placed: a veneer or a literal word's copy in an island
    /// (pass/reach.rs) a short field was pointed at.
    At(u32),
}

#[derive(Clone, Copy, Debug)]
struct Patch {
    at: u32,
    field: Field,
    to: Label,
}

/// How a C-variadic function's `va_start` initializes its `VaList` (pass/target.rs).
#[derive(Clone, Copy)]
pub(super) enum VaStart {
    /// Apple and Windows ARM64: `blaze.va_start() -> ptr` returns `fp + stack_off`.
    Ptr { stack_off: u32 },
    /// Linux AAPCS64 (`Os::Linux`): `blaze.va_start_aapcs64(dst: ptr)` populates the 32-byte
    /// `VaListInner` `{ stack, gr_top, vr_top, gr_offs, vr_offs }` from the prologue's 192-byte
    /// register save area at `sp + save_at`.
    Aapcs64 { stack_off: u32, save_at: u32, gr_offs: i32, vr_offs: i32 },
}

/// Digital search tree over (place, kind). Each descent consumes one bit of
/// the key, so even adversarial sparse places take at most 36 branches. Node
/// zero is the root and never a child. Each node reserves an eight-byte word
/// in code addressed by u32 byte offsets, so child indices fit in u32.
struct PoolNode {
    key: u64,
    index: u32,
    children: [u32; 2],
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::size_of::<PoolNode>() == 24);

/// Tag zero is reserved for function fixups, a different pool from relocations.
fn word_key(to: RelocTo) -> u64 {
    let (tag, place) = match to {
        RelocTo::Static(p) => (1u64, p),
        RelocTo::Vtable(p) => (2, p),
        RelocTo::Code(p) => (3, p),
        RelocTo::Func(p) => (4, p),
        RelocTo::SlotStub(p) => (5, p),
        RelocTo::Routine(r) => (6, match r {
            crate::Routine::Memcpy => 0,
            crate::Routine::Memmove => 1,
            crate::Routine::Memset => 2,
            crate::Routine::Memcmp => 3,
            crate::Routine::Fmod => 4,
            crate::Routine::Fmodf => 5,
            crate::Routine::Udivti3 => 6,
            crate::Routine::Umodti3 => 7,
            crate::Routine::Divti3 => 8,
            crate::Routine::Modti3 => 9,
            crate::Routine::Floattidf => 10,
            crate::Routine::Floatuntidf => 11,
            crate::Routine::Floattisf => 12,
            crate::Routine::Floatuntisf => 13,
            crate::Routine::Fixdfti => 14,
            crate::Routine::Fixunsdfti => 15,
            crate::Routine::Fixsfti => 16,
            crate::Routine::Fixunssfti => 17,
            crate::Routine::UnwindResume => 18,
        }),
        RelocTo::TlsDesc => (7, 0),
        RelocTo::TlsGetter => (8, 0),
        RelocTo::TlsIndex(p) => (9, p),
    };
    (tag << 32) | u64::from(place)
}

struct Pass<'a, 'c, A: Allocator> {
    view: View<'a>,
    deferred: core::cell::Cell<Option<EmitError>>,
    scratch: blaze_own::Alloc<'c>,
    via: &'a [Via],
    isa: Isa,
    /// The most bytes a bulk operation of a constant length is inline.
    inline_most: u64,
    out: &'c mut Code<A>,
    /// The literal words placement fills, other than the fixups': each once, in order.
    words: cap::Vec<RelocTo>,
    /// The `add`s that make an address in the stretch of the frame where a call's `byval`
    /// copies go, placed after the staging words once their count is known: (the first of
    /// the two words, its register, the offset in the stretch).
    byval_fixes: cap::Vec<(u32, Reg, u32)>,
    /// The most bytes one call's `byval` copies took.
    byval_most: u32,
    /// The function's own convention and returns, including at tail calls.
    sig: Sig<'a>,
    entry_carry: bool,
    patches: cap::Vec<Patch>,
    /// Per block, its first byte (`NONE` until placed).
    block_at: cap::Vec<u32>,
    pool: cap::Vec<PoolNode>,
    /// One bit per cell word, cleared only at destinations of the current edge.
    edge_writes: cap::Vec<u64>,
    /// Per data row, its index among `placed` (`NONE` until asked).
    data_index: cap::Vec<u32>,
    /// The data rows `data_addr` reaches, in the order they are placed.
    placed: cap::Vec<u32>,
    /// Per value, the offset from `sp` of its cell (`NONE` for `Ty::NONE` instructions).
    cell_at: &'c [u32],
    /// Total bytes occupied by all cells (past the last cell's end).
    cells_end: u64,
    /// Per stack slot, its offset from `sp`.
    slot_at: &'c [u32],
    /// Per value, the offset from `sp` of the third word of a wide pair (lib.rs, "Pairs": an
    /// `i128` and a narrow integer, 24 bytes, past its 16-byte cell); `NONE` for any other.
    wide_pair_at: &'c [u32],
    /// Where the staging words of a block's arguments start, from `sp`.
    staging_at: u32,
    /// The most staging words an edge took.
    staging: u32,
    /// The record form's rows (pass/sites.rs): `Some` makes every outside reference an
    /// import site and places no address word; `None` is the literal-word form.
    record: Option<&'c mut sites::Form<A>>,
    /// The most alignment a slot asks (at least 16): the prologue rounds `sp` down to it.
    most_align: u64,
    /// Where each landing block's `sp` restore starts (pass/stack.rs), patched with the frame.
    sp_fixes: cap::Vec<u32>,
    /// Per block, its sole empty-arg `Op::Switch` default terminator (`NONE` otherwise).
    sole_switch_default: &'c [u32],
    /// The block being lowered.
    block: Block,
    /// The short fields still to be placed in reach, and the islands' rows (pass/reach.rs).
    far: reach::Far<'c>,
    /// For a C-variadic fn definition, how `blaze.va_start` / `blaze.va_start_aapcs64`
    /// initializes the trailing `VaList` (pass/target.rs). `None` for non-variadic functions.
    va_start: Option<VaStart>,
    /// Offset from FP to entry SP, including the saved FP/LR and any Windows register homes.
    entry_sp: u32,
    /// Exact byte length of this function's incoming stacked parameter area,
    /// computed from the prologue's `Nsaa` walk. A `tail_call` with stacked arguments reuses
    /// this caller-allocated area in place whenever `callee_nsaa.end() <= incoming_stack_bytes`.
    incoming_stack_bytes: u32,
}

const TBI_ADDR_MASK: u64 = 0x00ff_ffff_ffff_ffff;

fn integer_constant(view: View<'_>, value: Value) -> Option<u64> {
    let ty = view.ty(value);
    if !ty.is_int() || ty.bits(64) > 64 {
        return None;
    }
    let mut o = view.operands(value.index());
    let op = view.op(value.index());
    if op == Op::Iconst {
        Some(i64::from(o.imm().cast_signed()).cast_unsigned())
    } else if op == Op::IconstWide {
        let words = o.constant();
        Some(u64::from(*words.first()?) | (u64::from(*words.get(1).unwrap_or(&0)) << 32))
    } else {
        None
    }
}

/// Rewrites only the address edge of an AArch64 load or store. Arithmetic at bit 56 and
/// above cannot affect the low 56 address bits, even when adding a signed displacement.
fn tbi_mem_operand(view: View<'_>, inst: usize) -> Option<(Value, Value, i32)> {
    let mut o = view.operands(inst);
    let op = view.op(inst);
    if op == Op::Store {
        o.value();
    } else if op != Op::Load {
        return None;
    }
    let ptr = o.value();
    let mut off = o.offset();
    let mut base = ptr;
    if view.op(base.index()) == Op::PtrAdd {
        let mut add = view.operands(base.index());
        base = add.value();
        let by = add.value();
        let shift = 64u32.checked_sub(view.ty(by).bits(64))?;
        let delta = (integer_constant(view, by)? << shift).cast_signed() >> shift;
        let Ok(combined) = i32::try_from(i64::from(off).checked_add(delta)?) else { return None };
        off = combined;
    }
    if view.op(base.index()) != Op::FromExposed {
        return None;
    }
    let masked = view.operands(base.index()).value();
    if view.ty(masked) != Ty::I64 || view.op(masked.index()) != Op::And {
        return None;
    }
    let mut and = view.operands(masked.index());
    let (a, b) = (and.value(), and.value());
    let mut raw = if integer_constant(view, b) == Some(TBI_ADDR_MASK) {
        a
    } else if integer_constant(view, a) == Some(TBI_ADDR_MASK) {
        b
    } else {
        return None;
    };
    if view.op(raw.index()) == Op::PtrAddr {
        raw = view.operands(raw.index()).value();
    }
    Some((ptr, raw, off))
}

/// Instruction-selection view for AArch64. Address operands may be raw 64-bit words. Result
/// indices, value types, and every non-address use retain their LIR meaning. All three native
/// selectors consume these same operand columns so their liveness analysis sees the raw base.
/// This view is internal to machine lowering and is never published as verified LIR.
pub(crate) struct A64MemOperands<'a> {
    ops: cap::Vec<u8>,
    data: cap::Vec<u32>,
    extra: cap::Vec<u32>,
    alloc: blaze_own::Alloc<'a>,
}

impl Drop for A64MemOperands<'_> {
    fn drop(&mut self) {
        with alloc = self.alloc {
            self.ops.clear_and_free();
            self.data.clear_and_free();
            self.extra.clear_and_free();
        }
    }
}

impl<'a> A64MemOperands<'a> {
    pub(crate) fn new(view: View<'_>, kept_values: &[u32], alloc: blaze_own::Alloc<'a>) -> Option<Self> {
        let mut matches = (0..view.len()).filter_map(|inst| {
            tbi_mem_operand(view, inst).map(|operand| (inst, operand))
        });
        let first = matches.next()?;
        let mut rewrites = Self {
            ops: cap::Vec::new(),
            data: cap::Vec::new(),
            extra: cap::Vec::new(),
            alloc,
        };
        with alloc = alloc {
            rewrites.ops.extend_from_slice(view.ops);
            rewrites.data.extend_from_slice(view.data);
            rewrites.extra.extend_from_slice(view.extra);
        }
        let mut uses = with alloc = alloc { scratch_vec(cap::Vec::from_elem(0usize, view.len())) };
        for inst in 0..view.len() {
            let mut counted = Some(());
            view.try_each_value(inst, |v| {
                counted = counted.and_then(|()| {
                    *uses.as_mut_slice().get_mut(idx(v))? += 1;
                    Some(())
                });
            })?;
            counted?;
        }
        for &v in kept_values {
            if let Some(uses) = uses.as_mut_slice().get_mut(idx(v)) {
                *uses += 1;
            }
        }
        let mut pending = with alloc = alloc { scratch_vec(cap::Vec::new()) };
        for (inst, (old, raw, off)) in core::iter::once(first).chain(matches) {
            let Ok(start) = u32::try_from(rewrites.extra.len()) else { break };
            *rewrites.data.get_mut(inst)? = start;
            with alloc = alloc {
                if view.op(inst) == Op::Store {
                    rewrites.extra.push(view.operands(inst).value().0);
                }
                rewrites.extra.push(raw.0);
                rewrites.extra.push(off.cast_unsigned());
            }
            *uses.as_mut_slice().get_mut(raw.index())? += 1;
            // A long chain of dead pointer arithmetic must not recurse on the host stack.
            with alloc = alloc { pending.0.push(old); }
            while let Some(value) = (with alloc = alloc { pending.0.pop() }) {
                let index = value.index();
                let count = uses.as_mut_slice().get_mut(index)?;
                *count = count.checked_sub(1)?;
                if *count == 0 && matches!(
                    view.op(index),
                    Op::PtrAdd | Op::FromExposed | Op::And | Op::PtrAddr | Op::Iconst | Op::IconstWide
                ) {
                    *rewrites.ops.get_mut(index)? = Op::Uninit.to_byte();
                    view.try_each_value(index, |v| {
                        with alloc = alloc { pending.0.push(Value(v)); }
                    })?;
                }
            }
        }
        Some(rewrites)
    }

    pub(crate) fn view<'v>(&'v self, view: View<'v>) -> View<'v> {
        View { ops: &self.ops, data: &self.data, extra: &self.extra, ..view }
    }
}

impl<A: Allocator> Pass<'_, '_, A> {
    #[blaze::consumes]
    fn free(self) {
        with alloc = self.scratch {
            self.words.free();
            self.byval_fixes.free();
            self.patches.free();
            self.block_at.free();
            self.pool.free();
            self.edge_writes.free();
            self.data_index.free();
            self.placed.free();
            self.sp_fixes.free();
        }
        self.far.free();
    }
}

/// Runs the pass (see [`crate::emit`]).
pub(crate) fn run<A: Allocator>(
    view: View<'_>,
    via: &[Via],
    isa: Isa,
    inline_most: u64,
    out: &mut Code<A>,
    record: Option<&mut sites::Form<A>>,
    reach: Reach,
    scratch: blaze_own::Alloc<'_>,
) -> Result<(), EmitError> {
    crate::record::check_arch(isa.arch)?;
    if view.head.ptr_bits != 64 {
        return Err(EmitError::Signature { why: "a target whose pointers are not 64 bits" });
    }
    if isa.os == crate::Os::Windows && isa.arch != crate::Arch::Arm64 {
        return Err(EmitError::Signature { why: "Windows on a non-ARM64 target" });
    }
    let Some(&sig_rec) = view.sigs.get(idx(view.head.sig)) else {
        return Err(EmitError::Signature { why: "no signature row" });
    };
    let sig = view.sig(SigId(view.head.sig));
    let is_naked = (view.head.attrs & blaze_lir::func::FnAttrs::NAKED) != 0;
    let is_variadic = sig_rec.bits & SigRec::VARIADIC != 0;
    let windows_variadic = isa.os == crate::Os::Windows && is_variadic;
    if is_naked && windows_variadic {
        return Err(EmitError::Signature { why: "a naked Windows ARM64 variadic definition" });
    }
    let entry_carry = if is_naked {
        false
    } else {
        let carry = check_sig(view, isa, sig)
            .map_err(|why| EmitError::Signature { why })?;
        if let Err(why) = check_return_widths(sig.rets) {
            // A non-returning body has no instruction to blame for its signature.
            for inst in 0..view.len() {
                let op = view.op(inst);
                if matches!(op, Op::Return | Op::TailCall | Op::TailCallIndirect) {
                    return Err(unsupported(inst, op, why));
                }
            }
            return Err(EmitError::Signature { why });
        }
        carry
    };

    let original = view;
    let addresses = if isa.arch == crate::Arch::Arm64 && !is_naked {
        A64MemOperands::new(view, &[], scratch)
    } else {
        None
    };
    let view = addresses.as_ref().map_or(view, |a| a.view(view));

    // The frame: lifetime-colored value cells (8/16/32 bytes by size class; 0 bytes for `Ty::NONE`),
    // then lifetime-colored LIR stack slots at their alignment, optional 192-byte AAPCS64
    // variadic register save area (`x0..x7` + `q0..q7`), then the staging words; `sp` aligned to
    // the most any slot asks (pass/frame.rs).
    let cells = frame::layout_cells(view, scratch)?;
    let slots = frame::pack_slots(view, cells.end, FRAME_LIMIT, scratch)?;
    let frame_error = EmitError::TooLarge { what: "the frame (16 MiB)" };
    let va_save_at = if !is_naked && is_variadic && isa.os == crate::Os::Linux {
        Some(align_u64(slots.end, 16).ok_or(frame_error)?)
    } else {
        None
    };
    let after_va = match va_save_at {
        Some(at) => at.checked_add(192).ok_or(frame_error)?,
        None => slots.end,
    };
    let staging_at = align_u64(after_va, 8).ok_or(frame_error)?;
    if staging_at >= FRAME_LIMIT {
        return Err(frame_error);
    }
    let staging_at = staging_at.truncate_to::<u32>();
    let most_align = slots.most_align;
    let sole_switch_default = frame::sole_switch_defaults(view, scratch);

    let mut guarded_pass = LinearGuard::new(Pass {
        view,
        deferred: core::cell::Cell::new(None),
        scratch,
        via,
        isa,
        inline_most,
        out,
        words: cap::Vec::new(),
        byval_fixes: cap::Vec::new(),
        byval_most: 0,
        sig,
        entry_carry,
        patches: cap::Vec::new(),
        block_at: cap::Vec::new(),
        pool: cap::Vec::new(),
        edge_writes: cap::Vec::new(),
        data_index: cap::Vec::new(),
        cell_at: cells.cell_at.as_slice(),
        cells_end: cells.end,
        placed: cap::Vec::new(),
        slot_at: slots.slot_at.as_slice(),
        wide_pair_at: cells.wide_pair_at.as_slice(),
        staging_at,
        staging: 0,
        record,
        most_align,
        sp_fixes: cap::Vec::new(),
        sole_switch_default: sole_switch_default.as_slice(),
        block: Block(0),
        far: reach::Far::new(reach, view, scratch),
        va_start: None,
        entry_sp: if windows_variadic { 16 + 64 } else { 16 },
        incoming_stack_bytes: 0,
    }, Pass::free);
    let pass = &mut *guarded_pass;
    with alloc = scratch {
        pass.block_at.resize(view.blocks(), NONE);
        pass.data_index.resize(view.datas.len(), NONE);
    }

    if is_naked {
        // A `#[unsafe(naked)]` function emits ONLY its `naked_asm!` instructions from the entry
        // block: no prologue, no parameter stores, no epilogue, no unwind frame, no trailing `brk`
        // for the `noreturn` LIR terminator, and no unreachable post-`noreturn` dead blocks
        // (`dead_block()` in `blaze-build` may place a dummy `uninit` coercion value there).
        pass.reach_point()?;
        *pass.block_at.first_mut().ok_or(EmitError::Signature { why: "a naked function without an entry block" })? = pass.here();
        pass.block = Block(0);
        let range = view.block(Block(0));
        for inst in view.params(Block(0)).end..range.end {
            let op = view.op(inst);
            if op == Op::Unreachable {
                break;
            }
            if op != Op::Asm {
                return Err(unsupported(
                    inst,
                    op,
                    "an instruction other than `naked_asm!` in a `#[unsafe(naked)]` function",
                ));
            }
            pass.reach_point()?;
            pass.asm(inst, op)?;
        }
        return pass.finish(None, most_align);
    }

    // The prologue; the frame's size is patched in at the end, when the staging is known.
    let entry_sp = pass.entry_sp;
    pass.put(enc::stp_pre(FP, LR, SP, -(entry_sp as i32)));
    pass.put(enc::add_imm(FP, SP, 0, false));
    if windows_variadic {
        // Microsoft's ARM64 ABI, "Addendum: Variadic functions": the first 64 bytes
        // of the argument sequence arrive in x0..x7. Save them immediately below the
        // caller's SP so a single va_list pointer also reaches the stacked arguments.
        pass.put(enc::stp_off(0, 1, FP, 16));
        pass.put(enc::stp_off(2, 3, FP, 32));
        pass.put(enc::stp_off(4, 5, FP, 48));
        pass.put(enc::stp_off(6, 7, FP, 64));
    }
    let frame_at = pass.here();
    pass.put(enc::sub_imm(SP, SP, 0, true));
    pass.put(enc::sub_imm(SP, SP, 0, false));
    if most_align > 16 {
        let log2 = most_align.trailing_zeros();
        pass.put(enc::add_imm(X16, SP, 0, false));
        pass.put(enc::lsr_imm(X16, X16, log2));
        pass.put(enc::lsl_imm(X16, X16, log2));
        pass.put(enc::add_imm(SP, X16, 0, false));
    }
    // Linux AAPCS64 C-variadic definition: save incoming `x0..x7` (64 B) and `q0..q7` (128 B)
    // before the parameter loop so `blaze.va_start_aapcs64` can point `gr_top`/`vr_top` at them.
    if let Some(save_at) = va_save_at {
        let off = save_at.truncate_to::<u32>();
        let (hi, lo) = (off >> 12, off & 0xfff);
        match hi {
            0 => pass.put(enc::add_imm(X10, SP, lo, false)),
            _ => {
                pass.put(enc::add_imm(X10, SP, hi, true));
                if lo != 0 {
                    pass.put(enc::add_imm(X10, X10, lo, false));
                }
            }
        }
        pass.put(enc::stp_off(0, 1, X10, 0));
        pass.put(enc::stp_off(2, 3, X10, 16));
        pass.put(enc::stp_off(4, 5, X10, 32));
        pass.put(enc::stp_off(6, 7, X10, 48));
        pass.put(enc::stp_q_off(0, 1, X10, 4));
        pass.put(enc::stp_q_off(2, 3, X10, 6));
        pass.put(enc::stp_q_off(4, 5, X10, 8));
        pass.put(enc::stp_q_off(6, 7, X10, 10));
    }
    // The parameters arrive in x0..x7, their bits above the width unspecified; an `sret`
    // pointer in x8, a `byval` one as the next integer parameter.
    // The caller's stacked area starts at `fp + entry_sp` (pass/stack.rs).
    let mut regs = Regs::parameters(isa.os, is_variadic);
    let mut nsaa = stack::Nsaa::new(isa.os);
    for (inst, param) in view.params(Block(0)).zip(sig.params) {
        let ty = view.ty(inst_value(inst)?);
        let reg = match ParamKind::from_byte(param.kind) == Some(ParamKind::Sret) {
            true => X8,
            false => match regs.next(ty) {
                Some(Loc::X(r)) => r,
                Some(Loc::Pair(r)) => {
                    pass.st2(r, r + 1, inst);
                    continue;
                }
                Some(Loc::V(v, w)) => {
                    pass.v_in(v, inst, w);
                    continue;
                }
                None => {
                    let slot = nsaa.place(ty).ok_or(EmitError::Signature { why: "a stacked entry parameter that is not a scalar" })?;
                    pass.stacked_in(inst, ty, slot)?;
                    continue;
                }
            },
        };
        let width = pass.cell_bits(ty).ok_or(EmitError::Signature {
            why: "an entry parameter that is not an integer, a pointer, an `f32`, an `f64` or an `i128`",
        })?;
        match width < 64 {
            true => {
                pass.put(enc::zext(X9, reg, width));
                pass.st(X9, inst);
            }
            false => pass.st(reg, inst),
        }
    }
    pass.incoming_stack_bytes = nsaa.end();
    if is_variadic {
        let stack_off = 16 + variadic::slots_base(nsaa.end());
        pass.va_start = Some(match va_save_at {
            Some(save_at) => {
                let ngrn = regs.x.min(8).cast_signed();
                let nsrn = regs.v.min(8).cast_signed();
                VaStart::Aapcs64 {
                    stack_off,
                    save_at: save_at.truncate_to::<u32>(),
                    gr_offs: -((8 - ngrn) * 8),
                    vr_offs: -((8 - nsrn) * 16),
                }
            }
            None if windows_variadic => VaStart::Ptr { stack_off: stack_off + 8 * regs.x.min(8) },
            None => VaStart::Ptr { stack_off },
        });
    }

    pass.unwind_begin()?;
    for block in 0..view.blocks() {
        // A safe point before each block and each instruction: an island goes here when a
        // short field's reach would lapse before the next one (pass/reach.rs).
        pass.reach_point()?;
        let bounds = EmitError::TooLarge { what: "a block outside the function" };
        *pass.block_at.get_mut(block).ok_or(bounds)? = pass.here();
        let Ok(id) = u32::try_from(block) else { return Err(bounds) };
        let block_id = Block(id);
        pass.block = block_id;
        pass.block_entry();
        let next = if block + 1 < view.blocks() { Some(id.checked_add(1).ok_or(bounds)?) } else { None };
        let range = view.block(block_id);
        for inst in view.params(block_id).end..range.end {
            if view.ops.get(inst).ok_or(bounds)? != original.ops.get(inst).ok_or(bounds)? {
                continue;
            }
            pass.reach_point()?;
            pass.lower(inst, next)?;
        }
    }
    pass.unwind_end()?;

    pass.finish(Some(frame_at), most_align)
}

fn check_return_widths(rets: &[ParamRec]) -> Result<(), &'static str> {
    // After check_sig, None denotes an integer or pointer. A float aggregate
    // must occupy only the V registers and have a single element width.
    let mut widths = rets.iter().map(|ret| FloatWidth::of(Ty(ret.ty)));
    if let Some(first) = widths.next() {
        for width in widths {
            if width.is_some() != first.is_some() {
                return Err("an integer return mixed with a non-integer return");
            }
            if width != first {
                return Err("a floating-point return with mixed widths");
            }
        }
    }
    Ok(())
}

/// Return whether this signature uses carry after checking the entire ABI.
fn check_sig(view: View<'_>, isa: Isa, sig: Sig<'_>) -> Result<bool, &'static str> {
    let carry = sig.is_blaze_result();
    if Conv::from_byte(sig.conv) != Some(Conv::C) && !carry {
        return Err("expected the target's C convention or a scalar BlazeResult signature");
    }
    let params = sig.params;
    let rets = sig.register_returns(carry);
    let variadic = sig.bits & SigRec::VARIADIC != 0;
    if isa.os == crate::Os::Windows && variadic && params.iter().any(|p| {
        ParamKind::from_byte(p.kind) == Some(ParamKind::Byval) || matches!(Ty(p.ty), Ty::F16 | Ty::F128)
    }) {
        return Err("a Windows ARM64 variadic signature with byval, f16 or f128 parameters");
    }
    let srets = params.iter().filter(|it| ParamKind::from_byte(it.kind) == Some(ParamKind::Sret)).count();
    if srets > 1 {
        return Err("more than one `sret` parameter");
    }
    // Past the registers, the stacked area (pass/stack.rs), bounded by one `sub sp` pair.
    let mut regs = Regs::parameters(isa.os, variadic);
    let mut nsaa = stack::Nsaa::new(isa.os);
    for param in params.iter().filter(|it| ParamKind::from_byte(it.kind) != Some(ParamKind::Sret)) {
        if regs.next(Ty(param.ty)).is_none() && nsaa.place(Ty(param.ty)).is_none() {
            return Err("a stacked parameter that is not a scalar");
        }
    }
    if nsaa.end() >= stack::MOST_AREA {
        return Err("stacked parameters past 1 MiB");
    }
    let mut regs = Regs::new(isa.os);
    for ret in rets {
        match regs.next(Ty(ret.ty)) {
            Some(Loc::X(r)) if r < 2 => {}
            Some(Loc::Pair(0)) => {}
            Some(Loc::V(v, _)) if v < 4 => {}
            Some(Loc::X(_) | Loc::Pair(_) | Loc::V(_, _)) | None => {
                return Err("returns past `x0:x1` and `v0..v3` (a composite past 16 bytes returns through `sret`)");
            }
        }
    }
    for param in params {
        match ParamKind::from_byte(param.kind) {
            Some(ParamKind::Value) => {}
            Some(ParamKind::Sret) if Ty(param.ty) == Ty::PTR => {}
            Some(ParamKind::Byval) if Ty(param.ty) == Ty::PTR => {
                byval_of(view, param)?;
            }
            Some(ParamKind::Sret | ParamKind::Byval) => {
                return Err("an `sret` or `byval` parameter that is not a pointer");
            }
            None => return Err("an unknown parameter kind"),
        }
    }
    if rets.iter().any(|it| ParamKind::from_byte(it.kind) != Some(ParamKind::Value)) {
        return Err("a return passed other than by value");
    }
    for param in params.iter().chain(rets) {
        let ty = Ty(param.ty);
        let fits = ty.is_scalar()
            && (FloatWidth::of(ty).is_some()
                || matches!(
                    ty.elem(),
                    Scalar::I1 | Scalar::I8 | Scalar::I16 | Scalar::I32 | Scalar::I64 | Scalar::I128 | Scalar::Ptr
                ));
        if !fits {
            return Err("a parameter or return that is not an integer, a pointer or a scalar float");
        }
    }
    Ok(carry)
}

/// Where one parameter or return goes (AAPCS64 C.1..C.16): the next `x` register, an `i128`'s
/// even-numbered pair of `x` registers (C.8: "rounded up to the next even number"), or the
/// next vector register for a float of any width (C.1: `h`, `s`, `d` or `q`), with that width.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Loc {
    X(Reg),
    Pair(Reg),
    V(u32, FloatWidth),
}

/// The one source from which a call loads its branch destination.
enum Callee {
    Indirect(Value),
    Import(u32),
    Literal(u32, Via),
}

/// The next general and vector registers of one signature walk.
#[derive(Clone, Copy)]
pub(crate) struct Regs {
    x: Reg,
    v: u32,
    /// AAPCS64 C.8 rounds an `i128`'s first register up to even; Apple's variant does not
    /// (measured: num_tests.rs, the host's `extern "C" fn(u128, u64, u128)` passes the second
    /// `u128` in `x3:x4` on macOS).
    even: bool,
    /// Windows ARM64 variadic arguments, including named floats, use only x0..x7.
    integer_only: bool,
}

impl Regs {
    pub(crate) fn new(os: crate::Os) -> Regs {
        Self::parameters(os, false)
    }

    pub(crate) fn parameters(os: crate::Os, variadic: bool) -> Regs {
        Regs { x: 0, v: 0, even: os != crate::Os::MacOs, integer_only: variadic && os == crate::Os::Windows }
    }

    /// The place of the next value of `ty`, or `None` past `x7` or `v7` (the stack).
    pub(crate) fn next(&mut self, ty: Ty) -> Option<Loc> {
        if !self.integer_only && let Some(w) = FloatWidth::of(ty) {
            let v = self.v;
            self.v += 1;
            return (v < 8).then_some(Loc::V(v, w));
        }
        if ty == Ty::I128 {
            let x = if self.even { self.x + (self.x & 1) } else { self.x };
            self.x = x + 2;
            return (x + 1 < 8).then_some(Loc::Pair(x));
        }
        let x = self.x;
        self.x += 1;
        (x < 8).then_some(Loc::X(x))
    }
}

/// The most alignment a `byval` copy may ask: what `sp` has.
const MOST_BYVAL_ALIGN: u8 = 4;

/// Reserve a copy (or the entire copy area) before emitting any access to it.
fn byval_range(area: u32, size: u32, align: u8) -> Result<core::ops::Range<u32>, EmitError> {
    let too_large = EmitError::TooLarge { what: "a call's `byval` copies" };
    let alignment = 1u32.checked_shl(u32::from(align)).ok_or(too_large)?;
    let start = align_u32(area, alignment).ok_or(too_large)?;
    let end = start.checked_add(size).ok_or(too_large)?;
    if u64::from(end) >= FRAME_LIMIT {
        return Err(EmitError::TooLarge { what: "the frame (16 MiB)" });
    }
    Ok(start..end)
}

/// A `byval` parameter's pointee: its size and log2 alignment, from its facts.
fn byval_of(view: View<'_>, param: &ParamRec) -> Result<(u32, u8), &'static str> {
    let Some(facts) = view.facts(param) else { return Err("a `byval` parameter whose size is not told") };
    if facts.align > MOST_BYVAL_ALIGN {
        return Err("a `byval` parameter aligned past 16 bytes");
    }
    Ok((facts.size, facts.align))
}

fn inst_value(inst: usize) -> Result<Value, EmitError> {
    let Ok(id) = u32::try_from(inst) else {
        return Err(EmitError::TooLarge { what: "an instruction index outside the u32 range" });
    };
    Ok(Value(id))
}

const fn size_bits(size: Size) -> u32 {
    match size {
        Size::B => 0,
        Size::H => 1,
        Size::W => 2,
        Size::X => 3,
    }
}

fn unsupported(inst: usize, op: Op, why: &'static str) -> EmitError {
    match inst_value(inst) {
        Ok(Value(inst)) => EmitError::Unsupported { inst, op, why },
        Err(error) => error,
    }
}

/// The access size of an integer of `width` bits, if it is whole bytes.
fn size_of_width(width: u32) -> Option<Size> {
    match width {
        8 => Some(Size::B),
        16 => Some(Size::H),
        32 => Some(Size::W),
        64 => Some(Size::X),
        _ => None,
    }
}

pub(crate) fn cond_of(cond: IntCond) -> Cond {
    match cond {
        IntCond::Eq => Cond::Eq,
        IntCond::Ne => Cond::Ne,
        IntCond::Ult => Cond::Lo,
        IntCond::Ule => Cond::Ls,
        IntCond::Ugt => Cond::Hi,
        IntCond::Uge => Cond::Hs,
        IntCond::Slt => Cond::Lt,
        IntCond::Sle => Cond::Le,
        IntCond::Sgt => Cond::Gt,
        IntCond::Sge => Cond::Ge,
    }
}

pub(crate) const fn is_signed(cond: IntCond) -> bool {
    matches!(cond, IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge)
}

impl<A: Allocator> Pass<'_, '_, A> {
    // Leaf encoders cannot return errors. Retain the first failure and reject
    // the entire buffer before either form of the pass can publish its output.
    fn fail(&self, error: EmitError) {
        if self.deferred.get().is_none() {
            self.deferred.set(Some(error));
        }
    }

    fn offset(&self, n: usize, what: &'static str) -> u32 {
        match u32::try_from(n) {
            Ok(offset) => offset,
            Err(_) => {
                self.fail(EmitError::TooLarge { what });
                0
            }
        }
    }

    fn here(&self) -> u32 {
        self.offset(self.out.bytes.len(), "a code offset outside the u32 range")
    }

    fn put(&mut self, word: u32) {
        self.out.bytes.extend_from_slice(&word.to_le_bytes());
    }

    fn word_at(&self, at: u32) -> Result<u32, EmitError> {
        let bytes = self.out.bytes.get(idx(at)..).and_then(|tail| tail.first_chunk::<4>())
            .ok_or(EmitError::TooLarge { what: "an instruction read outside the code buffer" })?;
        Ok(u32::from_le_bytes(*bytes))
    }

    fn set(&mut self, at: u32, word: u32) -> Result<(), EmitError> {
        let bytes = self.out.bytes.get_mut(idx(at)..).and_then(|tail| tail.first_chunk_mut::<4>())
            .ok_or(EmitError::TooLarge { what: "an instruction patch outside the code buffer" })?;
        *bytes = word.to_le_bytes();
        Ok(())
    }

    /// `word`, its `field` patched to reach `to` once that is placed.
    fn put_to(&mut self, word: u32, field: Field, to: Label) {
        let index = self.offset(self.patches.len(), "an index outside the u32 range in patches");
        with alloc = self.scratch { self.patches.push(Patch { at: self.here(), field, to }); }
        // A short field whose target is not placed yet waits for its block or an island.
        self.note_pending(index, field, to);
        self.put(word);
    }

    /// Points the forward branch at `at` (an `Imm19` field) here.
    fn land(&mut self, at: u32) -> Result<(), EmitError> {
        let word = Field::Imm19
            .patch(self.word_at(at)?, i64::from(self.here()) - i64::from(at))
            .ok_or(EmitError::TooLarge { what: "a branch inside one instruction's code (1 MiB)" })?;
        self.set(at, word)?;
        Ok(())
    }

    /// The width of a value of `ty` in a cell: an integer of at most 64 bits or a pointer.
    fn width(&self, ty: Ty) -> Option<u32> {
        if !ty.is_scalar() {
            return None;
        }
        match ty.elem() {
            Scalar::I1 => Some(1),
            Scalar::I8 => Some(8),
            Scalar::I16 => Some(16),
            Scalar::I32 => Some(32),
            Scalar::I64 => Some(64),
            Scalar::Ptr => Some(self.view.head.ptr_bits),
            Scalar::None
            | Scalar::I128
            | Scalar::F16
            | Scalar::F32
            | Scalar::F64
            | Scalar::F128
            | Scalar::Tex2d
            | Scalar::Sampler
            | Scalar::Tlas => None,
        }
    }

    fn width_of(&self, inst: usize, op: Op, value: Value) -> Result<u32, EmitError> {
        self.width(self.view.ty(value)).ok_or(unsupported(
            inst,
            op,
            "a value that is not an integer or pointer of at most 64 bits (i128, a float, a vector, a compound)",
        ))
    }

    fn result_width(&self, inst: usize, op: Op) -> Result<u32, EmitError> {
        self.width_of(inst, op, inst_value(inst)?)
    }

    /// `rd = value`, in the fewest `movz`/`movn` and `movk`.
    fn mov_imm(&mut self, rd: Reg, value: u64) {
        let chunk = |hw: u32| ((value >> (16 * hw)) & 0xffff).truncate_to::<u32>();
        let ones = (0..4).filter(|&hw| chunk(hw) == 0xffff).count();
        let zeros = (0..4).filter(|&hw| chunk(hw) == 0).count();
        let (skip, inverted) = match ones > zeros {
            true => (0xffff, true),
            false => (0, false),
        };
        let mut first = true;
        for hw in 0..4 {
            let c = chunk(hw);
            if c == skip {
                continue;
            }
            let word = if !first {
                enc::movk(rd, c, hw)
            } else if inverted {
                enc::movn(rd, !c & 0xffff, hw)
            } else {
                enc::movz(rd, c, hw)
            };
            self.put(word);
            first = false;
        }
        if first {
            self.put(match inverted {
                true => enc::movn(rd, 0, 0),
                false => enc::movz(rd, 0, 0),
            });
        }
    }

    /// `rd = sp + off`, `off` below [`FRAME_LIMIT`].
    fn sp_addr(&mut self, rd: Reg, off: u32) {
        let (hi, lo) = (off >> 12, off & 0xfff);
        match hi {
            0 => self.put(enc::add_imm(rd, SP, lo, false)),
            _ => {
                self.put(enc::add_imm(rd, SP, hi, true));
                if lo != 0 {
                    self.put(enc::add_imm(rd, rd, lo, false));
                }
            }
        }
    }

    /// Loads the 8 bytes at `sp + off` (a multiple of 8); past the scaled immediate's reach
    /// through [`FAR`], so no register an instruction holds a value in is written.
    fn ld_sp(&mut self, rt: Reg, off: u32) {
        match off / 8 < 4096 {
            true => self.put(enc::ldr(Size::X, rt, SP, off / 8)),
            false => {
                self.sp_addr(FAR, off);
                self.put(enc::ldr(Size::X, rt, FAR, 0));
            }
        }
    }

    /// Stores `rt` (`xzr` for 31) to the 8 bytes at `sp + off` (a multiple of 8); past the
    /// scaled immediate's reach through [`FAR`], which never holds the value stored.
    fn st_sp(&mut self, rt: Reg, off: u32) {
        if rt == FAR {
            self.fail(EmitError::Record { why: "a stack store uses the reserved address register" });
            return;
        }
        match off / 8 < 4096 {
            true => self.put(enc::str(Size::X, rt, SP, off / 8)),
            false => {
                self.sp_addr(FAR, off);
                self.put(enc::str(Size::X, rt, FAR, 0));
            }
        }
    }

    /// Where the value a switch fell through on is when the `unreachable` at `inst` strikes
    /// (blaze-code record.rs `Held`): `x9`, when the `unreachable` begins its block and that
    /// block's one incoming edge is a switch's default with no arguments (blaze-lir
    /// `sole_switch_default`). `Op::Switch` below loads its scrutinee into `x9` and compares
    /// it with each case in place; a case's argument moves run only on its own taken path
    /// (`b.ne` over them), and the default edge has no moves: so from the switch to the `brk`
    /// nothing writes `x9`. Any other `unreachable` is `Unknown`, never a guess.
    fn held_at_unreachable(&self, inst: usize) -> blaze_code::record::Held {
        let first = self.view.block(self.block).start == inst;
        let sole = self.sole_switch_default.get(self.block.index()).copied().unwrap_or(NONE);
        match first && sole != NONE {
            true => blaze_code::record::Held::Reg(X9.truncate_to::<u8>()),
            false => blaze_code::record::Held::Unknown,
        }
    }

    /// Byte offset from `sp` of value `value`'s cell.
    #[inline]
    pub(super) fn cell_of(&self, value: usize) -> u32 {
        match self.cell_at.get(value).copied() {
            Some(NONE) | None => {
                self.fail(EmitError::Record { why: "a value has no stack cell" });
                0
            }
            Some(off) => off,
        }
    }

    /// Loads `value`'s cell.
    fn ld(&mut self, rt: Reg, value: Value) {
        self.ld_sp(rt, self.cell_of(value.index()));
    }

    /// Stores `rt` to instruction `inst`'s cell. `rt` holds the value as the cell invariant
    /// says (lib.rs, "Values").
    fn st(&mut self, rt: Reg, inst: usize) {
        self.st_sp(rt, self.cell_of(inst));
    }

    /// Zero-extends the low `width` bits of `reg` over it: the cell invariant.
    fn narrow(&mut self, reg: Reg, width: u32) {
        if width < 64 {
            self.put(enc::zext(reg, reg, width));
        }
    }

    /// Sign-extends the low `width` bits of `reg` over it.
    fn widen_signed(&mut self, reg: Reg, width: u32) {
        if width < 64 {
            self.put(enc::sext(reg, reg, width));
        }
    }

    /// Traps unless `reg` is non-zero.
    fn trap_if_zero(&mut self, reg: Reg) {
        self.put(enc::cbnz(reg, 2));
        self.put(enc::brk(BRK_DIV_ZERO));
    }

    /// A load (`load`) or store of `size` between `rt` and `rn + off`.
    fn mem(&mut self, load: bool, size: Size, rt: Reg, rn: Reg, off: i32) {
        let bytes = 1i32 << size_bits(size);
        if (-256..256).contains(&off) {
            self.put(match load {
                true => enc::ldur(size, rt, rn, off),
                false => enc::stur(size, rt, rn, off),
            });
        } else if off >= 0 && off % bytes == 0 && off / bytes < 4096 {
            let imm = (off / bytes).cast_unsigned();
            self.put(match load {
                true => enc::ldr(size, rt, rn, imm),
                false => enc::str(size, rt, rn, imm),
            });
        } else {
            self.mov_imm(FAR, i64::from(off).cast_unsigned());
            self.put(enc::add(FAR, rn, FAR));
            self.put(match load {
                true => enc::ldr(size, rt, FAR, 0),
                false => enc::str(size, rt, FAR, 0),
            });
        }
    }

    /// Data row `row`'s index among the rows placed after the code, placed once.
    fn place_data(&mut self, row: u32) -> Result<u32, EmitError> {
        let entry = self.data_index.get_mut(idx(row))
            .ok_or(EmitError::Data { row, why: "a row outside the data table" })?;
        if *entry == NONE {
            let Ok(index) = u32::try_from(self.placed.len()) else {
                return Err(EmitError::TooLarge { what: "a data index outside the u32 range" });
            };
            with alloc = self.scratch { self.placed.push(row); }
            *entry = index;
        }
        Ok(*entry)
    }

    /// First use reserves the next index in the caller's output vector. Indices
    /// are stable in encounter order regardless of the shape of the tree.
    fn pool_index(&mut self, key: u64, next: u32) -> u32 {
        let fresh = self.pool.len();
        if fresh != 0 {
            let mut node = 0;
            let mut bits = key;
            loop {
                let Some(entry) = self.pool.get_mut(node) else {
                    self.fail(EmitError::Record { why: "a child outside the literal pool" });
                    return next;
                };
                if entry.key == key {
                    return entry.index;
                }
                let [left, right] = &mut entry.children;
                let child = if bits & 1 == 0 { left } else { right };
                if *child == 0 {
                    let Ok(index) = u32::try_from(fresh) else {
                        self.fail(EmitError::TooLarge { what: "a literal pool index outside the u32 range" });
                        return next;
                    };
                    *child = index;
                    break;
                }
                node = idx(*child);
                bits >>= 1;
            }
        }
        with alloc = self.scratch {
            self.pool.push(PoolNode { key, index: next, children: [0; 2] });
        }
        next
    }

    /// The literal word of function reference `r`, made once per place, and how it is called.
    fn literal(&mut self, inst: usize, op: Op, r: RefId) -> Result<(u32, Via), EmitError> {
        let rec = self.view.reference(r);
        if RefKind::from_word(rec.kind) != Some(RefKind::Func) {
            return Err(unsupported(inst, op, "a reference to a static or thread-local (only functions are reached by literal words)"));
        }
        let place = rec.place;
        let via = *self.via.get(idx(place)).ok_or(EmitError::NoVia { place })?;
        let next = self.offset(self.out.fixups.len(), "an index outside the u32 range in fixups");
        let index = self.pool_index(u64::from(place), next);
        if index == next {
            self.out.fixups.push(Fixup { at: 0, place });
        }
        Ok((index, via))
    }

    /// `ldr rt, <the literal word placement fills for to>`, the word made once per `to`.
    fn ld_word(&mut self, rt: Reg, to: RelocTo) {
        if self.in_record() {
            // The record form: the word is `to`'s import word, loaded by a site.
            return self.import_load(rt, to);
        }
        let next = self.offset(self.words.len(), "an index outside the u32 range in words");
        let index = self.pool_index(word_key(to), next);
        if index == next {
            with alloc = self.scratch { self.words.push(to); }
        }
        self.put_to(enc::ldr_lit(rt, 0), Field::Imm19, Label::Word(index));
    }

    /// Calls the system routine `routine` with its arguments already in their registers
    /// (`x0..x3`, `d0`/`d1`); it may take every caller-saved register, which nothing holds
    /// across an instruction (every value lives in its cell).
    fn call_routine(&mut self, routine: crate::Routine) {
        match self.in_record() {
            // The record form: a call site, which the `blr` completes.
            true => self.import_callee(RelocTo::Routine(routine)),
            false => self.ld_word(X16, RelocTo::Routine(routine)),
        }
        self.put(enc::blr(X16));
    }

    /// Whether a value of `ty` is a pair: a compound of two integers or pointers of at most
    /// 64 bits (lib.rs, "Pairs").
    fn is_pair(&self, ty: Ty) -> bool {
        let members = self.view.members(ty);
        ty.compound_row().is_some() && members.len() == 2 && members.iter().all(|&it| self.width(Ty(it)).is_some())
    }

    /// How many 8-byte words a value takes: 3 for a wide pair, `bytes / 8` for a multi-float HFA
    /// compound, 2 for a pair, an `i128` or an `f128`, else 1. Word `w` is at [`Self::value_word_at`].
    fn words_of(&self, value: Value) -> u32 {
        let ty = self.view.ty(value);
        match ty.compound_row() {
            Some(_) if self.wide_pair(value.index()).is_some() => 3,
            Some(_) => frame::float_compound_bytes(self.view, ty).map_or(2, |b| b / 8),
            None if Self::is_wide(ty) => 2,
            None => FloatWidth::of(ty).map_or(1, FloatWidth::words),
        }
    }

    /// The offset from `sp` of word `w` of value `value`: words 0 and 1 (and all consecutive
    /// words of a multi-float HFA compound) in its cell; word 2 of a wide pair at
    /// `wide_pair_at[value]`.
    fn value_word_at(&self, value: usize, w: u32) -> u32 {
        if w > 1 {
            if let Some(off) = self.wide_pair(value) {
                return off;
            }
        }
        self.cell_of(value) + 8 * w
    }

    fn wide_pair(&self, value: usize) -> Option<u32> {
        match self.wide_pair_at.get(value).copied() {
            None => {
                self.fail(EmitError::Record { why: "a value outside the wide pair table" });
                None
            }
            Some(NONE) => None,
            Some(off) => Some(off),
        }
    }

    /// Moves `to`'s arguments into its block's parameters (all read before any is written)
    /// and branches there, unless it is `next`, the block placed after this one.
    fn edge(&mut self, to: Target<'_>, next: Option<u32>) -> Result<(), EmitError> {
        let start = self.view.block(to.block).start;
        // Simulate the exact direct-copy order, including the third word of
        // wide pairs. A read after a write needs parallel staging. Allocate
        // once per function, then touch only words named by this edge.
        if !to.args.is_empty() && self.edge_writes.is_empty() {
            let bytes_per_chunk = 8 * 64;
            let Ok(chunks) = usize::try_from(self.cells_end.div_ceil(bytes_per_chunk)) else {
                return Err(EmitError::TooLarge { what: "an edge bitmap outside the host address space" });
            };
            with alloc = self.scratch { self.edge_writes.resize(chunks, 0); }
        }
        let bounds = EmitError::TooLarge { what: "an edge copy outside the stack cells" };
        let mut clobbered = false;
        for (k, arg) in to.args.iter().enumerate() {
            for w in 0..self.words_of(arg) {
                let src = self.value_word_at(arg.index(), w) / 8;
                let dst = self.value_word_at(start + k, w) / 8;
                if src != dst {
                    clobbered |= *self.edge_writes.get(idx(src / 64)).ok_or(bounds)? & (1u64 << (src % 64)) != 0;
                    *self.edge_writes.get_mut(idx(dst / 64)).ok_or(bounds)? |= 1u64 << (dst % 64);
                }
            }
        }
        for (k, arg) in to.args.iter().enumerate() {
            for w in 0..self.words_of(arg) {
                let dst = self.value_word_at(start + k, w) / 8;
                *self.edge_writes.get_mut(idx(dst / 64)).ok_or(bounds)? = 0;
            }
        }
        // A pair moves both of its words, a wide pair all three; a parameter has its
        // argument's type, so its words are where the argument's are in its own cell.
        match clobbered {
            false => {
                for (k, arg) in to.args.iter().enumerate() {
                    for w in 0..self.words_of(arg) {
                        let src = self.value_word_at(arg.index(), w);
                        let dst = self.value_word_at(start + k, w);
                        if src != dst {
                            self.ld_sp(X9, src);
                            self.st_sp(X9, dst);
                        }
                    }
                }
            }
            true => {
                // Pack only the words actually moved. The total bounds both cursors.
                let words = to.args.iter().try_fold(0u32, |n, arg| n.checked_add(self.words_of(arg)))
                    .ok_or(EmitError::TooLarge { what: "a block's arguments" })?;
                if u64::from(self.staging_at) + 8 * u64::from(words) >= FRAME_LIMIT {
                    return Err(EmitError::TooLarge { what: "the frame (16 MiB)" });
                }
                self.staging = self.staging.max(words);
                let mut at = self.staging_at;
                for arg in to.args.iter() {
                    for w in 0..self.words_of(arg) {
                        self.ld_sp(X9, self.value_word_at(arg.index(), w));
                        self.st_sp(X9, at);
                        at += 8;
                    }
                }
                let mut at = self.staging_at;
                for (k, arg) in to.args.iter().enumerate() {
                    for w in 0..self.words_of(arg) {
                        self.ld_sp(X9, at);
                        self.st_sp(X9, self.value_word_at(start + k, w));
                        at += 8;
                    }
                }
            }
        }
        if next != Some(to.block.0) {
            self.put_to(enc::b(0), Field::Imm26, Label::Block(to.block.0));
        }
        Ok(())
    }

    /// Instruction `inst`, not a parameter. `next` is the block placed after this one.
    fn lower(&mut self, inst: usize, next: Option<u32>) -> Result<(), EmitError> {
        let value = inst_value(inst)?;
        let view = self.view;
        let op = view.op(inst);
        // Neither literal code nor Windows variadic records carry landing pads.
        if self.isa.os == crate::Os::Windows
            && matches!(op, Op::Invoke | Op::InvokeIndirect | Op::Resume)
            && (!self.in_record() || self.va_start.is_some())
        {
            return Err(unsupported(inst, op, "Windows ARM64 unwinding requires a non-variadic record"));
        }
        let flags = view.flags(inst);
        // Promises and hints only allow UB or say nothing, so they are dropped; a meaning must
        // be honoured. `volatile` on a load or store is: each is exactly one access of its
        // width, never merged, split or removed.
        // An atomic's ordering is honoured (raised where the machine has no weaker form), a
        // weak `cmpxchg` made strong, a single-thread fence widened to nothing more than
        // program order (lib.rs, "Atomics").
        const ORDERING: u8 = 0x7;
        const ORDERINGS: u8 = 0x3f;
        let honoured = if matches!(op, Op::Load | Op::Store) {
            Flags::VOLATILE.0
        } else if matches!(op, Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw) {
            ORDERING | Flags::VOLATILE.0
        } else if op == Op::Cmpxchg {
            ORDERINGS | Flags::WEAK.0 | Flags::VOLATILE.0
        } else if op == Op::Fence {
            ORDERING | Flags::SINGLE_THREAD.0
        } else {
            0
        };
        if op.info().flags.meanings_only(flags).0 & !honoured != 0 {
            return Err(unsupported(inst, op, "a flag that is a meaning it does not honour (`volatile` on a bulk operation)"));
        }
        // `f16` and `f128` values, only moved after legalize (pass/float_width.rs).
        if let Some((kind, w)) = float_width::moved_of(view, inst, op) {
            return self.moved(inst, kind, w);
        }
        // Floats (pass/float.rs) and `i128` (pass/wide.rs), by the type they compute in.
        let result = view.ty(value);
        let first = |view: View<'_>| view.operands(inst).value();
        let mut o = view.operands(inst);
        // Keep routing and lowering exhaustive together. A new LIR op needs an emit
        // or a named refusal here.
        match op {
            Op::Fconst => return self.float(inst, FloatOp::Fconst),
            Op::FconstWide => return self.float(inst, FloatOp::FconstWide),
            Op::Fadd => return self.float(inst, FloatOp::Math(FloatMathOp::Fadd)),
            Op::Fsub => return self.float(inst, FloatOp::Math(FloatMathOp::Fsub)),
            Op::Fmul => return self.float(inst, FloatOp::Math(FloatMathOp::Fmul)),
            Op::Fdiv => return self.float(inst, FloatOp::Math(FloatMathOp::Fdiv)),
            Op::Frem => return self.float(inst, FloatOp::Frem),
            Op::Fneg => return self.float(inst, FloatOp::Fneg),
            Op::Fabs => return self.float(inst, FloatOp::Math(FloatMathOp::Fabs)),
            Op::Sqrt => return self.float(inst, FloatOp::Math(FloatMathOp::Sqrt)),
            Op::Floor => return self.float(inst, FloatOp::Math(FloatMathOp::Floor)),
            Op::Ceil => return self.float(inst, FloatOp::Math(FloatMathOp::Ceil)),
            Op::Ftrunc => return self.float(inst, FloatOp::Math(FloatMathOp::Ftrunc)),
            Op::Nearest => return self.float(inst, FloatOp::Math(FloatMathOp::Nearest)),
            Op::Fround => return self.float(inst, FloatOp::Math(FloatMathOp::Fround)),
            Op::FminNum => return self.float(inst, FloatOp::Math(FloatMathOp::FminNum)),
            Op::FmaxNum => return self.float(inst, FloatOp::Math(FloatMathOp::FmaxNum)),
            Op::Fminimum => return self.float(inst, FloatOp::Math(FloatMathOp::Fminimum)),
            Op::Fmaximum => return self.float(inst, FloatOp::Math(FloatMathOp::Fmaximum)),
            Op::Fcopysign => return self.float(inst, FloatOp::Math(FloatMathOp::Fcopysign)),
            Op::Fma => return self.float(inst, FloatOp::Math(FloatMathOp::Fma)),
            Op::Fmuladd => return self.float(inst, FloatOp::Math(FloatMathOp::Fmuladd)),
            Op::Fcmp => return self.float(inst, FloatOp::Fcmp),
            Op::Fpext => return self.float(inst, FloatOp::Fpext),
            Op::Fptrunc => return self.float(inst, FloatOp::Fptrunc),
            Op::FptoUi => return self.float(inst, FloatOp::FptoUi),
            Op::FptoSi => return self.float(inst, FloatOp::FptoSi),
            Op::UitoFp => return self.float(inst, FloatOp::UitoFp),
            Op::SitoFp => return self.float(inst, FloatOp::SitoFp),
            Op::Bitcast => return self.float(inst, FloatOp::Bitcast),
            Op::Load if Self::float_ty(result).is_some() => return self.float(inst, FloatOp::Load),
            Op::Store if Self::float_ty(view.ty(first(view))).is_some() => return self.float(inst, FloatOp::Store),
            Op::Load if Self::is_wide(result) => return self.wide(inst, WideOp::Load),
            Op::Iconst if Self::is_wide(result) => return self.wide(inst, WideOp::Iconst),
            Op::IconstWide if Self::is_wide(result) => return self.wide(inst, WideOp::IconstWide),
            Op::Add if Self::is_wide(result) => return self.wide(inst, WideOp::Alu(WideAlu::Add)),
            Op::Sub if Self::is_wide(result) => return self.wide(inst, WideOp::Alu(WideAlu::Sub)),
            Op::Mul if Self::is_wide(result) => return self.wide(inst, WideOp::Alu(WideAlu::Mul)),
            Op::And if Self::is_wide(result) => return self.wide(inst, WideOp::Alu(WideAlu::And)),
            Op::Or if Self::is_wide(result) => return self.wide(inst, WideOp::Alu(WideAlu::Or)),
            Op::Xor if Self::is_wide(result) => return self.wide(inst, WideOp::Alu(WideAlu::Xor)),
            Op::Neg if Self::is_wide(result) => return self.wide(inst, WideOp::Neg),
            Op::Not if Self::is_wide(result) => return self.wide(inst, WideOp::Not),
            Op::Shl if Self::is_wide(result) => return self.wide(inst, WideOp::Shift(WideShift::Shl)),
            Op::Lshr if Self::is_wide(result) => return self.wide(inst, WideOp::Shift(WideShift::Lshr)),
            Op::Ashr if Self::is_wide(result) => return self.wide(inst, WideOp::Shift(WideShift::Ashr)),
            Op::Udiv if Self::is_wide(result) => return self.wide(inst, WideOp::Div(Div128Op::Udiv)),
            Op::Sdiv if Self::is_wide(result) => return self.wide(inst, WideOp::Div(Div128Op::Sdiv)),
            Op::Urem if Self::is_wide(result) => return self.wide(inst, WideOp::Div(Div128Op::Urem)),
            Op::Srem if Self::is_wide(result) => return self.wide(inst, WideOp::Div(Div128Op::Srem)),
            Op::Zext if Self::is_wide(result) => return self.wide(inst, WideOp::Zext),
            Op::Sext if Self::is_wide(result) => return self.wide(inst, WideOp::Sext),
            Op::Freeze if Self::is_wide(result) => return self.wide(inst, WideOp::Freeze),
            Op::Select if Self::is_wide(result) => return self.wide(inst, WideOp::Select),
            Op::UaddSat if Self::is_wide(result) => return self.wide(inst, WideOp::Sat(WideSat::Uadd)),
            Op::UsubSat if Self::is_wide(result) => return self.wide(inst, WideOp::Sat(WideSat::Usub)),
            Op::SaddSat if Self::is_wide(result) => return self.wide(inst, WideOp::Sat(WideSat::Sadd)),
            Op::SsubSat if Self::is_wide(result) => return self.wide(inst, WideOp::Sat(WideSat::Ssub)),
            Op::Store if Self::is_wide(view.ty(first(view))) => return self.wide(inst, WideOp::Store),
            Op::Trunc if Self::is_wide(view.ty(first(view))) => return self.wide(inst, WideOp::Trunc),
            Op::Clz if Self::is_wide(view.ty(first(view))) => return self.wide_bits(inst, BitOp::Clz),
            Op::Ctz if Self::is_wide(view.ty(first(view))) => return self.wide_bits(inst, BitOp::Ctz),
            Op::Popcnt if Self::is_wide(view.ty(first(view))) => return self.wide_bits(inst, BitOp::Popcnt),
            Op::Bswap if Self::is_wide(view.ty(first(view))) => return self.wide_bits(inst, BitOp::Bswap),
            Op::Bitrev if Self::is_wide(view.ty(first(view))) => return self.wide_bits(inst, BitOp::Bitrev),
            // Choose zero for unspecified bits so reused cells also have zero padding.
            Op::Uninit => {
                for word in 0..self.words_of(value) {
                    let off = self.value_word_at(inst, word);
                    self.st_sp(ZR, off);
                }
            }
            Op::Iconst => {
                let width = self.result_width(inst, op)?;
                let word = o.imm();
                let value = match width {
                    ..=32 => u64::from(word) & mask(width),
                    _ => i64::from(word.cast_signed()).cast_unsigned(),
                };
                self.constant(inst, value);
            }
            Op::IconstWide => {
                let width = self.result_width(inst, op)?;
                let words = o.constant();
                let &[lo, hi] = words else {
                    return Err(unsupported(inst, op, "a wide constant without two words"));
                };
                if width != 64 {
                    return Err(unsupported(inst, op, "a wide constant of other than 64 bits"));
                }
                self.constant(inst, u64::from(lo) | (u64::from(hi) << 32));
            }
            Op::Null => {
                self.result_width(inst, op)?;
                self.st(ZR, inst);
            }
            Op::Add | Op::Sub | Op::Mul | Op::And | Op::Or | Op::Xor => {
                let width = self.result_width(inst, op)?;
                let (a, b) = (o.value(), o.value());
                if op == Op::And && width == 64 {
                    if let Some((src, nrs)) = [(a, b), (b, a)].into_iter().find_map(|(src, imm)| {
                        enc::logical_imm(integer_constant(view, imm)?, 64)
                            .map(|nrs| (src, nrs.truncate_to::<u32>()))
                    }) {
                        self.ld(X9, src);
                        self.put(enc::and_imm_nrs(X9, X9, nrs));
                        self.st(X9, inst);
                        return Ok(());
                    }
                }
                self.ld(X9, a);
                self.ld(X10, b);
                self.put(if op == Op::Add {
                    enc::add(X9, X9, X10)
                } else if op == Op::Sub {
                    enc::sub(X9, X9, X10)
                } else if op == Op::Mul {
                    enc::mul(X9, X9, X10)
                } else if op == Op::And {
                    enc::and(X9, X9, X10)
                } else if op == Op::Or {
                    enc::orr(X9, X9, X10)
                } else {
                    enc::eor(X9, X9, X10)
                });
                if matches!(op, Op::Add | Op::Sub | Op::Mul) {
                    self.narrow(X9, width);
                }
                self.st(X9, inst);
            }
            Op::Neg | Op::Not => {
                let width = self.result_width(inst, op)?;
                self.ld(X9, o.value());
                self.put(if op == Op::Neg { enc::neg(X9, X9) } else { enc::mvn(X9, X9) });
                self.narrow(X9, width);
                self.st(X9, inst);
            }
            Op::Udiv | Op::Urem => {
                self.result_width(inst, op)?;
                let (a, b) = (o.value(), o.value());
                self.ld(X9, a);
                self.ld(X10, b);
                self.trap_if_zero(X10);
                self.put(enc::udiv(X11, X9, X10));
                if op == Op::Urem {
                    self.put(enc::msub(X11, X11, X10, X9));
                }
                self.st(X11, inst);
            }
            Op::Sdiv | Op::Srem => {
                let width = self.result_width(inst, op)?;
                let (a, b) = (o.value(), o.value());
                self.ld(X9, a);
                self.ld(X10, b);
                self.trap_if_zero(X10);
                self.widen_signed(X9, width);
                self.widen_signed(X10, width);
                if op == Op::Sdiv {
                    // `MIN / -1` traps, as LIR says; `MIN % -1` is 0, which `msub` gives.
                    self.put(enc::cmn_imm(X10, 1));
                    let not_minus_one = self.here();
                    self.put(enc::b_cond(Cond::Ne, 0));
                    let min = match width {
                        64 => i64::MIN,
                        width => -(1i64 << (width - 1)),
                    };
                    self.mov_imm(X11, min.cast_unsigned());
                    self.put(enc::cmp(X9, X11));
                    let not_min = self.here();
                    self.put(enc::b_cond(Cond::Ne, 0));
                    self.put(enc::brk(BRK_DIV_OVERFLOW));
                    self.land(not_minus_one)?;
                    self.land(not_min)?;
                }
                self.put(enc::sdiv(X11, X9, X10));
                if op == Op::Srem {
                    self.put(enc::msub(X11, X11, X10, X9));
                }
                self.narrow(X11, width);
                self.st(X11, inst);
            }
            Op::Shl | Op::Lshr | Op::Ashr => {
                let width = self.result_width(inst, op)?;
                let (a, b) = (o.value(), o.value());
                self.width_of(inst, op, b)?;
                self.ld(X9, a);
                // The amount is taken modulo the width, a power of two; at 1 bit it is 0.
                if width > 1 {
                    if let Some(shift) = integer_constant(view, b) {
                        let shift = shift.truncate_to::<u32>() & (width - 1);
                        if shift != 0 {
                            if op == Op::Shl {
                                self.put(enc::lsl_imm(X9, X9, shift));
                            } else if op == Op::Lshr {
                                self.put(enc::lsr_imm(X9, X9, shift));
                            } else {
                                self.widen_signed(X9, width);
                                self.put(enc::asr_imm(X9, X9, shift));
                            }
                        }
                    } else {
                        self.ld(X10, b);
                        self.put(enc::zext(X10, X10, width.trailing_zeros()));
                        if op == Op::Shl {
                            self.put(enc::lslv(X9, X9, X10));
                        } else if op == Op::Lshr {
                            self.put(enc::lsrv(X9, X9, X10));
                        } else {
                            self.widen_signed(X9, width);
                            self.put(enc::asrv(X9, X9, X10));
                        }
                    }
                    self.narrow(X9, width);
                }
                self.st(X9, inst);
            }
            Op::Icmp => {
                let cond = o.int_cond();
                let (a, b) = (o.value(), o.value());
                if Self::is_wide(view.ty(a)) {
                    return self.wide(inst, WideOp::Icmp);
                }
                self.result_width(inst, op)?;
                let width = self.width_of(inst, op, a)?;
                self.ld(X9, a);
                self.ld(X10, b);
                if is_signed(cond) {
                    self.widen_signed(X9, width);
                    self.widen_signed(X10, width);
                }
                self.put(enc::cmp(X9, X10));
                self.put(enc::cset(X9, cond_of(cond)));
                self.st(X9, inst);
            }
            Op::Select => {
                self.result_width(inst, op)?;
                let (cond, a, b) = (o.value(), o.value(), o.value());
                self.width_of(inst, op, cond)?;
                self.ld(X9, cond);
                self.ld(X10, a);
                self.ld(X11, b);
                self.put(enc::cmp_imm(X9, 0));
                self.put(enc::csel(X9, X10, X11, Cond::Ne));
                self.st(X9, inst);
            }
            Op::Zext | Op::Freeze | Op::PtrAddr | Op::Expose | Op::FromExposed => {
                let width = self.result_width(inst, op)?;
                let a = o.value();
                self.width_of(inst, op, a)?;
                self.ld(X9, a);
                // Freeze can read an uninitialized cell. Only the low bits
                // become the value. Later zext relies on zero padding.
                if op == Op::Freeze {
                    self.narrow(X9, width);
                }
                self.st(X9, inst);
            }
            Op::PtrWithAddr => {
                self.result_width(inst, op)?;
                let (_, addr) = (o.value(), o.value());
                self.ld(X9, addr);
                self.st(X9, inst);
            }
            Op::Project => {
                let (pair, k) = (o.value(), o.imm());
                if self.wide_pair(pair.index()).is_some() {
                    return self.wide_project(inst, pair, k);
                }
                if let Some((member_off, w)) = frame::float_compound_member(view, view.ty(pair), k) {
                    let src = self.cell_of(pair.index()) + member_off;
                    match w {
                        FloatWidth::Quad => {
                            let dst = self.cell_of(inst);
                            self.ld_sp(X9, src);
                            self.st_sp(X9, dst);
                            self.ld_sp(X9, src + 8);
                            self.st_sp(X9, dst + 8);
                        }
                        FloatWidth::Half | FloatWidth::Single | FloatWidth::Double => {
                            self.ld_sp(X9, src);
                            self.st(X9, inst);
                        }
                    }
                    return Ok(());
                }
                self.result_width(inst, op)?;
                if !self.is_pair(view.ty(pair)) || k > 1 {
                    return Err(unsupported(inst, op, "a member of a compound that is not a pair of integers or pointers"));
                }
                self.ld_sp(X9, self.cell_of(pair.index()) + 8 * k);
                self.st(X9, inst);
            }
            Op::Rotl => self.int_binary(inst, IntBinary::Rotl)?,
            Op::Rotr => self.int_binary(inst, IntBinary::Rotr)?,
            Op::Umulhi => self.int_binary(inst, IntBinary::Umulhi)?,
            Op::Smulhi => self.int_binary(inst, IntBinary::Smulhi)?,
            Op::UaddSat => self.int_binary(inst, IntBinary::UaddSat)?,
            Op::SaddSat => self.int_binary(inst, IntBinary::SaddSat)?,
            Op::UsubSat => self.int_binary(inst, IntBinary::UsubSat)?,
            Op::SsubSat => self.int_binary(inst, IntBinary::SsubSat)?,
            Op::Umin => self.int_binary(inst, IntBinary::MinMax(Cond::Lo))?,
            Op::Umax => self.int_binary(inst, IntBinary::MinMax(Cond::Hi))?,
            Op::Smin => self.int_binary(inst, IntBinary::MinMax(Cond::Lt))?,
            Op::Smax => self.int_binary(inst, IntBinary::MinMax(Cond::Gt))?,
            Op::UaddOverflow => self.overflow(inst, OverflowOp::Uadd)?,
            Op::SaddOverflow => self.overflow(inst, OverflowOp::Sadd)?,
            Op::UsubOverflow => self.overflow(inst, OverflowOp::Usub)?,
            Op::SsubOverflow => self.overflow(inst, OverflowOp::Ssub)?,
            Op::UmulOverflow => self.overflow(inst, OverflowOp::Umul)?,
            Op::SmulOverflow => self.overflow(inst, OverflowOp::Smul)?,
            Op::Clz => self.bits(inst, BitOp::Clz)?,
            Op::Ctz => self.bits(inst, BitOp::Ctz)?,
            Op::Popcnt => self.bits(inst, BitOp::Popcnt)?,
            Op::Bswap => self.bits(inst, BitOp::Bswap)?,
            Op::Bitrev => self.bits(inst, BitOp::Bitrev)?,
            Op::AtomicLoad => self.atomic(inst, AtomicOp::Load)?,
            Op::AtomicStore => self.atomic(inst, AtomicOp::Store)?,
            Op::AtomicRmw => self.atomic(inst, AtomicOp::Rmw)?,
            Op::Cmpxchg => self.atomic(inst, AtomicOp::Cmpxchg)?,
            Op::Fence => self.atomic(inst, AtomicOp::Fence)?,
            Op::Memcpy => self.bulk(inst, BulkOp::Memcpy)?,
            Op::Memmove => self.bulk(inst, BulkOp::Memmove)?,
            Op::Memset => self.bulk(inst, BulkOp::Memset)?,
            Op::TlsAddr => self.tls_addr_indexed(inst, op)?,
            Op::Sext | Op::Trunc => {
                let width = self.result_width(inst, op)?;
                let a = o.value();
                let from = self.width_of(inst, op, a)?;
                self.ld(X9, a);
                if op == Op::Sext {
                    self.widen_signed(X9, from);
                }
                self.narrow(X9, width);
                self.st(X9, inst);
            }
            Op::SlotAddr => {
                self.result_width(inst, op)?;
                let slot: SlotId = o.slot();
                self.sp_addr(X9, *self.slot_at.get(slot.index()).ok_or(unsupported(inst, op, "an unknown stack slot"))?);
                self.st(X9, inst);
            }
            // A slot's bytes are its own from the prologue to the epilogue.
            Op::SlotLive | Op::SlotDead => {}
            Op::PtrAdd => {
                self.result_width(inst, op)?;
                let (ptr, by) = (o.value(), o.value());
                let width = self.width_of(inst, op, by)?;
                self.ld(X9, ptr);
                self.ld(X10, by);
                self.widen_signed(X10, width);
                self.put(enc::add(X9, X9, X10));
                self.st(X9, inst);
            }
            Op::Load => {
                let width = self.result_width(inst, op)?;
                let size = size_of_width(width)
                    .ok_or(unsupported(inst, op, "a load of an `i1` (memory holds whole bytes)"))?;
                let (ptr, off) = (o.value(), o.offset());
                self.ld(X9, ptr);
                self.mem(true, size, X9, X9, off);
                self.st(X9, inst);
            }
            Op::Store => {
                let (value, ptr, off) = (o.value(), o.value(), o.offset());
                let width = self.width_of(inst, op, value)?;
                let size = size_of_width(width)
                    .ok_or(unsupported(inst, op, "a store of an `i1` (memory holds whole bytes)"))?;
                self.ld(X9, value);
                self.ld(X10, ptr);
                self.mem(false, size, X9, X10, off);
            }
            Op::DataAddr => {
                self.result_width(inst, op)?;
                let rec = view.reference(o.reference());
                if RefKind::from_word(rec.kind) == Some(RefKind::Static) {
                    // A static's address is a literal word placement fills (`Reloc`).
                    self.ld_word(X9, RelocTo::Static(rec.place));
                    self.st(X9, inst);
                    return Ok(());
                }
                if RefKind::from_word(rec.kind) == Some(RefKind::Vtable) {
                    // A vtable's address is a literal word placement fills, as a static's.
                    self.ld_word(X9, RelocTo::Vtable(rec.place));
                    self.st(X9, inst);
                    return Ok(());
                }
                if RefKind::from_word(rec.kind) != Some(RefKind::Data) {
                    return Err(unsupported(inst, op, "`data_addr` of other than a static, a vtable or the function's own data"));
                }
                let row = rec.place;
                let data = view.datas.get(idx(row)).ok_or(unsupported(inst, op, "an unknown data row"))?;
                if data.align > MOST_DATA_ALIGN {
                    return Err(unsupported(inst, op, DATA_ALIGN_PAST));
                }
                let index = self.place_data(row)?;
                if self.in_record() && !view.data_relocs_of(DataId(row)).is_empty() {
                    // The record form: a row holding an address lives in the relro part.
                    self.relro_addr(X9, index);
                    self.st(X9, inst);
                    return Ok(());
                }
                // `adr x9`, or the far form when the data after the code may pass its reach.
                self.own_data_addr(index);
                self.st(X9, inst);
            }
            Op::FuncAddr => {
                self.result_width(inst, op)?;
                let reference = o.reference();
                let place = view.reference(reference).place;
                if self.in_record() {
                    // The record form: the function's import word holds its address.
                    let place = self.func_place(inst, op, reference)?;
                    self.import_load(X9, RelocTo::Func(place));
                } else if self.via.get(idx(place)) == Some(&Via::Slot) {
                    // A slot function's address is its slot stub's, stable across patches.
                    self.ld_word(X9, RelocTo::SlotStub(place));
                } else {
                    let (literal, _) = self.literal(inst, op, reference)?;
                    self.put_to(enc::ldr_lit(X9, 0), Field::Imm19, Label::Literal(literal));
                }
                self.st(X9, inst);
            }
            Op::Call | Op::CallIndirect | Op::Invoke | Op::InvokeIndirect => self.call(inst, op, result, next)?,
            Op::Jump => self.edge(o.target(), next)?,
            Op::Br => {
                let cond = o.value();
                let (then, otherwise) = (o.target(), o.target());
                self.ld(X9, cond);
                match then.args.is_empty() {
                    // `cbz x9, +8; b then` when `then` is placed more than 1 MiB back.
                    true => self.branch_if(enc::cbnz(X9, 0), enc::cbz(X9, 2), then.block.0),
                    false => {
                        let at = self.here();
                        self.put(enc::cbz(X9, 0));
                        self.edge(then, None)?;
                        self.land(at)?;
                    }
                }
                self.edge(otherwise, next)?;
            }
            Op::Switch => {
                let scrutinee = o.value();
                let default = o.target();
                if Self::is_wide(self.view.ty(scrutinee)) {
                    self.ld2(X9, X11, scrutinee);
                    for (words, to) in o.cases(scrutinee) {
                        // A safe point between cases (pass/reach.rs): an island's fall-through
                        // `b` leaves `x9` and `x11`, the scrutinee halves, as they are.
                        self.reach_point()?;
                        let &[a, b, c, d] = words else {
                            return Err(unsupported(inst, op, "a 128-bit switch case of other than four words"));
                        };
                        let lo = u64::from(a) | (u64::from(b) << 32);
                        let hi = u64::from(c) | (u64::from(d) << 32);
                        let lo_diff = match lo {
                            0 => X9,
                            _ => {
                                self.mov_imm(X10, lo);
                                self.put(enc::eor(X10, X9, X10));
                                X10
                            }
                        };
                        let hi_diff = match hi {
                            0 => X11,
                            _ => {
                                self.mov_imm(X8, hi);
                                self.put(enc::eor(X8, X11, X8));
                                X8
                            }
                        };
                        self.put(enc::orr(X10, lo_diff, hi_diff));
                        self.put(enc::cmp_imm(X10, 0));
                        match to.args.is_empty() {
                            // `b.ne +8; b to` when `to` is placed more than 1 MiB back.
                            true => self.branch_if(enc::b_cond(Cond::Eq, 0), enc::b_cond(Cond::Ne, 2), to.block.0),
                            false => {
                                let at = self.here();
                                self.put(enc::b_cond(Cond::Ne, 0));
                                self.edge(to, None)?;
                                self.land(at)?;
                            }
                        }
                    }
                    self.edge(default, next)?;
                } else {
                    self.width_of(inst, op, scrutinee)?;
                    self.ld(X9, scrutinee);
                    for (words, to) in o.cases(scrutinee) {
                        // A safe point between cases (pass/reach.rs): an island's fall-through
                        // `b` leaves `x9`, the scrutinee, as it is.
                        self.reach_point()?;
                        let value = words.iter().rev().fold(0u64, |it, &word| (it << 32) | u64::from(word));
                        match value < 4096 {
                            true => self.put(enc::cmp_imm(X9, value.truncate_to::<u32>())),
                            false => {
                                self.mov_imm(X10, value);
                                self.put(enc::cmp(X9, X10));
                            }
                        }
                        match to.args.is_empty() {
                            // `b.ne +8; b to` when `to` is placed more than 1 MiB back.
                            true => self.branch_if(enc::b_cond(Cond::Eq, 0), enc::b_cond(Cond::Ne, 2), to.block.0),
                            false => {
                                let at = self.here();
                                self.put(enc::b_cond(Cond::Ne, 0));
                                self.edge(to, None)?;
                                self.land(at)?;
                            }
                        }
                    }
                    self.edge(default, next)?;
                }
            }
            Op::Return => {
                let values = o.values();
                let rets = self.sig.rets;
                if values.len() != rets.len() {
                    return Err(unsupported(inst, op, "a return of other than the signature's values"));
                }
                let mut regs = Regs::new(self.isa.os);
                for (index, (value, ret)) in values.iter().zip(rets).enumerate() {
                    if self.entry_carry && index + 1 == rets.len() {
                        // Cells hold canonical i1. CMP sets C iff the tag is 1,
                        // and neither ADD nor LDP in the epilogue writes NZCV.
                        self.ld(X9, value);
                        self.put(enc::cmp_imm(X9, 1));
                        break;
                    }
                    let reg = match regs.next(Ty(ret.ty)) {
                        Some(Loc::X(reg)) => reg,
                        Some(Loc::Pair(reg)) => {
                            self.ld2(reg, reg + 1, value);
                            continue;
                        }
                        Some(Loc::V(v, w)) => {
                            self.v_out(v, value, w);
                            continue;
                        }
                        None => return Err(unsupported(inst, op, "a return past the registers")),
                    };
                    let width = self.width_of(inst, op, value)?;
                    self.ld(reg, value);
                    // Apple's convention: a sub-32-bit return is extended as the signature says.
                    if Ext::from_byte(ret.ext) == Some(Ext::Sext) {
                        self.widen_signed(reg, width);
                    }
                }
                self.put(enc::add_imm(SP, FP, 0, false));
                self.put(enc::ldp_post(FP, LR, SP, self.entry_sp as i32));
                self.put(enc::ret());
            }
            Op::Trap => {
                let code = o.imm();
                if code >= BRK_DIV_ZERO {
                    return Err(unsupported(inst, op, "a trap code from 0xff00 up (the emitter's own `brk` codes)"));
                }
                self.put(enc::brk(code));
            }
            Op::Unreachable => {
                let at = self.here();
                self.put(enc::brk(BRK_UNREACHABLE));
                if self.record.is_some() {
                    let held = self.held_at_unreachable(inst);
                    if let Some(form) = self.record.as_deref_mut() {
                        form.unreachable(at, held);
                    }
                }
            }
            Op::Param => return Err(unsupported(inst, op, "a parameter after a block's first instruction")),
            // A promise only allows UB, so it is dropped (as `Freeze`'s flags are).
            Op::Assume => {}
            Op::Vconst
            | Op::Splat
            | Op::Extract
            | Op::Insert
            | Op::Shuffle
            | Op::Swizzle
            | Op::ReduceAdd
            | Op::ReduceMul
            | Op::ReduceAnd
            | Op::ReduceOr
            | Op::ReduceXor
            | Op::ReduceUmin
            | Op::ReduceUmax
            | Op::ReduceSmin
            | Op::ReduceSmax
            | Op::ReduceFadd
            | Op::ReduceFmul
            | Op::ReduceFmin
            | Op::ReduceFmax
            | Op::Bitmask
            | Op::MaskedLoad
            | Op::MaskedStore
            | Op::Gather
            | Op::Scatter => return Err(unsupported(inst, op, "a vector operation")),
            Op::Resume => self.resume(inst),
            Op::TailCall | Op::TailCallIndirect => self.tail_call(inst, op)?,
            Op::Asm => self.asm(inst, op)?,
            Op::AsmBr => return Err(unsupported(inst, op, "an `asm!` block with `label` operands (`asm_br`)")),
            // A coroutine body is split by `blaze_lir::coroutine::split` before any backend
            // (decision D73); its two outputs hold neither operation.
            Op::Suspend | Op::Cancelled => {
                return Err(unsupported(inst, op, "a suspend reached the emitter: the coroutine pass did not run"));
            }
            Op::TargetIntrinsic => self.target_intrinsic(inst, op)?,
            Op::FrameAddress | Op::ReturnAddress | Op::StackPointer => {
                return Err(unsupported(inst, op, "a machine register read (frame or return address, stack pointer)"));
            }
            Op::DynAlloca | Op::StackSave | Op::StackRestore => {
                return Err(unsupported(inst, op, "dynamic stack allocation on the CPU baseline emitter"));
            }
            Op::Memcmp => self.memcmp(inst, op)?,
            Op::AddrSpaceCast
            | Op::GpuBarrier
            | Op::SubgroupOp
            | Op::GpuBuiltin
            | Op::GpuDiscard
            | Op::GpuDeriv
            | Op::TexSample
            | Op::RayQuery => return Err(unsupported(inst, op, "a GPU operation on the CPU baseline emitter")),
        }
        Ok(())
    }

    /// Stores the constant `value` (the cell invariant's bits) to `inst`'s cell.
    fn constant(&mut self, inst: usize, value: u64) {
        match value {
            0 => self.st(ZR, inst),
            _ => {
                self.mov_imm(X9, value);
                self.st(X9, inst);
            }
        }
    }

    fn callee(&mut self, inst: usize, op: Op, o: &mut Operands<'_>) -> Result<Callee, EmitError> {
        if matches!(op, Op::CallIndirect | Op::InvokeIndirect | Op::TailCallIndirect) {
            return Ok(Callee::Indirect(o.value()));
        }
        let reference = o.reference();
        if self.in_record() {
            return Ok(Callee::Import(self.func_place(inst, op, reference)?));
        }
        let (literal, via) = self.literal(inst, op, reference)?;
        Ok(Callee::Literal(literal, via))
    }

    fn load_callee(&mut self, op: Op, callee: Callee, area: u32) {
        match callee {
            Callee::Indirect(pointer) => self.ld_sp(X16, self.cell_of(pointer.index()) + area),
            // A tail call branches after the epilogue. Only a contiguous `blr` completes
            // an import call site, so the tail form must use a load site.
            Callee::Import(place) if op == Op::TailCall => self.import_load(X16, RelocTo::Func(place)),
            Callee::Import(place) => self.import_callee(RelocTo::Func(place)),
            Callee::Literal(literal, via) => {
                self.put_to(enc::ldr_lit(X16, 0), Field::Imm19, Label::Literal(literal));
                if via == Via::Slot {
                    self.put(enc::ldr(Size::X, X16, X16, 0));
                }
            }
        }
    }

    /// A `call` or `call_indirect`: AAPCS64 with Apple's rule that the caller extends a
    /// sub-32-bit argument as its parameter's `ext` says (a cell's value is already
    /// zero-extended to 64 bits). An `sret` argument goes in x8; a `byval` one is copied into
    /// the frame first (a copy may itself call `memcpy`, so every copy is made before any
    /// argument register is loaded) and its copy's address passed.
    fn call(&mut self, inst: usize, op: Op, result: Ty, next: Option<u32>) -> Result<(), EmitError> {
        let view = self.view;
        let mut o = view.operands(inst);
        let callee = self.callee(inst, op, &mut o)?;
        let sig_id = o.sig();
        let blocks = self.invoke_blocks(op, &mut o);
        let args = o.values();
        let Some(&sig_rec) = view.sigs.get(sig_id.index()) else {
            return Err(unsupported(inst, op, "a call whose signature index is out of range"));
        };
        let sig = view.sig(sig_id);
        let isa = self.isa;
        let carry = check_sig(view, isa, sig).map_err(|why| unsupported(inst, op, why))?;
        check_return_widths(sig.rets).map_err(|why| unsupported(inst, op, why))?;
        let variadic = sig_rec.bits & SigRec::VARIADIC != 0;
        if args.len() < sig.params.len() || (!variadic && args.len() != sig.params.len()) {
            return Err(unsupported(inst, op, "arguments other than the signature's parameters"));
        }
        // The copies, each at its alignment in this call's stretch of the frame.
        let scratch = self.scratch;
        let mut copies = with alloc = scratch { scratch_vec(cap::Vec::<u32>::new()) };
        let mut area = 0u32;
        for (arg, param) in args.iter().zip(sig.params) {
            if ParamKind::from_byte(param.kind) != Some(ParamKind::Byval) {
                continue;
            }
            let (size, align) = byval_of(view, param).map_err(|why| unsupported(inst, op, why))?;
            let copy = byval_range(area, size, align)?;
            with alloc = scratch { copies.0.push(copy.start); }
            self.byval_addr(X9, copy.start);
            self.ld(X10, arg);
            self.copy(X9, X10, u64::from(size));
            area = copy.end;
        }
        self.byval_most = self.byval_most.max(area);
        let mut regs = Regs::parameters(isa.os, variadic);
        let mut nsaa = stack::Nsaa::new(isa.os);
        let mut stacked = with alloc = scratch { scratch_vec(cap::Vec::<stack::StackedArg>::new()) };
        let mut copy = copies.as_slice().iter();
        for (arg, param) in args.iter().zip(sig.params) {
            let byval = match ParamKind::from_byte(param.kind) {
                Some(ParamKind::Sret) => {
                    self.ld(X8, arg);
                    continue;
                }
                Some(ParamKind::Value) => None,
                Some(ParamKind::Byval) => {
                    let Some(&at) = copy.next() else {
                        return Err(unsupported(inst, op, "a `byval` argument without its copy"));
                    };
                    Some(at)
                }
                None => return Err(unsupported(inst, op, "an unknown parameter kind")),
            };
            let Some(at) = regs.next(Ty(param.ty)) else {
                // Past the registers: stored once the area is open (pass/stack.rs).
                let slot = nsaa.place(Ty(param.ty)).ok_or(unsupported(inst, op, "a stacked argument that is not a scalar"))?;
                let sext = match Ext::from_byte(param.ext) == Some(Ext::Sext) && byval.is_none() {
                    true => self.width_of(inst, op, arg)?,
                    false => 0,
                };
                with alloc = scratch { stacked.0.push(stack::StackedArg { value: arg, slot, sext, byval }); }
                continue;
            };
            match (byval, at) {
                (Some(off), Loc::X(gpr)) => self.byval_addr(gpr, off),
                (Some(_), Loc::Pair(_) | Loc::V(_, _)) => {
                    return Err(unsupported(inst, op, "a `byval` pointer outside a general register"));
                }
                (None, Loc::X(gpr)) => {
                    self.ld(gpr, arg);
                    if Ext::from_byte(param.ext) == Some(Ext::Sext) {
                        let width = self.width_of(inst, op, arg)?;
                        self.widen_signed(gpr, width);
                    }
                }
                (None, Loc::Pair(gpr)) => self.ld2(gpr, gpr + 1, arg),
                (None, Loc::V(v, w)) => self.v_out(v, arg, w),
            }
        }
        // The `...` values (pass/variadic.rs): on Linux and Windows into the registers after
        // the named ones. On Apple or past the registers, into the outgoing area, opened and filled
        // HERE, before the callee is loaded: the record's call site `adrp x16; ldr x16; blr x16`
        // has nothing between its words (pass/sites.rs, `import_callee`). While the area is
        // open every cell is `area` bytes higher above `sp`.
        let extra = match variadic {
            true => args.0.get(sig.params.len()..).ok_or(unsupported(inst, op, "missing named call arguments"))?,
            false => &[],
        };
        let area = self.place_varargs(inst, op, regs, blaze_lir::op::Values(extra), stacked.as_slice(), nsaa.end())?;
        self.load_callee(op, callee, area);
        self.call_row(self.here(), blocks);
        self.put(enc::blr(X16));
        if carry {
            // Capture before any frame adjustment. Closing the outgoing area
            // only writes SP, and far cell stores use X16, leaving X9 live.
            self.put(enc::cset(X9, Cond::Hs));
        }
        self.close_varargs(area);
        // Two integer returns are a pair in one cell (lib.rs, "Pairs"); 1..=4 float returns (an
        // AAPCS64 HFA in `v0..v3`) occupy consecutive cell words; one `i128` is the cell.
        let mut regs = Regs::new(isa.os);
        let mut off = 0u32;
        for (index, ret) in sig.rets.iter().enumerate() {
            if carry && index + 1 == sig.rets.len() {
                self.st_sp(X9, self.cell_of(inst) + off);
                break;
            }
            let ty = Ty(ret.ty);
            match regs.next(ty).ok_or(unsupported(inst, op, "a return past the registers"))? {
                Loc::X(reg) => {
                    if sig.rets.len() > 1 && !self.is_pair(result) {
                        return Err(unsupported(inst, op, "an integer return mixed with a non-integer return"));
                    }
                    let width = self.width(ty).ok_or(unsupported(inst, op, "a return wider than 64 bits"))?;
                    self.narrow(reg, width);
                    self.st_sp(reg, self.cell_of(inst) + off);
                    off += 8;
                }
                Loc::Pair(reg) if sig.rets.len() == 1 => {
                    self.st2(reg, reg + 1, inst);
                    off += 16;
                }
                Loc::V(v, w) => {
                    if sig.rets.len() > 1 && frame::float_compound_bytes(view, result).is_none() {
                        return Err(unsupported(inst, op, "a float return outside a homogeneous float aggregate"));
                    }
                    self.v_in_at(v, self.cell_of(inst) + off, w);
                    off += 8 * w.words();
                }
                Loc::Pair(_) => return Err(unsupported(inst, op, "an `i128` return beside another return")),
            }
        }
        if let Some((normal, _)) = blocks {
            self.invoke_normal(normal, next);
        }
        Ok(())
    }

    /// A `tail_call` or `tail_call_indirect`: loads all register arguments and the callee address
    /// into `x16` from the current frame, tears down the frame (`add sp, fp, #0; ldp fp, lr,
    /// [sp], #16`), and branches directly to `x16` (`br x16`) in O(1) stack space.
    /// Rejects `byval` because the outgoing copy would need to survive frame teardown.
    fn tail_call(&mut self, inst: usize, op: Op) -> Result<(), EmitError> {
        let view = self.view;
        let mut o = view.operands(inst);
        let callee = self.callee(inst, op, &mut o)?;
        let sig_id = o.sig();
        let args = o.values();
        let isa = self.isa;
        let Some(&sig_rec) = view.sigs.get(sig_id.index()) else {
            return Err(unsupported(inst, op, "a tail call whose signature index is out of range"));
        };
        let sig = view.sig(sig_id);
        let carry = check_sig(view, isa, sig).map_err(|why| unsupported(inst, op, why))?;
        check_return_widths(sig.rets).map_err(|why| unsupported(inst, op, why))?;
        let variadic = sig_rec.bits & SigRec::VARIADIC != 0;
        if variadic {
            return Err(unsupported(inst, op, "a variadic tail call"));
        }
        if args.len() != sig.params.len() {
            return Err(unsupported(inst, op, "arguments other than the signature's parameters"));
        }
        if carry != self.entry_carry
            || sig.rets.len() != self.sig.rets.len()
            || !sig.rets.iter().zip(self.sig.rets).all(|(a, b)| a.ty == b.ty && a.kind == b.kind && a.ext == b.ext)
        {
            return Err(unsupported(inst, op, "a tail call whose return signature differs from the caller"));
        }
        let mut regs = Regs::new(isa.os);
        let mut nsaa = stack::Nsaa::new(isa.os);
        let mut sret_arg: Option<Value> = None;
        let scratch = self.scratch;
        let mut reg_args = with alloc = scratch { scratch_vec(cap::Vec::<(Value, Loc, u32)>::with_capacity(args.len())) };
        let mut stacked_args = with alloc = scratch { scratch_vec(cap::Vec::<stack::StackedArg>::new()) };
        for (arg, param) in args.iter().zip(sig.params) {
            match ParamKind::from_byte(param.kind) {
                Some(ParamKind::Sret) => {
                    sret_arg = Some(arg);
                    continue;
                }
                // A caller-owned copy dies when we pop this frame. Forwarding the
                // source pointer instead would let the callee mutate the original.
                Some(ParamKind::Byval) => return Err(unsupported(inst, op, "byval tail call argument")),
                Some(ParamKind::Value) => {}
                None => return Err(unsupported(inst, op, "an unknown parameter kind")),
            }
            let sext = if Ext::from_byte(param.ext) == Some(Ext::Sext) {
                self.width_of(inst, op, arg)?
            } else {
                0
            };
            match regs.next(Ty(param.ty)) {
                Some(at) => with alloc = scratch { reg_args.0.push((arg, at, sext)); },
                None => {
                    let Some(slot) = nsaa.place(Ty(param.ty)) else {
                        return Err(unsupported(inst, op, "a stacked tail-call argument"));
                    };
                    with alloc = scratch { stacked_args.0.push(stack::StackedArg { value: arg, slot, sext, byval: None }); }
                }
            }
        }
        if !stacked_args.is_empty() && nsaa.end() > self.incoming_stack_bytes {
            return Err(unsupported(inst, op, "a stacked tail-call argument"));
        }
        // Write stacked tail-call arguments into the caller's incoming stacked parameter area
        // (`[fp + entry_sp + slot.at]`) BEFORE loading register arguments (`x0..x8`/`v0..v7`) or `x16`,
        // because every caller parameter was copied to its own cell in the prologue (`sp < fp`)
        // and `x9`/`FAR` are free here.
        for sarg in stacked_args.as_slice().iter() {
            let from_u32 = self.entry_sp
                .checked_add(sarg.slot.at)
                .ok_or(EmitError::TooLarge { what: "a stacked tail-call argument's offset" })?;
            let Ok(from) = i32::try_from(from_u32) else {
                return Err(EmitError::TooLarge { what: "a stacked tail-call argument's offset exceeds i32" });
            };
            let cell = self.cell_of(sarg.value.index());
            if sarg.slot.bytes == 16 {
                let from_hi = from
                    .checked_add(8)
                    .ok_or(EmitError::TooLarge { what: "a stacked tail-call argument's offset" })?;
                self.ld_sp(X9, cell);
                self.mem(false, Size::X, X9, FP, from);
                self.ld_sp(X9, cell + 8);
                self.mem(false, Size::X, X9, FP, from_hi);
            } else {
                let sz = match sarg.slot.bytes {
                    1 => Size::B,
                    2 => Size::H,
                    4 => Size::W,
                    _ => Size::X,
                };
                self.ld_sp(X9, cell);
                if sarg.sext != 0 {
                    self.widen_signed(X9, sarg.sext);
                }
                self.mem(false, sz, X9, FP, from);
            }
        }
        if let Some(arg) = sret_arg {
            self.ld(X8, arg);
        }
        for &(arg, at, sext) in reg_args.as_slice().iter() {
            match at {
                Loc::X(gpr) => {
                    self.ld(gpr, arg);
                    if sext != 0 {
                        self.widen_signed(gpr, sext);
                    }
                }
                Loc::Pair(gpr) => self.ld2(gpr, gpr + 1, arg),
                Loc::V(v, w) => self.v_out(v, arg, w),
            }
        }
        self.load_callee(op, callee, 0);
        self.put(enc::add_imm(SP, FP, 0, false));
        self.put(enc::ldp_post(FP, LR, SP, self.entry_sp as i32));
        self.put(enc::br(X16));
        Ok(())
    }

    /// `rd = ` the address of byte `off` of the frame's stretch for `byval` copies, two `add`s
    /// patched once the stretch's place is known.
    fn byval_addr(&mut self, rd: Reg, off: u32) {
        with alloc = self.scratch { self.byval_fixes.push((self.here(), rd, off)); }
        self.put(enc::add_imm(rd, SP, 0, true));
        self.put(enc::add_imm(rd, rd, 0, false));
    }

    /// Bound the whole region before forming any of its 32-bit offsets.
    fn code_end(&self, extra: usize) -> Result<usize, EmitError> {
        self.out.bytes.len().checked_add(extra)
            .filter(|&end| end <= idx(u32::MAX) / 2)
            .ok_or(EmitError::TooLarge { what: "the code (2 GiB)" })
    }

    /// Writes the frame's size (and its stack-probe tail, right after the last instruction:
    /// pass/probe.rs), then places the literal words and the data after the code and patches
    /// every field.
    fn finish(&mut self, frame_at: Option<u32>, most_align: u64) -> Result<(), EmitError> {
        self.code_end(0)?;
        if let Some(frame_at) = frame_at {
            // First: the tail is instructions, so it precedes every literal word and data row
            // (the record form counts `insts` from here on).
            self.place_frame(frame_at, most_align)?;
        }
        // The last island, after the last instruction and the tail: the short fields to the
        // literal words and the data after the code, when those may lie past their reach.
        self.reach_end()?;
        if let Some(error) = self.deferred.get() {
            return Err(error);
        }
        if self.in_record() {
            // The record form places no literal word (pass/sites.rs).
            return self.finish_record();
        }
        self.pad_to(8);
        let pool_bytes = self.out.fixups.len().checked_add(self.words.len())
            .and_then(|len| len.checked_mul(8))
            .ok_or(EmitError::TooLarge { what: "the literal pool" })?;
        let pool_end = self.code_end(pool_bytes)?;
        let literals_at = self.here();
        for (offset, fixup) in (literals_at..).step_by(8).zip(self.out.fixups.iter_mut()) {
            fixup.at = offset;
            self.out.bytes.extend_from_slice(&[0; 8]);
        }
        // The literal words' copies the islands placed, after the pool's (whose index is a
        // literal's `Label::Literal`).
        for &fixup in self.far.fixups.iter() {
            self.out.fixups.push(fixup);
        }
        let words_at = self.here();
        for (at, &to) in (words_at..).step_by(8).zip(self.words.iter()) {
            self.out.relocs.push(Reloc { at, to, addend: 0 });
        }
        self.out.bytes.resize(pool_end, 0);
        // Data rows, then the rows their relocations reach (the list grows as it is walked).
        let scratch = self.scratch;
        let mut data_at = with alloc = scratch { scratch_vec(cap::Vec::with_capacity(self.placed.len())) };
        // (word, index of the data row it reaches, addend), resolved once every row is placed.
        let mut inner = with alloc = scratch { scratch_vec(cap::Vec::<(u32, u32, i64)>::new()) };
        let mut at = 0;
        while let Some(&row) = self.placed.get(at) {
            let rec = self.view.datas.get(idx(row)).ok_or(EmitError::Data { row, why: "an unknown placed row" })?;
            if rec.align > MOST_DATA_ALIGN {
                return Err(EmitError::Data { row, why: DATA_ALIGN_PAST });
            }
            self.pad_to(8usize.max(1 << rec.align));
            self.code_end(idx(rec.bytes_len))?;
            let start = self.here();
            with alloc = scratch { data_at.0.push(start); }
            self.out.bytes.extend_from_slice(self.view.data_bytes_of(DataId(row)));
            for p in self.view.data_positions_of(DataId(row)) {
                if u64::from(p.offset) + 4 > u64::from(rec.bytes_len) {
                    return Err(EmitError::Data { row, why: "a source position past its row's end" });
                }
                let Some(field) = blaze_lir::PositionField::from_word(p.field) else {
                    return Err(EmitError::Data { row, why: "a source position of no known field" });
                };
                let at = start + p.offset;
                // Placement writes the field: the code's bytes there are zero whatever the row held.
                self.set(at, 0)?;
                self.out.positions.push(PositionFix { at, item: p.item_key(), site: p.site, field });
            }
            for r in self.view.data_relocs_of(DataId(row)) {
                if u64::from(r.offset) + 8 > u64::from(rec.bytes_len) {
                    return Err(EmitError::Data { row, why: "a relocation past its row's end" });
                }
                let word = start + r.offset;
                let target = self.view.reference(RefId(r.target));
                let to = match RefKind::from_word(target.kind) {
                    Some(RefKind::Static) => RelocTo::Static(target.place),
                    Some(RefKind::Vtable) => RelocTo::Vtable(target.place),
                    Some(RefKind::Data) => {
                        let index = self.place_data(target.place)?;
                        with alloc = scratch { inner.0.push((word, index, r.addend)); }
                        continue;
                    }
                    Some(RefKind::Func) => match self.via.get(idx(target.place)) {
                        Some(Via::Address) => RelocTo::Func(target.place),
                        // A function pointer to program code is its slot stub's address.
                        Some(Via::Slot) => RelocTo::SlotStub(target.place),
                        None => return Err(EmitError::NoVia { place: target.place }),
                    },
                    Some(RefKind::Tls) | None => {
                        return Err(EmitError::Data { row, why: "the address of a thread-local in data (it differs per thread)" });
                    }
                };
                self.out.relocs.push(Reloc { at: word, to, addend: r.addend });
            }
            at += 1;
        }
        for &(word, index, addend) in inner.as_slice().iter() {
            let &offset = data_at.as_slice().get(idx(index))
                .ok_or(EmitError::TooLarge { what: "an unknown data relocation target" })?;
            self.out.relocs.push(Reloc { at: word, to: RelocTo::Code(offset), addend });
        }
        self.settle(literals_at, words_at, data_at.as_slice())
    }

    /// Patches every field once everything after the instructions is placed: the literal words
    /// from `literals_at` and `words_at`, data row `i` of the placed at `data_at[i]` (the record
    /// form has no literal word and patches none). The frame's size was written by
    /// `place_frame`, first in `finish`.
    fn settle(&mut self, literals_at: u32, words_at: u32, data_at: &[u32]) -> Result<(), EmitError> {
        let too_far = EmitError::TooLarge { what: "a branch or PC-relative reference past its reach" };
        self.code_end(0)?;
        let scratch = self.scratch;
        let patches = with alloc = scratch {
            scratch_vec(blaze_own::replace_linear(&mut self.patches, cap::Vec::new()))
        };
        for patch in patches.as_slice().iter() {
            let to = match patch.to {
                Label::Block(block) => *self.block_at.get(idx(block)).filter(|&&at| at != NONE).ok_or(too_far)?,
                Label::Literal(index) => literals_at + 8 * index,
                Label::Data(index) => *data_at.get(idx(index)).ok_or(too_far)?,
                Label::Word(index) => words_at + 8 * index,
                Label::At(at) => at,
            };
            if patch.field == Field::Far32 {
                // The far own-data form: its two offset words after the `adr` (pass/reach.rs).
                let (lo, hi) = enc::far32_words(i64::from(to) - i64::from(patch.at)).ok_or(too_far)?;
                self.set(patch.at + 4, lo)?;
                self.set(patch.at + 8, hi)?;
                continue;
            }
            let word = patch
                .field
                .patch(self.word_at(patch.at)?, i64::from(to) - i64::from(patch.at))
                .ok_or(too_far)?;
            self.set(patch.at, word)?;
        }
        Ok(())
    }

    fn pad_to(&mut self, align: usize) {
        let len = self.out.bytes.len();
        let padding = len.wrapping_neg() & (align - 1);
        self.out.bytes.resize(len + padding, 0);
    }
}

const fn mask(width: u32) -> u64 {
    match width {
        64.. => u64::MAX,
        width => (1 << width) - 1,
    }
}

#[cfg(test)]
mod tests {
    use crate::test_support::{must_ok, must_ok_msg};

    fn assert_zeroed_before_load(view: super::View<'_>, inst: usize, reg: super::Reg, bytes: &[u8]) {
        use super::{SP, Size, ZR, enc, frame};

        let cells = must_ok(frame::layout_cells(view, blaze_own::testing::heap().alloc()));
        let slot = cells.cell_at.as_slice()[inst] / 8;
        let mut words = bytes.chunks_exact(4);
        assert!(words.any(|word| word == enc::str(Size::X, ZR, SP, slot).to_le_bytes()));
        assert!(words.any(|word| word == enc::ldr(Size::X, reg, SP, slot).to_le_bytes()));
    }

    #[test]
    fn uninit_byte_is_zero_padded_before_zext() {
        use super::{Flags, Op, Ty, X9};

        let func = crate::tests::one(&[], Ty::I64, |b, _| {
            let raw = b.uninit(Ty::I8);
            b.convert(Op::Zext, Flags::NONE, Ty::I64, raw)
        });
        let code = must_ok(crate::tests::emitted(func.view(), &[]));
        assert_zeroed_before_load(func.view(), 0, X9, &code.bytes);
    }

    #[test]
    fn half_freeze_clears_padding_before_bitcast_and_zext() {
        use super::{Flags, Op, Ty, X9, enc};

        let func = crate::tests::one(&[], Ty::I64, |b, _| {
            let raw = b.uninit(Ty::F16);
            let frozen = b.unary(Op::Freeze, Flags::NONE, raw);
            let bits = b.convert(Op::Bitcast, Flags::NONE, Ty::I16, frozen);
            b.convert(Op::Zext, Flags::NONE, Ty::I64, bits)
        });
        let code = must_ok(crate::tests::emitted(func.view(), &[]));
        assert_zeroed_before_load(func.view(), 0, X9, &code.bytes);
        assert!(code.bytes.chunks_exact(4).any(|word| word == enc::zext(X9, X9, 16).to_le_bytes()));
    }

    #[test]
    fn inline_memset_replicates_a_zero_padded_uninit_byte() {
        use super::{Flags, Op, Ty, X10, X11, enc};
        use blaze_lir::builder::MemAttrs;

        let func = crate::tests::one(&[Ty::PTR], Ty::PTR, |b, args| {
            let byte = b.uninit(Ty::I8);
            let len = b.iconst(Ty::I64, 2);
            b.bulk(Op::Memset, Flags::NONE, args[0], byte, len, MemAttrs::default());
            args[0]
        });
        let code = must_ok(crate::tests::emitted(func.view(), &[]));
        assert_zeroed_before_load(func.view(), 1, X10, &code.bytes);
        assert!(code.bytes.chunks_exact(4).any(|word| word == enc::mul(enc::X13, X10, X11).to_le_bytes()));
    }

    #[test]
    fn freeze_clears_padding_before_zero_extension() {
        use super::{Flags, Op, Ty, X9, enc};

        let func = crate::tests::one(&[], Ty::I64, |b, _| {
            let raw = b.uninit(Ty::I8);
            let frozen = b.unary(Op::Freeze, Flags::NONE, raw);
            b.convert(Op::Zext, Flags::NONE, Ty::I64, frozen)
        });
        let code = must_ok(crate::tests::emitted(func.view(), &[]));
        assert!(code.bytes.chunks_exact(4).any(|word| word == enc::zext(X9, X9, 8).to_le_bytes()));
    }

    #[test]
    fn byval_refuses_overflow_in_padding_and_payload() {
        use super::{EmitError, byval_range};

        assert_eq!(byval_range(1, 3, 4), Ok(16..19));
        assert!(matches!(byval_range(u32::MAX - 7, 1, 4), Err(EmitError::TooLarge { .. })));
        assert!(matches!(byval_range(u32::MAX - 15, 16, 4), Err(EmitError::TooLarge { .. })));
    }

    #[test]
    fn byval_frame_counts_cells_before_the_copy() {
        use super::{Conv, EmitError, Flags, ParamKind, RefKind, Ty, Via};
        use blaze_lir::builder::{Facts, Param, Variadic};

        let func = crate::tests::one(&[Ty::PTR], Ty::I64, |b, args| {
            let size = must_ok(u32::try_from(super::FRAME_LIMIT)) - 16;
            let copy = Param {
                kind: ParamKind::Byval,
                facts: Facts { deref: 0, size, range: None, align: 4, bits: 0 },
                ..Param::of(Ty::PTR)
            };
            let sig = b.sig(Conv::C, Variadic::No, &[copy], &[Param::of(Ty::I64)]);
            let callee = b.reference(RefKind::Func, 0);
            b.call(Flags::NONE, callee, sig, args)
        });
        assert!(matches!(
            crate::tests::emitted(func.view(), &[Via::Address]),
            Err(EmitError::TooLarge { .. })
        ));
    }

    #[test]
    fn literal_and_relocation_pools_preserve_first_use_across_alias_rows() {
        use super::{Flags, Op, RefKind, RelocTo, Ty, Via};

        let mut func = crate::tests::one(&[], Ty::I64, |b, _| {
            let mut bits = b.iconst(Ty::I64, 0);
            for place in [1, 0, 2, 0] {
                let f = b.reference(RefKind::Func, place);
                let s = b.reference(RefKind::Static, place);
                let v = b.reference(RefKind::Vtable, place);
                for ptr in [b.func_addr(f), b.data_addr(s), b.data_addr(v)] {
                    let addr = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, ptr);
                    bits = b.binary(Op::Xor, Flags::NONE, bits, addr);
                }
            }
            bits
        });
        // The builder interns identical references. A verified view can also have
        // distinct reference rows for the same place.
        for row in func.refs.iter_mut() {
            if row.place == 2 {
                row.place = 1;
            }
        }
        let code = must_ok(crate::tests::emitted(func.view(), &[Via::Address; 2]));
        assert!(code.fixups.iter().map(|f| f.place).eq([1, 0]));
        assert!(code.relocs.iter().map(|r| r.to).eq([
            RelocTo::Static(1), RelocTo::Vtable(1), RelocTo::Static(0), RelocTo::Vtable(0),
        ]));
    }

    #[test]
    fn back_edge_reads_both_sources_before_overwriting_either() {
        use super::{Block, Flags, IntCond, Ty, enc::{self, SP, Size, X9}, frame};
        use blaze_lir::func::BlockKind;

        let func = crate::tests::one(&[Ty::I64, Ty::I64], Ty::I64, |b, args| {
            let head = b.create_block(BlockKind::Normal);
            let exit = b.create_block(BlockKind::Normal);
            b.jump((head, args));
            b.begin(head);
            let x = b.param(Ty::I64);
            let y = b.param(Ty::I64);
            let swap = b.icmp(IntCond::Ult, x, y);
            b.br(Flags::NONE, swap, (head, &[y, x]), (exit, &[]));
            b.begin(exit);
            x
        });
        let view = func.view();
        let cells = must_ok(frame::layout_cells(view, blaze_own::testing::heap().alloc()));
        let first = view.params(Block(1)).start;
        let x = cells.cell_at.as_slice()[first] / 8;
        let y = cells.cell_at.as_slice()[first + 1] / 8;
        let tmp = must_ok(u32::try_from(cells.end / 8));
        let load = |i| enc::ldr(Size::X, X9, SP, i);
        let store = |i| enc::str(Size::X, X9, SP, i);
        let moves = [
            load(y), store(tmp), load(x), store(tmp + 1),
            load(tmp), store(x), load(tmp + 1), store(y),
        ];
        let code = must_ok(crate::tests::emitted(view, &[]));
        assert!(code.bytes.windows(4 * moves.len()).step_by(4).any(|window| {
            window.chunks_exact(4).zip(moves).all(|(bytes, word)| bytes == word.to_le_bytes())
        }));
    }

    #[test]
    fn x7_padding_keeps_both_pair_words_and_tail_on_the_stack() {
        use super::{Conv, Flags, Loc, RefKind, Regs, Ty, Via, stack};
        use blaze_lir::builder::{Param, Variadic};
        use crate::{Isa, Os, enc::{self, FP, SP, Size, X9}, tests};

        // Forward the lowered C signature so one body exercises entry and call placement.
        // a0..a6, the explicit x7 pad, Pair.a, Pair.b, tail.
        let params = [Ty::I64; 11];
        let func = tests::one(&params, Ty::I64, |b, args| {
            let sig = b.sig(Conv::C, Variadic::No, &params.map(Param::of), &[Param::of(Ty::I64)]);
            let callee = b.reference(RefKind::Func, 0);
            b.call(Flags::NONE, callee, sig, args)
        });
        for os in [Os::Linux, Os::MacOs] {
            let mut regs = Regs::new(os);
            let mut nsaa = stack::Nsaa::new(os);
            for x in 0..7 {
                assert_eq!(regs.next(params[x]), Some(Loc::X(must_ok(u32::try_from(x)))));
            }
            assert_eq!(regs.next(params[7]), Some(Loc::X(7)));

            let via = &[Via::Address];
            let code = must_ok_msg(if os == tests::HOST_OS {
                tests::emitted(func.view(), via)
            } else {
                tests::emitted_for(func.view(), via, Isa { os, ..tests::ISA })
            }, "emit the padded pair forwarder");
            let words = code.bytes.chunks_exact(4).map(|w| u32::from_le_bytes([w[0], w[1], w[2], w[3]]));
            let mut incoming = words.clone();
            let mut outgoing = words;
            // Three slots round up to 32 bytes. Ignore stores to local cells before the call area opens.
            assert!(outgoing.any(|w| w == enc::sub_imm(SP, SP, 32, false)));
            for (ty, at) in params[8..].iter().zip([0, 8, 16]) {
                assert_eq!(regs.next(*ty), None);
                assert_eq!(nsaa.place(*ty), Some(stack::Stacked { at, bytes: 8 }));
                assert!(incoming.any(|w| w == enc::ldur(Size::X, X9, FP, 16 + at.cast_signed())));
                assert!(outgoing.any(|w| w == enc::str(Size::X, X9, SP, at / 8)));
            }
            assert_eq!(nsaa.end(), 24);
        }
    }

    #[test]
    fn blaze_result_forwards_carry_without_copying_the_cold_payload() {
        use super::{Cond, Conv, FP, Flags, LR, RefKind, SP, Ty, Via, X9, X16, enc};
        use blaze_lir::{BlockKind, Builder, Full, builder::{Param, Variadic}};

        let tag = Param::of(Ty::I1);
        let pair = [Param::of(Ty::I32), tag];
        for returns in [&[tag][..], &pair[..]] {
            let emit = |bytes| {
                let alloc = blaze_own::testing::heap().alloc();
                let mut b = Builder::<blaze_own::Alloc<'static>, Full>::new_in(64, alloc);
                let mut slot = Param::of(Ty::PTR);
                slot.facts.deref = bytes;
                let sig = b.sig(Conv::BlazeResult, Variadic::No, &[slot], returns);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let ptr = b.param(Ty::PTR);
                let callee = b.reference(RefKind::Func, 0);
                let result = b.call(Flags::NONE, callee, sig, &[ptr]);
                if returns.len() == 1 {
                    b.ret(&[result]);
                } else {
                    let ok = b.project(result, 0);
                    let err = b.project(result, 1);
                    b.ret(&[ok, err]);
                }
                let func = must_ok(b.finish_checked());
                must_ok(crate::tests::emitted(func.view(), &[Via::Address]))
            };
            let small = emit(8);
            let large = emit(65536);
            assert_eq!(small.bytes.as_slice(), large.bytes.as_slice());
            let mut words = large.bytes.chunks_exact(4);
            assert!(words.any(|word| word == enc::blr(X16).to_le_bytes()));
            assert_eq!(words.next(), Some(enc::cset(X9, Cond::Hs).to_le_bytes().as_slice()));
            assert!(words.any(|word| word == enc::cmp_imm(X9, 1).to_le_bytes()));
            for op in [enc::add_imm(SP, FP, 0, false), enc::ldp_post(FP, LR, SP, 16), enc::ret()] {
                assert_eq!(words.next(), Some(op.to_le_bytes().as_slice()));
            }
        }
    }

    #[test]
    fn mixed_float_definition_is_refused_at_return() {
        assert_refused_return(super::Ty::F32, super::Ty::F64);
    }

    #[test]
    fn mixed_integer_float_definition_is_refused_at_return() {
        for ty in [super::Ty::I64, super::Ty::I128, super::Ty::PTR] {
            assert_refused_return(ty, super::Ty::F64);
            assert_refused_return(super::Ty::F64, ty);
        }
    }

    fn assert_refused_return(first: super::Ty, second: super::Ty) {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = blaze_lir::Builder::<blaze_own::Alloc<'static>, blaze_lir::Full>::new_in(64, alloc);
        let params = [first, second].map(blaze_lir::builder::Param::of);
        let sig = b.sig(super::Conv::C, blaze_lir::builder::Variadic::No, &params, &params);
        b.set_signature(sig);
        let entry = b.create_block(blaze_lir::func::BlockKind::Normal);
        b.begin(entry);
        let a = b.param(first);
        let other = b.param(second);
        b.ret(&[a, other]);
        let func = must_ok_msg(b.finish_checked(), "mixed LIR returns");
        assert!(matches!(
            crate::tests::emitted(func.view(), &[]),
            Err(super::EmitError::Unsupported { inst: 2, op: super::Op::Return, .. })
        ));
    }

    #[test]
    fn mixed_float_call_is_refused_before_quad_store() {
        let func = crate::tests::one(&[], super::Ty::F128, |b, _| {
            let rets = [
                blaze_lir::builder::Param::of(super::Ty::F64),
                blaze_lir::builder::Param::of(super::Ty::F128),
            ];
            let sig = b.sig(super::Conv::C, blaze_lir::builder::Variadic::No, &[], &rets);
            let callee = b.reference(super::RefKind::Func, 0);
            let pair = b.call(super::Flags::NONE, callee, sig, &[]);
            b.project(pair, 1)
        });
        assert!(matches!(
            crate::tests::emitted(func.view(), &[super::Via::Address]),
            Err(super::EmitError::Unsupported { op: super::Op::Call, .. })
        ));
    }
}
