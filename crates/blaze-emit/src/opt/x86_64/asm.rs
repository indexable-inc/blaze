//! `asm`: one x86-64 `asm!` block (blaze-lir func.rs `AsmRec`; the builders make it), lowered
//! by the x86-64 emitter itself (x86-64 has no Reference tier; pass/asm.rs is the AArch64
//! model this follows).
//!
//! The allocator treats the block as a call (x86_64.rs, `call_pos`): a value live across it is
//! in a callee-saved register (`rbx`, `r12`..`r15`) or a spill slot, never in a caller-saved
//! register or an `xmm`. So the block owns every caller-saved general register while it runs,
//! which is also what any `clobber_abi` (System V or Win64: both clobber a subset of System V's
//! caller-saved set) asks, and no flag is live across it, which honours a block without
//! `preserves_flags`. A block without `nostack` may push: the frame keeps `rsp` 16-aligned at
//! the block as at a call (a function with a block has the frame).
//!
//! 1. Each operand gets a register: an explicit one (`in("eax") a`) as named, then each class
//!    operand the first register of its class's pool that no operand has. `rbx`, `rbp`,
//!    `rsp` and `r12`..`r15` are refused as explicit operands by name (`rbx`, `rbp` and `rsp`
//!    rustc refuses too; `r12`..`r15` are callee-saved and the prologue does not save them for
//!    the block). An input and a `lateout` may share an explicit register, as the Reference
//!    allows; two inputs or two outputs may not, nor an `out` (written before the inputs are
//!    all read) and an input.
//! 2. Inputs (`in`, `inout`, `inlateout`) are moved to their registers: first the ones already
//!    in general registers, as one parallel move (cycles broken by `xchg`, so no scratch
//!    register is needed), then the ones in spill slots, `xmm` registers (`movq`) and
//!    constants or slot addresses, which read no general register.
//! 3. The template is rendered (each placeholder as its register's name under its modifier:
//!    `reg`/`reg_abcd`: none or `r` 64-bit, `e` 32, `x` 16, `l` 8; `reg_byte`: none) and
//!    assembled (asm/assemble.rs).
//! 4. Outputs are narrowed to their type's width (the register's upper bits are unspecified,
//!    as a call's narrow result) and moved to the result's location: one output to the
//!    value's own, two or more to one spill slot each (the value's `AsmSpill` slots, a member
//!    per slot), which each `project` reads.
//!
//! Refused by name: AT&T syntax, `may_unwind`, `label` operands (`asm_br`), vector and mask
//! register classes and `xmm` registers as `asm!` operands, a placeholder naming an
//! explicit-register operand, the `h` modifier, and any instruction the assembler has not.
//! `#[unsafe(naked)]` functions with `naked_asm!` (including `const` and `sym` operands) are
//! lowered directly by [`emit_naked`] with zero prologue/epilogue.

mod assemble;

use blaze_code::record::Space;
use blaze_lir::{
    Op, Ty, View,
    func::{AsmOperandKind, AsmPieceRec, AsmRec, RefId, RefKind},
};
use blaze_own::{Alloc, cap};
use core::num::NonZeroU8;
use crate::pass::scratch_vec;
use blaze_tier::{Emitted, Names, Outside, Reloc, RelocKind, TierError};

use super::super::CallMode;
use super::super::enc_x64::{self as x64, R8, R9, R10, R11, R12, R15, RAX, RBP, RBX, RCX, RDI, RDX, RSI, RSP, XReg};
use super::{
    TIER, X64EmitCtx, X64Loc, at_loc, at_u32, is_fp_ty, is_supported_x64_scalar, resolve_x64_outside, spill_off,
    to_idx, ty_at, u32_of,
};

/// Collected while encoding, so comments, immediate bytes and symbol names cannot
/// masquerade as instructions. Union across blocks before touching the name table.
#[derive(Clone, Copy, Default)]
pub(super) struct AsmEffects(u8);

impl AsmEffects {
    const RDTSC: u8 = 1;
    const RDTSCP: u8 = 2;
    const RDRAND: u8 = 4;
    const RDSEED: u8 = 8;
    const SYSCALL: u8 = 16;
    const OPAQUE: u8 = 32;
    const XGETBV: u8 = 64;

    pub(super) fn merge(&mut self, block: Self) {
        self.0 |= block.0;
    }

    pub(super) fn read_xstate(&mut self) {
        self.0 |= Self::XGETBV;
    }

    /// The purity walk reads all targets. No relocation or word references these
    /// weak names, so they impose no imports on the exported program.
    pub(super) fn record(self, out: &mut Emitted<'_>) {
        if self.0 == 0 {
            return;
        }
        for (bit, name) in [
            (Self::RDTSC, "__blaze_x86_64_rdtsc"),
            (Self::RDTSCP, "__blaze_x86_64_rdtscp"),
            (Self::RDRAND, "__blaze_x86_64_rdrand"),
            (Self::RDSEED, "__blaze_x86_64_rdseed"),
            (Self::SYSCALL, "__blaze_x86_64_syscall"),
            (Self::OPAQUE, "__blaze_x86_64_impure_asm"),
            (Self::XGETBV, "__blaze_x86_64_xgetbv"),
        ] {
            if self.0 & bit != 0 {
                out.weak_outside(name);
            }
        }
    }
}

/// The most operands one block may have here: one general register each.
const OPERANDS_MOST: usize = 16;
const _: () = assert!(OPERANDS_MOST <= 255);

/// The registers a `reg` (or `reg_byte`) operand takes, in order: the caller-saved ones.
const REG_POOL: [XReg; 9] = [RAX, RCX, RDX, RSI, RDI, R8, R9, R10, R11];

/// The registers a `reg_abcd` operand takes: `rax`..`rdx` without `rbx`.
const ABCD_POOL: [XReg; 3] = [RAX, RCX, RDX];

/// A register class.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Class {
    Reg,
    Abcd,
    Byte,
}

/// One operand, placed.
#[derive(Clone, Copy, Debug)]
struct Placed {
    /// The value it takes in, for `in`, `inout` and `inlateout`.
    input: Option<u32>,
    reg: XReg,
    /// A class operand's class (a placeholder may name it); `None` for an explicit register or `sym`.
    class: Option<Class>,
    /// One-based index into `Block::syms` for a `sym` operand.
    sym: Option<NonZeroU8>,
    /// One-based result member for `out`, `lateout`, `inout` and `inlateout`.
    member: Option<NonZeroU8>,
}

#[cfg(not(mblaze))]
const _: () = assert!(core::mem::size_of::<Placed>() == 12);

/// A block's operands, placed, in operand order, and how many outputs it has.
struct Block {
    placed: [Option<Placed>; OPERANDS_MOST],
    /// Only the prefix ending at `sym_count` contains valid references.
    syms: [RefId; OPERANDS_MOST],
    sym_count: u8,
    outputs: u8,
    pure: bool,
}

#[cfg(not(mblaze))]
const _: () = assert!(core::mem::size_of::<Option<Placed>>() == 12);
#[cfg(not(mblaze))]
const _: () = assert!(core::mem::size_of::<Block>() <= 260);

/// The register explicit operand `name` names, or why it is refused.
fn explicit(name: &[u8]) -> Result<XReg, &'static str> {
    if [b"xmm".as_slice(), b"ymm", b"zmm", b"k"].iter().any(|p| name.starts_with(p)) {
        return Err("a vector or mask register as an x86-64 `asm!` operand (the x86-64 assembler takes general registers only)");
    }
    let g = assemble::gpr(name).ok_or("a register name the x86-64 `asm!` rules have not")?;
    match g.reg {
        RBX => Err("`rbx` as an x86-64 `asm!` operand (LLVM reserves it; rustc refuses it)"),
        RSP | RBP => Err("the stack or frame pointer as an x86-64 `asm!` operand"),
        R12..=R15 => Err("a callee-saved register `r12`..`r15` as an x86-64 `asm!` operand (the prologue does not save it for the block)"),
        reg => Ok(reg),
    }
}

/// Class `name`, or why it is refused.
fn class(name: &[u8]) -> Result<Class, &'static str> {
    match name {
        b"reg" => Ok(Class::Reg),
        b"reg_abcd" => Ok(Class::Abcd),
        b"reg_byte" => Ok(Class::Byte),
        b"xmm_reg" | b"ymm_reg" | b"zmm_reg" | b"kreg" | b"kreg0" | b"x87_reg" | b"mmx_reg" | b"tmm_reg" => {
            Err("a vector, mask or x87 register class as an x86-64 `asm!` operand (the x86-64 assembler takes general registers only)")
        }
        _ => Err("an `asm!` register class x86-64 has not"),
    }
}

/// The type of member `k` of `asm` instruction `inst`'s result of `outputs` outputs.
fn member_ty(view: &View<'_>, inst: usize, k: u8, outputs: u8) -> Option<Ty> {
    let ty = ty_at(view.tys, inst);
    match outputs {
        0 => None,
        1 => (k == 0).then_some(ty),
        _ => view.members(ty).get(usize::from(k)).map(|&t| Ty(t)),
    }
}

/// Whether `ty` fits one general register (an integer of at most 64 bits, a pointer, an `f32`
/// or `f64`).
fn fits_gpr(ty: Ty) -> bool {
    ty != Ty::NONE && is_supported_x64_scalar(ty)
}

/// Places `asm` instruction `inst`'s operands (step 1), checking its options and types.
fn place(view: &View<'_>, inst: usize, allow_naked: bool) -> Result<Block, &'static str> {
    let mut o = view.operands(inst);
    let id = o.asm();
    let inputs = o.values();
    let rec = view.asms.get(id.index()).ok_or("an `asm` past the function's `asm!` blocks")?;
    if rec.options & AsmRec::ATT_SYNTAX != 0 {
        return Err("an AT&T-syntax x86-64 `asm!` (`options(att_syntax)`; the assembler reads Intel syntax)");
    }
    if rec.options & AsmRec::MAY_UNWIND != 0 {
        return Err("an x86-64 `asm!` with `options(may_unwind)` (the block gets no unwind row)");
    }
    if rec.options & AsmRec::NAKED != 0 && !allow_naked {
        return Err("a naked x86-64 `asm!` outside a `#[unsafe(naked)]` function");
    }
    let operands = view.asm_operands_of(id);
    if operands.len() > OPERANDS_MOST {
        return Err("an x86-64 `asm!` block of more than 16 operands");
    }
    let mut block = Block {
        pure: rec.options & AsmRec::PURE != 0,
        placed: [None; OPERANDS_MOST],
        syms: [RefId(0); OPERANDS_MOST],
        sym_count: 0,
        outputs: 0,
    };
    let (mut in_used, mut out_used) = (0u32, 0u32);
    let mut next_input = 0usize;
    for (i, rec) in operands.iter().enumerate() {
        let kind = AsmOperandKind::from_byte(rec.kind).ok_or("an `asm!` operand of no known kind")?;
        let (reserve_input, reserve_output) = match kind {
            AsmOperandKind::Sym => {
                let ref_id = RefId(rec.aux);
                let ref_rec = view.refs.get(ref_id.index()).ok_or("a `sym` operand past the function's references")?;
                if RefKind::from_word(ref_rec.kind) != Some(RefKind::Func) {
                    return Err("a non-function `sym` operand of an x86-64 `asm!`");
                }
                let sym_slot = block
                    .syms
                    .get_mut(usize::from(block.sym_count))
                    .ok_or("too many `sym` operands in an x86-64 `asm!` block")?;
                *sym_slot = ref_id;
                block.sym_count += 1;
                let slot = block.placed.get_mut(i).ok_or("an `asm!` operand past the block's operands")?;
                *slot = Some(Placed { reg: u8::MAX, class: None, sym: NonZeroU8::new(block.sym_count), input: None, member: None });
                continue;
            }
            AsmOperandKind::Label => return Err("a `label` operand of an x86-64 `asm!`"),
            AsmOperandKind::In => (true, false),
            AsmOperandKind::LateOut => (false, true),
            // An early output also conflicts with every input.
            AsmOperandKind::Out | AsmOperandKind::InOut | AsmOperandKind::InLateOut => (true, true),
        };
        if allow_naked {
            return Err("a register operand in a naked x86-64 `asm!`");
        }
        let input = match kind.takes() {
            true => {
                let v = inputs.0.get(next_input).copied().ok_or("an `asm` with fewer inputs than its block's input operands")?;
                next_input += 1;
                if !fits_gpr(ty_at(view.tys, to_idx(v))) {
                    return Err("an x86-64 `asm!` input of a type no general register holds (a vector or a 128-bit value)");
                }
                Some(v)
            }
            false => None,
        };
        let member = match kind.gives() {
            true => {
                block.outputs += 1;
                NonZeroU8::new(block.outputs)
            }
            false => None,
        };
        let name = view.asm_str(rec.reg_first, rec.reg_len);
        let slot = block.placed.get_mut(i).ok_or("an `asm!` operand past the block's operands")?;
        if rec.class != 0 {
            *slot = Some(Placed { reg: u8::MAX, class: Some(class(name)?), sym: None, input, member });
            continue;
        }
        let reg = explicit(name)?;
        let bit = 1u32 << reg;
        let ins = if reserve_input { bit } else { 0 };
        let outs = if reserve_output { bit } else { 0 };
        if in_used & ins != 0 || out_used & outs != 0 {
            return Err("two x86-64 `asm!` operands in one explicit register");
        }
        in_used |= ins;
        out_used |= outs;
        *slot = Some(Placed { reg, class: None, sym: None, input, member });
    }
    if next_input != inputs.len() {
        return Err("an `asm` with more inputs than its block's input operands");
    }
    for k in 0..block.outputs {
        if !member_ty(view, inst, k, block.outputs).is_some_and(fits_gpr) {
            return Err("an x86-64 `asm!` output of a type no general register holds (a vector or a 128-bit value)");
        }
    }
    if block.outputs == 0 && ty_at(view.tys, inst) != Ty::NONE {
        return Err("an `asm` with a result and no output operand");
    }
    // ABCD_POOL is a subset of REG_POOL. Give it first pick without moving operands.
    let mut used = in_used | out_used;
    for abcd in [true, false] {
        let pool: &[XReg] = if abcd { &ABCD_POOL } else { &REG_POOL };
        let mut cursor = 0usize;
        'operand: for p in block.placed.iter_mut().flatten() {
            let constrained = match p.class {
                Some(Class::Abcd) => true,
                Some(Class::Reg | Class::Byte) => false,
                None => continue,
            };
            if constrained != abcd {
                continue;
            }
            while let Some(&r) = pool.get(cursor) {
                cursor += 1;
                if used & (1 << r) == 0 {
                    used |= 1 << r;
                    p.reg = r;
                    continue 'operand;
                }
            }
            return Err("an x86-64 `asm!` block of more class operands than the class has free registers");
        }
    }
    Ok(block)
}

/// Placeholder `p`'s register name under template modifier `modifier` (0 for none).
fn render(p: Placed, modifier: u32) -> Result<&'static str, &'static str> {
    let class = p.class.ok_or("a placeholder naming an explicit-register operand of an x86-64 `asm!`")?;
    let bits = match class {
        Class::Byte if modifier == 0 => 8,
        Class::Byte => return Err("a template modifier on a `reg_byte` operand of an x86-64 `asm!`"),
        Class::Reg | Class::Abcd => match char::from_u32(modifier) {
            Some('\0' | 'r') => 64,
            Some('e') => 32,
            Some('x') => 16,
            Some('l') => 8,
            Some('h') => return Err("the `h` template modifier (a high-byte register) in an x86-64 `asm!`"),
            Some(_) | None => return Err("a template modifier the x86-64 `reg` class has not (`r`, `e`, `x`, `l`)"),
        },
    };
    assemble::name(p.reg, bits).ok_or("an x86-64 register with no name at its width")
}

fn refused(inst: usize, what: &'static str) -> TierError {
    TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what }
}

/// The source and member number of an inline assembly projection.
fn projection(view: &View<'_>, inst: usize) -> Option<(usize, u32)> {
    if view.op(inst) != Op::Project {
        return None;
    }
    let at = to_idx(at_u32(view.data, inst));
    let src = to_idx(at_u32(view.extra, at));
    (view.op(src) == Op::Asm).then_some((src, at_u32(view.extra, at + 1)))
}

/// The subset check (x86_64.rs `check_x64_subset`) of `asm` instruction `inst` and of a
/// `project` of one; `None` for any other instruction.
pub(super) fn check(view: &View<'_>, inst: usize) -> Option<Result<(), TierError>> {
    if view.op(inst) == Op::Asm {
        return Some(place(view, inst, false).map(|_| ()).map_err(|why| refused(inst, why)));
    }
    let (src, member) = projection(view, inst)?;
    let members = view.members(ty_at(view.tys, src)).len();
    Some(match members >= 2 && to_idx(member) < members {
        true => Ok(()),
        false => Err(refused(inst, "an x86-64 `project` of an `asm` that is not one of its two or more outputs")),
    })
}

/// Reserve one contiguous slot per output of a multi-output `asm`.
/// These slots stay outside the reusable spill pools.
pub(super) fn member_slots(view: &View<'_>, inst: usize, num_spills: &mut u32) -> Option<X64Loc> {
    if view.op(inst) != Op::Asm {
        return None;
    }
    let n = view.members(ty_at(view.tys, inst)).len();
    if n < 2 {
        return None;
    }
    let at = X64Loc::AsmSpill(*num_spills);
    *num_spills += u32_of(n);
    Some(at)
}

/// Renders an `asm!` template into `text` (substituting register names and `$symN` placeholders)
/// and assembles it onto `code`, emitting relocations into `out` for any `sym` call/jump sites.
fn render_and_assemble<'a>(
    view: &View<'_>,
    names: &dyn Names,
    call_mode: CallMode,
    out: &mut Emitted<'a>,
    code: &mut cap::Vec<u8>,
    inst: usize,
    block: &Block,
) -> Result<AsmEffects, TierError> using alloc: Alloc<'a> {
    let mut text = scratch_vec(cap::Vec::new());
    let id = view.operands(inst).asm();
    for piece in view.asm_pieces_of(id) {
        match piece.kind {
            AsmPieceRec::TEXT => text.0.extend_from_slice(view.asm_str(piece.a, piece.b)),
            AsmPieceRec::OPERAND => {
                let p = block
                    .placed
                    .get(to_idx(piece.a))
                    .copied()
                    .flatten()
                    .ok_or(refused(inst, "an `asm!` placeholder past its operands"))?;
                if let Some(sym_idx) = p.sym {
                    if piece.b != 0 {
                        return Err(refused(inst, "a template modifier on a `sym` operand of an x86-64 `asm!`"));
                    }
                    text.0.extend_from_slice(b"$sym");
                    let mut digits = [0u8; 3];
                    let mut nd = 0usize;
                    let mut v = sym_idx.get() - 1;
                    loop {
                        let slot = digits.get_mut(nd).ok_or(refused(inst, "an oversized x86-64 `sym` index"))?;
                        *slot = b'0' + v % 10;
                        nd += 1;
                        v /= 10;
                        if v == 0 {
                            break;
                        }
                    }
                    if let Some(written) = digits.get(..nd) {
                        for &d in written.iter().rev() {
                            text.0.push(d);
                        }
                    }
                    continue;
                }
                text.0.extend_from_slice(render(p, piece.b).map_err(|why| refused(inst, why))?.as_bytes());
            }
            _ => return Err(refused(inst, "an `asm!` template piece of no known kind")),
        }
    }
    let got_mode = call_mode == CallMode::GotSlot;
    let mut sym_sites = scratch_vec(cap::Vec::new());
    let mut effects = assemble::assemble(text.as_slice(), got_mode, &mut (code, alloc), &mut sym_sites.0)
        .map_err(|why| refused(inst, why))?;
    // A specific reason takes precedence even when the author claimed purity.
    if !block.pure && effects.0 == 0 {
        effects.0 = AsmEffects::OPAQUE;
    }
    let reloc_kind = if got_mode { RelocKind::GotPc32 } else { RelocKind::Pc32 };
    for site in sym_sites.as_slice() {
        let ref_id = block
            .syms
            .get(..usize::from(block.sym_count))
            .and_then(|syms| syms.get(to_idx(site.sym)))
            .copied()
            .ok_or(refused(inst, "a `$sym` reference past the `asm!` block's `sym` operands"))?;
        let rec = view.reference(ref_id);
        let target = resolve_x64_outside(names, Outside::Func(rec.place), Space::Func, true, out, inst)?;
        out.relocs.push(Reloc {
            at: site.disp_at,
            in_relro: false,
            kind: reloc_kind,
            target,
            addend: -4,
        });
    }
    Ok(effects)
}

/// Emits one `naked_asm!` instruction inside a `#[unsafe(naked)]` x86-64 function (zero prologue/epilogue).
pub(super) fn emit_naked<'a>(
    view: &View<'_>,
    names: &dyn Names,
    call_mode: CallMode,
    out: &mut Emitted<'a>,
    code: &mut cap::Vec<u8>,
    inst: usize,
) -> Result<AsmEffects, TierError> using alloc: Alloc<'a> {
    let block = place(view, inst, true).map_err(|why| refused(inst, why))?;
    render_and_assemble(view, names, call_mode, out, code, inst, &block)
}

/// Emits `asm` instruction `inst`, or a `project` of one: `true` when `inst` was one of them.
pub(super) fn emit<'a>(
    ctx: &mut X64EmitCtx<'_, 'a>,
    out: &mut Emitted<'a>,
    code: &mut cap::Vec<u8>,
    inst: usize,
) -> Result<bool, TierError> using alloc: Alloc<'a> {
    let view = &ctx.view;
    if view.op(inst) != Op::Asm {
        let Some((src, member)) = projection(view, inst) else { return Ok(false) };
        project(ctx, code, inst, src, member)?;
        return Ok(true);
    }
    let block = place(view, inst, false).map_err(|why| refused(inst, why))?;

    // 2. Inputs: general registers as one parallel move, then the rest.
    let mut moves = [(0u8, 0u8); OPERANDS_MOST];
    let mut n = 0usize;
    for p in block.placed.iter().flatten() {
        let Some(v) = p.input else { continue };
        if let X64Loc::Gpr(r) = at_loc(ctx.loc_of, to_idx(v)) {
            *moves.get_mut(n).ok_or(refused(inst, "too many x86-64 input moves"))? = (p.reg, r);
            n += 1;
        }
    }
    let inputs = moves.get(..n).ok_or(refused(inst, "invalid x86-64 input move count"))?;
    parallel_move(&mut (&mut *code, alloc), inputs).map_err(|why| refused(inst, why))?;
    for p in block.placed.iter().flatten() {
        let Some(v) = p.input else { continue };
        match at_loc(ctx.loc_of, to_idx(v)) {
            X64Loc::Gpr(_) => {}
            X64Loc::GprSpill(s) | X64Loc::XmmSpill(s) => {
                x64::load_disp(&mut (&mut *code, alloc), 8, p.reg, RSP, spill_off(ctx.spill_base, s));
            }
            X64Loc::Xmm(x) => x64::mov_xmm_to_gpr(code, is_fp_ty(ty_at(view.tys, to_idx(v))) == Some(true), p.reg, x),
            X64Loc::None => ctx.remat_gpr(code, v, p.reg)?,
            X64Loc::VecSpill(_) | X64Loc::Vec256Spill(_) | X64Loc::Vec512Spill(_)
            | X64Loc::GprPair(..) | X64Loc::XmmPair(..) | X64Loc::PairSpill(..)
            | X64Loc::AsmSpill(_) | X64Loc::WideOvfSpill(_) => {
                return Err(refused(inst, "an x86-64 `asm!` input held other than in a general or float register, a spill slot or a constant"));
            }
        }
    }

    // 3. The template.
    let effects = render_and_assemble(view, ctx.names, ctx.call_mode, out, code, inst, &block)?;
    ctx.asm_effects.merge(effects);

    // 4. Outputs.
    let loc = at_loc(ctx.loc_of, inst);
    for p in block.placed.iter().flatten() {
        let Some(member) = p.member else { continue };
        let k = member.get() - 1;
        let ty = member_ty(view, inst, k, block.outputs).ok_or(refused(inst, "an `asm!` output past its result's members"))?;
        let fp = is_fp_ty(ty);
        if fp.is_none() && ty.bits(64) < 64 {
            X64EmitCtx::narrow_x64(code, p.reg, ty.bits(64));
        }
        match (loc, fp) {
            (X64Loc::None, _) => {}
            (X64Loc::AsmSpill(s), _) => x64::store_disp(&mut (&mut *code, alloc), 8, p.reg, RSP, spill_off(ctx.spill_base, s + u32::from(k))),
            (X64Loc::Gpr(r), None) if r != p.reg => x64::mov_rr(&mut (&mut *code, alloc), true, r, p.reg),
            (X64Loc::Gpr(_), None) => {}
            (X64Loc::GprSpill(s) | X64Loc::XmmSpill(s), _) => {
                x64::store_disp(&mut (&mut *code, alloc), 8, p.reg, RSP, spill_off(ctx.spill_base, s));
            }
            (X64Loc::Xmm(x), Some(double)) => x64::mov_gpr_to_xmm(code, double, x, p.reg),
            (X64Loc::Gpr(_), Some(_)) | (X64Loc::Xmm(_), None)
            | (X64Loc::VecSpill(_) | X64Loc::Vec256Spill(_) | X64Loc::Vec512Spill(_)
                | X64Loc::GprPair(..) | X64Loc::XmmPair(..) | X64Loc::PairSpill(..) | X64Loc::WideOvfSpill(_), _) => {
                return Err(refused(inst, "an x86-64 `asm!` result placed other than in a register or spill slot of its type"));
            }
        }
    }
    Ok(true)
}

/// Member `k` of `asm` result `src` (its `AsmSpill` slots), into `project` `inst`'s location.
fn project(ctx: &X64EmitCtx<'_, '_>, code: &mut cap::Vec<u8>, inst: usize, src: usize, k: u32)
    -> Result<(), TierError> using alloc: Alloc<'_> {
    let dst = at_loc(ctx.loc_of, inst);
    if dst == X64Loc::None {
        return Ok(());
    }
    let X64Loc::AsmSpill(s) = at_loc(ctx.loc_of, src) else {
        return Err(refused(inst, "a `project` of an x86-64 `asm` whose outputs have no spill slots"));
    };
    let from = spill_off(ctx.spill_base, s + k);
    match is_fp_ty(ty_at(ctx.view.tys, inst)) {
        Some(double) => {
            let (x, spill) = ctx.dst_xmm(inst)?;
            x64::load_fp_disp(code, double, x, RSP, from);
            if let Some(sl) = spill {
                x64::store_fp_disp(code, double, x, RSP, spill_off(ctx.spill_base, sl));
            }
        }
        None => {
            let (r, spill) = ctx.dst_gpr(inst)?;
            let sink = &mut (code, alloc);
            x64::load_disp(sink, 8, r, RSP, from);
            if let Some(sl) = spill {
                x64::store_disp(sink, 8, r, RSP, spill_off(ctx.spill_base, sl));
            }
        }
    }
    Ok(())
}

/// The moves `(dst, src)` of general registers at once (distinct destinations): each one whose
/// destination no other move reads, then each cycle left by `xchg`.
fn parallel_move(code: &mut impl blaze_code::ByteSink, moves: &[(XReg, XReg)]) -> Result<(), &'static str> {
    let mut src_of: [Option<XReg>; 16] = [None; 16];
    let mut readers = [0u8; 16];
    let mut order: [XReg; 16] = [0; 16];
    let mut order_len = 0usize;
    let mut seen_dst = 0u16;
    for &(dst, src) in moves {
        let slot = src_of.get_mut(usize::from(dst)).ok_or("invalid x86-64 move destination")?;
        let count = readers.get_mut(usize::from(src)).ok_or("invalid x86-64 move source")?;
        let bit = 1u16 << dst;
        if seen_dst & bit != 0 {
            return Err("duplicate x86-64 move destination");
        }
        seen_dst |= bit;
        if dst == src {
            continue;
        }
        *slot = Some(src);
        *count += 1;
        *order.get_mut(order_len).ok_or("too many x86-64 move destinations")? = dst;
        order_len += 1;
    }

    // Each destination becomes ready once, when its last reader has run.
    let order = order.get(..order_len).ok_or("invalid x86-64 move count")?;
    let mut ready: [XReg; 16] = [0; 16];
    let mut ready_len = 0usize;
    for &d in order {
        if readers.get(usize::from(d)) == Some(&0) {
            *ready.get_mut(ready_len).ok_or("too many ready x86-64 moves")? = d;
            ready_len += 1;
        }
    }
    while ready_len != 0 {
        ready_len -= 1;
        let &d = ready.get(ready_len).ok_or("invalid ready x86-64 move count")?;
        let s = src_of.get_mut(usize::from(d)).and_then(Option::take).ok_or("missing x86-64 move source")?;
        x64::mov_rr(code, true, d, s);
        let count = readers.get_mut(usize::from(s)).ok_or("invalid x86-64 move source")?;
        *count = count.checked_sub(1).ok_or("x86-64 move reader count underflow")?;
        if *count == 0 && src_of.get(usize::from(s)).is_some_and(Option::is_some) {
            *ready.get_mut(ready_len).ok_or("too many ready x86-64 moves")? = s;
            ready_len += 1;
        }
    }

    // Every remaining destination has exactly one reader, so cycles are disjoint.
    for &start in order {
        if let Some(mut next) = src_of.get_mut(usize::from(start)).and_then(Option::take) {
            let mut cur = start;
            while next != start {
                x64::xchg_rr(code, true, cur, next);
                cur = next;
                next = src_of.get_mut(usize::from(cur)).and_then(Option::take)
                    .ok_or("incomplete x86-64 parallel move cycle")?;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use crate::test_support::{must_ok, must_ok_msg};
    use blaze_code::record::{Space, Symbol};
    use blaze_lir::{
        Ty,
        builder::{AsmOperand, AsmPiece, Builder, Full, Param, RegKind, Variadic},
        func::{AsmOperandKind, AsmRec, BlockKind, Conv, FnAttrs},
    };
    use blaze_tier::{Machine, record};

    use super::CallMode;
    use super::super::{emit_opt_x64, tests::NoNames};

    // Deliberately mislabel hardware reads as pure. Inspect the sealed bytes only,
    // so these fixtures require neither a native x86 host nor the RNG extensions.
    fn assert_markers(text: &str, options: u32, expected: &[&str]) {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::SysV64, Variadic::No, &[], &[Param::of(Ty::I32)]);
        b.set_signature(sig);
        let naked = options & AsmRec::NAKED != 0;
        if naked {
            b.set_attrs(FnAttrs(FnAttrs::NAKED));
        }
        let output = [AsmOperand { kind: AsmOperandKind::Out, reg: "eax", reg_kind: RegKind::Reg, aux: 0 }];
        let id = b.asm_block(&[AsmPiece::Text(text)], if naked { &[] } else { &output }, options, "");
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        if naked {
            b.asm(id, Ty::NONE, &[]);
            b.unreachable();
        } else {
            let result = b.asm(id, Ty::I32, &[]);
            b.ret(&[result]);
        }
        let func = must_ok_msg(b.finish_verified(), "asm LIR verifies");
        for fast in [false, true] {
            let emitted = emit_opt_x64(func.view(), &NoNames, CallMode::GotSlot, Machine::X64_LEVEL, fast, alloc)
                .unwrap_or_else(|err| panic!("emit {text}: {err:?}"));
            let bytes = record::encoded(&must_ok(record::seal(emitted)), alloc);
            assert!(bytes.as_slice().starts_with(b"bzcode10"));
            let view = must_ok(record::read(bytes.as_slice()));
            assert!(view.is_x86_64());
            assert_eq!((view.words(), view.relocs()), (0, 0), "{text}");
            assert_eq!(view.targets(), expected.len(), "{text}");
            for &name in expected {
                assert!((0..view.targets()).any(|i| {
                    let t = view.target(i);
                    t.space == Space::WeakOutside && t.symbol == Symbol::of_name(name) && view.name(t.symbol) == Some(name)
                }), "{text} missing {name}");
            }
        }
    }

    #[test]
    fn general_input_leaves_all_three_abcd_registers_available() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::SysV64, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let operands = ["reg", "reg_abcd", "reg_abcd", "reg_abcd"].map(|reg| AsmOperand {
            kind: AsmOperandKind::In, reg, reg_kind: RegKind::Class, aux: 0,
        });
        let id = b.asm_block(&[AsmPiece::Text("nop")], &operands, 0, "");
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let inputs = [1, 2, 3, 4].map(|v| b.iconst(Ty::I32, v));
        let inst = b.asm(id, Ty::NONE, &inputs);
        b.ret(&[]);
        let func = must_ok_msg(b.finish_verified(), "asm LIR verifies");
        let block = must_ok_msg(super::place(&func.view(), inst.index(), false), "all four inputs fit");
        let regs = block.placed.iter().flatten().map(|p| p.reg);
        assert!(regs.eq([super::RSI, super::RAX, super::RCX, super::RDX]));
    }

    #[test]
    fn hardware_effects_override_pure_and_survive_sealing() {
        let pure = AsmRec::PURE | AsmRec::NOMEM;
        for (text, name) in [
            ("rdtsc", "__blaze_x86_64_rdtsc"),
            ("rdtscp", "__blaze_x86_64_rdtscp"),
            ("rdrand eax", "__blaze_x86_64_rdrand"),
            ("rdseed eax", "__blaze_x86_64_rdseed"),
            ("syscall", "__blaze_x86_64_syscall"),
        ] {
            assert_markers(text, pure, &[name]);
        }
        assert_markers("rdtsc\nrdtsc\nrdseed eax", pure, &["__blaze_x86_64_rdtsc", "__blaze_x86_64_rdseed"]);
    }

    #[test]
    fn opaque_asm_and_naked_asm_are_untraced_but_pure_controls_are_clean() {
        let pure = AsmRec::PURE | AsmRec::NOMEM;
        let naked = AsmRec::NAKED | AsmRec::NORETURN;
        assert_markers("nop /* rdtsc */\nmov eax, 1", pure, &[]);
        assert_markers("cpuid", pure, &[]);
        assert_markers("cpuid", AsmRec::NOSTACK, &["__blaze_x86_64_impure_asm"]);
        assert_markers("mov eax, 1", 0, &["__blaze_x86_64_impure_asm"]);
        assert_markers("mov eax, 1\nret", naked, &["__blaze_x86_64_impure_asm"]);
        assert_markers("rdtscp\nret", naked, &["__blaze_x86_64_rdtscp"]);
    }
}
