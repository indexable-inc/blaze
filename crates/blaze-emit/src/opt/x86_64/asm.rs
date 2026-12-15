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
use blaze_own::{Alloc, Vec, cap};
use crate::pass::scratch_vec;
use blaze_tier::{Emitted, Names, Outside, Reloc, RelocKind, TierError};

use super::super::CallMode;
use super::super::enc_x64::{self as x64, R8, R9, R10, R11, R12, R15, RAX, RBP, RBX, RCX, RDI, RDX, RSI, RSP, XReg};
use super::{
    TIER, X64EmitCtx, X64Loc, at_loc, at_u32, is_fp_ty, is_supported_x64_scalar, resolve_x64_outside, spill_off,
    to_idx, ty_at, u32_of,
};

/// The most operands one block may have here: one general register each.
const OPERANDS_MOST: usize = 16;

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
    reg: XReg,
    /// A class operand's class (a placeholder may name it); `None` for an explicit register or `sym`.
    class: Option<Class>,
    /// Index into `Block::syms` for a `sym` operand; `None` for register operands.
    sym: Option<u32>,
    /// The value it takes in, for `in`, `inout` and `inlateout`.
    input: Option<u32>,
    /// Its member of the result, for `out`, `lateout`, `inout` and `inlateout`.
    member: Option<u32>,
}

/// A block's operands, placed, in operand order, and how many outputs it has.
struct Block {
    placed: [Option<Placed>; OPERANDS_MOST],
    syms: [Option<RefId>; OPERANDS_MOST],
    sym_count: u32,
    outputs: u32,
}

/// The register explicit operand `name` names, or why it is refused.
fn explicit(name: &[u8]) -> Result<XReg, &'static str> {
    if [&b"xmm"[..], b"ymm", b"zmm", b"k"].iter().any(|p| name.starts_with(p)) {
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
fn member_ty(view: &View<'_>, inst: usize, k: u32, outputs: u32) -> Option<Ty> {
    let ty = ty_at(view.tys, inst);
    match outputs {
        0 => None,
        1 => (k == 0).then_some(ty),
        _ => view.members(ty).get(to_idx(k)).map(|&t| Ty(t)),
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
        placed: [None; OPERANDS_MOST],
        syms: [None; OPERANDS_MOST],
        sym_count: 0,
        outputs: 0,
    };
    let (mut in_used, mut out_used) = (0u32, 0u32);
    let mut next_input = 0usize;
    for (i, rec) in operands.iter().enumerate() {
        let kind = AsmOperandKind::from_byte(rec.kind).ok_or("an `asm!` operand of no known kind")?;
        match kind {
            AsmOperandKind::Sym => {
                let ref_id = RefId(rec.aux);
                let ref_rec = view.refs.get(ref_id.index()).ok_or("a `sym` operand past the function's references")?;
                if RefKind::from_word(ref_rec.kind) != Some(RefKind::Func) {
                    return Err("a non-function `sym` operand of an x86-64 `asm!`");
                }
                let sym_idx = block.sym_count;
                let sym_slot = block
                    .syms
                    .get_mut(to_idx(sym_idx))
                    .ok_or("too many `sym` operands in an x86-64 `asm!` block")?;
                *sym_slot = Some(ref_id);
                block.sym_count += 1;
                let slot = block.placed.get_mut(i).ok_or("an `asm!` operand past the block's operands")?;
                *slot = Some(Placed { reg: u8::MAX, class: None, sym: Some(sym_idx), input: None, member: None });
                continue;
            }
            AsmOperandKind::Label => return Err("a `label` operand of an x86-64 `asm!`"),
            _ if allow_naked => return Err("a register operand in a naked x86-64 `asm!`"),
            _ => {}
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
                Some(block.outputs - 1)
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
        // An `out` is written before every input is read: it takes the register both ways.
        let (ins, outs) = match kind {
            AsmOperandKind::In => (bit, 0),
            AsmOperandKind::LateOut => (0, bit),
            _ => (bit, bit),
        };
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
    for p in block.placed.iter_mut().flatten() {
        let Some(class) = p.class else { continue };
        let pool: &[XReg] = match class {
            Class::Reg | Class::Byte => &REG_POOL,
            Class::Abcd => &ABCD_POOL,
        };
        let reg = pool.iter().copied().find(|&r| (in_used | out_used) & (1 << r) == 0);
        let reg = reg.ok_or("an x86-64 `asm!` block of more class operands than the class has free registers")?;
        in_used |= 1 << reg;
        out_used |= 1 << reg;
        p.reg = reg;
    }
    Ok(block)
}

/// Placeholder `p`'s register name under template modifier `modifier` (0 for none).
fn render(p: Placed, modifier: u32) -> Result<&'static str, &'static str> {
    let class = p.class.ok_or("a placeholder naming an explicit-register operand of an x86-64 `asm!`")?;
    let bits = match (class, char::from_u32(modifier)) {
        (Class::Byte, Some('\0')) => 8,
        (Class::Byte, _) => return Err("a template modifier on a `reg_byte` operand of an x86-64 `asm!`"),
        (_, Some('\0' | 'r')) => 64,
        (_, Some('e')) => 32,
        (_, Some('x')) => 16,
        (_, Some('l')) => 8,
        (_, Some('h')) => return Err("the `h` template modifier (a high-byte register) in an x86-64 `asm!`"),
        _ => return Err("a template modifier the x86-64 `reg` class has not (`r`, `e`, `x`, `l`)"),
    };
    assemble::name(p.reg, bits).ok_or("an x86-64 register with no name at its width")
}

fn refused(inst: usize, what: &'static str) -> TierError {
    TierError::Refused { tier: TIER, inst: Some(u32_of(inst)), what }
}

/// The subset check (x86_64.rs `check_x64_subset`) of `asm` instruction `inst` and of a
/// `project` of one; `None` for any other instruction.
pub(super) fn check(view: &View<'_>, inst: usize) -> Option<Result<(), TierError>> {
    match view.op(inst) {
        Op::Asm => Some(place(view, inst, false).map(|_| ()).map_err(|why| refused(inst, why))),
        Op::Project => {
            let at = to_idx(at_u32(view.data, inst));
            let src = to_idx(at_u32(view.extra, at));
            if view.op(src) != Op::Asm {
                return None;
            }
            let members = view.members(ty_at(view.tys, src)).len();
            Some(match members >= 2 && to_idx(at_u32(view.extra, at + 1)) < members {
                true => Ok(()),
                false => Err(refused(inst, "an x86-64 `project` of an `asm` that is not one of its two or more outputs")),
            })
        }
        _ => None,
    }
}

/// The location of `asm` instruction `inst`'s result of two or more outputs, live until
/// `end`: a spill slot per member, from `num_spills` on, each busy until `end` (the busy list
/// is indexed by slot). `None` for any other instruction, which the allocator places itself.
pub(super) fn member_slots(view: &View<'_>, inst: usize, end: usize, num_spills: &mut u32, busy: &mut Vec<usize, Alloc<'_>>) -> Option<X64Loc> {
    if view.op(inst) != Op::Asm {
        return None;
    }
    let n = view.members(ty_at(view.tys, inst)).len();
    if n < 2 {
        return None;
    }
    let at = X64Loc::AsmSpill(*num_spills);
    *num_spills += u32_of(n);
    for _ in 0..n {
        busy.push(end);
    }
    Some(at)
}

/// Renders an `asm!` template into `text` (substituting register names and `$symN` placeholders)
/// and assembles it onto `code`, emitting relocations into `out` for any `sym` call/jump sites.
fn render_and_assemble<'a>(
    view: &View<'_>,
    names: &dyn Names,
    call_mode: CallMode,
    out: &mut Emitted<'a>,
    code: &mut Vec<u8, Alloc<'a>>,
    inst: usize,
    block: &Block,
) -> Result<(), TierError> using alloc: Alloc<'a> {
    let mut text = scratch_vec(cap::Vec::new());
    let id = view.operands(inst).asm();
    for piece in view.asm_pieces_of(id) {
        match piece.kind {
            AsmPieceRec::TEXT => text.extend_from_slice(view.asm_str(piece.a, piece.b)),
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
                    text.extend_from_slice(b"$sym");
                    let mut digits = [0u8; 10];
                    let mut nd = 0usize;
                    let mut v = sym_idx;
                    loop {
                        if let (Ok(d), Some(slot)) = (u8::try_from(v % 10), digits.get_mut(nd)) {
                            *slot = b'0' + d;
                            nd += 1;
                        }
                        v /= 10;
                        if v == 0 {
                            break;
                        }
                    }
                    if let Some(written) = digits.get(..nd) {
                        for &d in written.iter().rev() {
                            text.push(d);
                        }
                    }
                    continue;
                }
                text.extend_from_slice(render(p, piece.b).map_err(|why| refused(inst, why))?.as_bytes());
            }
            _ => return Err(refused(inst, "an `asm!` template piece of no known kind")),
        }
    }
    let got_mode = call_mode == CallMode::GotSlot;
    let mut sym_sites = scratch_vec(cap::Vec::new());
    assemble::assemble(&text, got_mode, code, &mut sym_sites).map_err(|why| refused(inst, why))?;
    let reloc_kind = if got_mode { RelocKind::GotPc32 } else { RelocKind::Pc32 };
    for site in sym_sites.iter() {
        let ref_id = block
            .syms
            .get(to_idx(site.sym))
            .copied()
            .flatten()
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
    Ok(())
}

/// Emits one `naked_asm!` instruction inside a `#[unsafe(naked)]` x86-64 function (zero prologue/epilogue).
pub(super) fn emit_naked<'a>(
    view: &View<'_>,
    names: &dyn Names,
    call_mode: CallMode,
    out: &mut Emitted<'a>,
    code: &mut Vec<u8, Alloc<'a>>,
    inst: usize,
    alloc: Alloc<'a>,
) -> Result<(), TierError> {
    let block = place(view, inst, true).map_err(|why| refused(inst, why))?;
    with alloc = alloc { render_and_assemble(view, names, call_mode, out, code, inst, &block) }
}

/// Emits `asm` instruction `inst`, or a `project` of one: `true` when `inst` was one of them.
pub(super) fn emit<'a>(
    ctx: &X64EmitCtx<'_, 'a>,
    out: &mut Emitted<'a>,
    code: &mut Vec<u8, Alloc<'a>>,
    inst: usize,
) -> Result<bool, TierError> {
    let view = &ctx.view;
    match view.op(inst) {
        Op::Asm => {}
        Op::Project => {
            let at = to_idx(at_u32(view.data, inst));
            let src = to_idx(at_u32(view.extra, at));
            if view.op(src) != Op::Asm {
                return Ok(false);
            }
            project(ctx, code, inst, src, at_u32(view.extra, at + 1))?;
            return Ok(true);
        }
        _ => return Ok(false),
    }
    let block = place(view, inst, false).map_err(|why| refused(inst, why))?;

    // 2. Inputs: general registers as one parallel move, then the rest.
    let mut moves = [(0u8, 0u8); OPERANDS_MOST];
    let mut n = 0usize;
    for p in block.placed.iter().flatten() {
        let Some(v) = p.input else { continue };
        if let X64Loc::Gpr(r) = at_loc(ctx.loc_of, to_idx(v)) {
            moves[n] = (p.reg, r);
            n += 1;
        }
    }
    parallel_move(code, &mut moves[..n]);
    for p in block.placed.iter().flatten() {
        let Some(v) = p.input else { continue };
        match at_loc(ctx.loc_of, to_idx(v)) {
            X64Loc::Gpr(_) => {}
            X64Loc::GprSpill(s) | X64Loc::XmmSpill(s) => x64::load_disp(code, 8, p.reg, RSP, spill_off(ctx.spill_base, s)),
            X64Loc::Xmm(x) => x64::mov_xmm_to_gpr(code, is_fp_ty(ty_at(view.tys, to_idx(v))) == Some(true), p.reg, x),
            X64Loc::None => ctx.remat_gpr(code, v, p.reg)?,
            _ => return Err(refused(inst, "an x86-64 `asm!` input held other than in a general or float register, a spill slot or a constant")),
        }
    }

    // 3. The template.
    with alloc = ctx.alloc { render_and_assemble(view, ctx.names, ctx.call_mode, out, code, inst, &block) }?;

    // 4. Outputs.
    let loc = at_loc(ctx.loc_of, inst);
    for p in block.placed.iter().flatten() {
        let Some(k) = p.member else { continue };
        let ty = member_ty(view, inst, k, block.outputs).ok_or(refused(inst, "an `asm!` output past its result's members"))?;
        let fp = is_fp_ty(ty);
        if fp.is_none() && ty.bits(64) < 64 {
            X64EmitCtx::narrow_x64(code, p.reg, ty.bits(64));
        }
        match (loc, fp) {
            (X64Loc::None, _) => {}
            (X64Loc::AsmSpill(s), _) => x64::store_disp(code, 8, p.reg, RSP, spill_off(ctx.spill_base, s + k)),
            (X64Loc::Gpr(r), None) if r != p.reg => x64::mov_rr(code, true, r, p.reg),
            (X64Loc::Gpr(_), None) => {}
            (X64Loc::GprSpill(s) | X64Loc::XmmSpill(s), _) => x64::store_disp(code, 8, p.reg, RSP, spill_off(ctx.spill_base, s)),
            (X64Loc::Xmm(x), Some(double)) => x64::mov_gpr_to_xmm(code, double, x, p.reg),
            _ => return Err(refused(inst, "an x86-64 `asm!` result placed other than in a register or spill slot of its type")),
        }
    }
    Ok(true)
}

/// Member `k` of `asm` result `src` (its `AsmSpill` slots), into `project` `inst`'s location.
fn project<'a>(ctx: &X64EmitCtx<'_, 'a>, code: &mut Vec<u8, Alloc<'a>>, inst: usize, src: usize, k: u32) -> Result<(), TierError> {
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
            x64::load_disp(code, 8, r, RSP, from);
            if let Some(sl) = spill {
                x64::store_disp(code, 8, r, RSP, spill_off(ctx.spill_base, sl));
            }
        }
    }
    Ok(())
}

/// The moves `(dst, src)` of general registers at once (distinct destinations): each one whose
/// destination no other move reads, then each cycle left by `xchg`.
fn parallel_move(code: &mut Vec<u8, Alloc<'_>>, moves: &mut [(XReg, XReg)]) {
    let mut n = moves.len();
    loop {
        let mut i = 0;
        while i < n {
            if moves[i].0 == moves[i].1 {
                n -= 1;
                moves.swap(i, n);
            } else {
                i += 1;
            }
        }
        if n == 0 {
            return;
        }
        let mut sources = 0u16;
        for &(_, src) in &moves[..n] {
            sources |= 1u16 << src;
        }
        let ready = (0..n).find(|&i| sources & (1u16 << moves[i].0) == 0);
        match ready {
            Some(i) => {
                let (d, s) = moves[i];
                x64::mov_rr(code, true, d, s);
                n -= 1;
                moves.swap(i, n);
            }
            // Only cycles are left: `xchg` puts `s`'s value in `d` and `d`'s in `s`, where the
            // one move that read `d` now reads it.
            None => {
                let (d, s) = moves[0];
                x64::xchg_rr(code, true, d, s);
                n -= 1;
                moves.swap(0, n);
                for m in moves[..n].iter_mut() {
                    if m.1 == d {
                        m.1 = s;
                    }
                }
            }
        }
    }
}
