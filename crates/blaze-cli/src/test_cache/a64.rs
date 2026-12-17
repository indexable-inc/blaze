//! AArch64 call proofs for the baseline emitter's stack cells and the optimizing
//! emitter's register copies. A proof never crosses a block entry or unknown write.

use blaze_code::a64::{self, read32};
use blaze_tier::record::{RecordView, RelocKind, calls};

/// Both relocations must name one import, with a pinned x16/x17 ADRP, LDR,
/// BLR sequence. The record reader checks patch bounds and addends.
fn got_call(view: &RecordView<'_>, index: usize) -> Option<(u64, usize)> {
    let code = view.code();
    let page = view.reloc(index);
    let at = u64::from(page.at);
    let inst = read32(code, at);
    let j = (index + 1..view.relocs()).find(|&i| !view.reloc(i).in_relro)?;
    let off = view.reloc(j);
    if off.kind != RelocKind::GotPageOff12 || off.target != page.target || u64::from(off.at) != at + 4
        || inst & a64::ADRP.0 != a64::ADRP.1 || !calls(code, off.at)
    {
        return None;
    }
    let load = read32(code, at + 4);
    let reg = inst & 31;
    if load & a64::LDR64.0 != a64::LDR64.1 || (load >> 5) & 31 != reg || load & 31 != reg {
        return None;
    }
    Some((at + 8, j))
}

/// An unrecognized indirect transfer can land anywhere. Direct branches, including
/// backward edges *after* the call, limit how far back the proof can start.
fn block_start(view: &RecordView<'_>, call: u64) -> Option<u64> {
    let code = view.code();
    // A second import's BLR is an arbitrary indirect transfer if control
    // can skip its ADRP or LDR, even outside this call's argument window.
    let len = u64::try_from(code.len()).ok()?;
    let splits_import = |to: u64| {
        if to.checked_add(4).map_or(true, |end| end > len) {
            return false;
        }
        let inst = read32(code, to);
        inst & a64::BLR.0 == a64::BLR.1
            || (inst & a64::LDR64.0 == a64::LDR64.1 && u32::try_from(to).is_ok_and(|at| calls(code, at)))
    };
    let mut imports = (0..view.relocs()).filter(|&i| view.reloc(i).kind == RelocKind::GotPage21);
    let mut start = call.saturating_sub(64 * 4);
    let entries = (0..view.pads()).map(|i| view.pad(i).landing)
        .chain((0..view.unwind_rows()).map(|i| view.unwind_row(i).landing))
        .chain((0..view.loops()).map(|i| view.loop_header(i).at));
    for entry in entries {
        let to = u64::from(entry);
        if to % 4 != 0 || splits_import(to) {
            return None;
        }
        if to <= call {
            start = start.max(to);
        }
    }
    for (i, word) in code.chunks_exact(4).enumerate() {
        let pc = u64::try_from(i).ok()? * 4;
        let inst = u32::from_le_bytes(word.try_into().ok()?);
        if inst & 0xfe00_0000 == 0xd600_0000 && !matches!(inst, a64::RET | a64::RETAA | a64::RETAB) {
            let page = imports.find(|&j| u64::from(view.reloc(j).at) + 8 >= pc)?;
            if got_call(view, page)?.0 != pc {
                return None;
            }
        }
        if pc == call {
            continue;
        }
        let target = if inst & 0x7e00_0000 == 0x3600_0000 {
            // TBZ/TBNZ encode a signed imm14 in bits 18..5, in words.
            let delta = i64::from(i32::from_ne_bytes((inst << 13).to_ne_bytes()) >> 18) * 4;
            Some(pc.wrapping_add_signed(delta))
        } else {
            // BC.cond and B.cond have the same destination field.
            a64::branch_target(inst, pc).or_else(|| a64::cond_target(inst & !0x10, pc))
        };
        if let Some(to) = target {
            if splits_import(to) {
                return None;
            }
            if to <= call {
                start = start.max(to);
            }
        }
    }
    Some(start)
}

/// Return the last relocation consumed (the second relocation for a GOT call).
/// The record reader has already checked all patch field bounds.
pub(super) fn proves_call(
    view: &RecordView<'_>,
    index: usize,
    check: impl Fn([Option<u64>; 3]) -> bool,
) -> Option<usize> {
    let code = view.code();
    let r = view.reloc(index);
    let at = u64::from(r.at);
    let (call, last) = if r.kind == RelocKind::Branch26 {
        if read32(code, at) & a64::BL.0 != a64::BL.1 {
            return None;
        }
        (at, index)
    } else {
        got_call(view, index)?
    };
    let mut start = block_start(view, call)?;
    // No relocated instruction may supply a constant or patch the final BLR.
    for i in 0..view.relocs() {
        let other = view.reloc(i);
        if other.in_relro || i == index || i == last {
            continue;
        }
        let pc = u64::from(other.at);
        if matches!(other.kind, RelocKind::Pc32 | RelocKind::GotPc32) || pc == call {
            return None;
        }
        if pc < at {
            start = start.max(pc + 4);
        }
    }
    if start >= at {
        return None;
    }
    let mut regs: [Option<u64>; 32] = [None; 32];
    regs[31] = Some(0u64);
    // Only track exact, naturally aligned eight-byte cells relative to unchanged
    // SP. Any other store, SP update or unknown instruction ends this proof.
    let mut cells = [None; 64];
    for pc in (start..at).step_by(4) {
        let op = read32(code, pc);
        let rd = usize::try_from(op & 31).ok()?;
        let narrow = op >> 31 == 0;
        let wide_op = op | (1 << 31);
        let form = wide_op & a64::MOVZ64.0;
        let value = if form == a64::MOVZ64.1 || form == a64::MOVN64.1 || form == a64::MOVK64.1 {
            let shift = ((op >> 21) & 3) * 16;
            if narrow && shift >= 32 {
                return None;
            }
            let imm = u64::from((op >> 5) & 0xffff) << shift;
            if form == a64::MOVZ64.1 {
                Some(imm)
            } else if form == a64::MOVN64.1 {
                Some(!imm)
            } else {
                regs[rd].map(|v| (v & !(0xffffu64 << shift)) | imm)
            }
        } else if rd != 31 && op & 0xffff_ffe0 == 0xb240_7fe0 {
            // Optimizer mov_imm_plan: ORR Xd, XZR, #0xffffffff. Rd=31 writes SP.
            Some(0xffff_ffff)
        } else if wide_op & 0xffe0_ffe0 == 0xaa00_03e0 {
            regs[usize::try_from((op >> 16) & 31).ok()?]
        } else if matches!(op & 0xffff_fc00, 0x9340_7c00 | 0xd340_7c00) {
            // SXTW/UXTW following a baseline cell reload.
            regs[usize::try_from((op >> 5) & 31).ok()?].map(|v| {
                if op >> 30 == 2 {
                    let signed = i64::from_ne_bytes((v << 32).to_ne_bytes()) >> 32;
                    u64::from_ne_bytes(signed.to_ne_bytes())
                } else {
                    v & 0xffff_ffff
                }
            })
        } else if matches!(op & 0xffc0_03e0, 0xf900_03e0 | 0xf940_03e0) {
            let cell = cells.get_mut(usize::try_from((op >> 10) & 0xfff).ok()?)?;
            if op & (1 << 22) == 0 {
                *cell = regs[rd];
                continue;
            }
            *cell
        } else if op == a64::NOP {
            continue;
        } else {
            regs[..31].fill(None);
            cells.fill(None);
            continue;
        };
        if rd != 31 {
            regs[rd] = value.map(|v| if narrow { v & 0xffff_ffff } else { v });
        }
    }
    check([regs[0], regs[4], regs[5]]).then_some(last)
}
