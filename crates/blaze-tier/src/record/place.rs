//! [`place`]: one `bzcode08` record made code at an address in a running program, completing
//! each relocation by its kind. The model is blaze-code place.rs's `place` for `bzcode01`, whose
//! [`Words`] and [`At`] it reuses, and whose answers it gives: a call loads the callee's SLOT
//! word, a load of a function's address its entry thunk's word, an address or relro word a
//! function's entry thunk (never a body: a later tier or a freed body never leaves a pointer to
//! stale code). A displacement out of range is refused by name, never relaxed.
//!
//! Which import word a GOT pair loads (`GotPage21` on an `adrp`, `GotPageOff12` on the `ldr` of
//! the same register, target and addend after it): the callee's slot word when the `ldr` loads
//! `x16` or `x17` and the next instruction is `blr` of that register (a call: the value dies at
//! the `blr`, since x16 and x17 are not kept across a call), else the word holding the target's
//! entry thunk (a load). An `adrp` takes the word its first such `ldr` takes; an `ldr` whose
//! `adrp` also serves an `ldr` of the other answer is refused by name. Treating a load as a call
//! could leave a stale pointer; the rule only calls what the next instruction calls at once.
//!
//! Pure: it writes the bytes the caller hands it and nothing else; the caller does the cache
//! maintenance and the word's release store, as for `bzcode01`.

use blaze_code::a64::{ADD64, ADRP, B_OR_BL, BLR, LDR64, LDST_UIMM, adrp, expect, ldr_lo12, read32, write32};
use blaze_code::image::ImageError;
use blaze_code::place::{At, PlaceError, Words};
use blaze_code::record::{OWN_CODE, OWN_RELRO, PositionPart, Space, Symbol};

use super::form::RecordView;
use super::{Reloc, RelocKind};


/// [`place_resolved`] of a record with no source-position slot: one with any is refused naming
/// its rows (`PlaceError::PositionBytes`), since only the run's answers fill them.
pub fn place(
    view: &RecordView<'_>,
    symbol: Symbol,
    at: At,
    words: &mut dyn Words,
    code: &mut [u8],
    relro: &mut [u8],
) -> Result<(), PlaceError> {
    place_resolved(view, symbol, at, words, code, relro, &[])
}

/// Places `view` (function `symbol`) at `at`: copies its code into `code` and its relro part into
/// `relro` (the write view's bytes at `at.code` and `at.relro`), fills each source-position
/// slot with its answer in `values` (one little-endian `u32` per slot, in the view's slot order:
/// the parent's, blaze-cli run_parent.rs `position_values`), completes every relocation by its
/// kind against the run's words (both ARM64 and x86-64 `Pc32`/`GotPc32`), and fills every relro
/// word. Each part's address must honour the record's alignment (`code_align`, `relro_align`).
/// Deterministic: the same record, `at`, `values` and answers of `words` give the same bytes.
pub fn place_resolved(
    view: &RecordView<'_>,
    symbol: Symbol,
    at: At,
    words: &mut dyn Words,
    code: &mut [u8],
    relro: &mut [u8],
    values: &[u8],
) -> Result<(), PlaceError> {
    let want = view.code().len();
    if code.len() != want {
        return Err(PlaceError::Size { symbol, what: "code", want, got: code.len() });
    }
    let want = view.relro().len();
    if relro.len() != want {
        return Err(PlaceError::Size { symbol, what: "relro", want, got: relro.len() });
    }
    if view.position_slots().checked_mul(4) != Some(values.len()) {
        return Err(PlaceError::PositionBytes { symbol, rows: view.position_slots(), bytes: values.len() });
    }
    // Each part where its record says: a data row aligned to 64 is at a multiple of 64 from its
    // part's first byte, so only that byte's alignment makes the row's address one.
    let align = 1u64 << view.code_align();
    if at.code % align != 0 {
        return Err(PlaceError::Misaligned { symbol, what: "the code", at: at.code, align });
    }
    let align = 1u64 << view.relro_align();
    if at.relro % align != 0 {
        return Err(PlaceError::Misaligned { symbol, what: "the relro part", at: at.relro, align });
    }
    code.copy_from_slice(view.code());
    relro.copy_from_slice(view.relro());
    // The slots first: the seal proved none shares a byte with a relocation or relro word.
    for i in 0..view.position_slots() {
        let row = view.position_slot(i);
        let resolved = read32(values, u64::try_from(i * 4).expect("position offset fits in u64"));
        if resolved == 0 {
            return Err(PlaceError::Site(ImageError::ZeroPosition { symbol, row }));
        }
        let part = match row.part {
            PositionPart::Code => &mut *code,
            PositionPart::Relro => &mut *relro,
        };
        write32(part, u64::from(row.at), resolved);
    }
    for i in 0..view.relocs() {
        let r = view.reloc(i);
        let off = u64::from(r.at);
        let pc = at.code + off;
        match r.kind {
            RelocKind::Page21 => {
                let inst = expect(code, off, ADRP, symbol, "adrp")?;
                let to = address(view, words, at, r)?;
                write32(code, off, adrp(inst, pc, to, symbol)?);
            }
            RelocKind::PageOff12 { scale } => {
                let inst = read32(code, off);
                let to = address(view, words, at, r)?;
                write32(code, off, page_offset(inst, scale, to, off, symbol)?);
            }
            RelocKind::Branch26 => {
                let inst = expect(code, off, B_OR_BL, symbol, "b or bl")?;
                let to = address(view, words, at, r)?;
                let delta = i128::from(to) - i128::from(pc);
                if delta % 4 != 0 || !(-(1i128 << 27)..(1i128 << 27)).contains(&delta) {
                    return Err(PlaceError::Site(ImageError::OutOfReach { symbol, at: off, what: "b/bl (128 MiB)" }));
                }
                let imm26 = u32::try_from((delta >> 2) & 0x03FF_FFFF).expect("branch immediate fits in 26 bits");
                write32(code, off, (inst & 0xFC00_0000) | imm26);
            }
            RelocKind::GotPage21 => {
                let inst = expect(code, off, ADRP, symbol, "adrp")?;
                let word = import_word(view, words, i, symbol)?;
                write32(code, off, adrp(inst, pc, word, symbol)?);
            }
            RelocKind::GotPageOff12 => {
                let inst = expect(code, off, LDR64, symbol, "ldr")?;
                let word = import_word(view, words, i, symbol)?;
                write32(code, off, ldr_lo12(inst, word));
            }
            RelocKind::Abs64 => {
                let value = address(view, words, at, r)?;
                let start = usize::try_from(r.at).expect("validated record index fits in usize");
                relro[start..start + 8].copy_from_slice(&value.to_le_bytes());
            }
            RelocKind::Pc32 => {
                let base = match r.target {
                    OWN_CODE => at.code,
                    OWN_RELRO => at.relro,
                    index => words.value(view.target(usize::try_from(index).unwrap_or(usize::MAX)))?,
                };
                let disp = x64_disp32(pc, base, r.addend, off, symbol, "x86-64 pc32 (±2 GiB)")?;
                write32(code, off, disp);
            }
            RelocKind::GotPc32 => {
                let at_idx = usize::try_from(r.at).unwrap_or(usize::MAX);
                let is_call = if at_idx >= 2 && matches!(code.get(at_idx - 2..at_idx), Some([0xFF, 0x15] | [0xFF, 0x25])) {
                    true
                } else if at_idx >= 3
                    && code.get(at_idx - 3).is_some_and(|&rex| (rex & 0xFB) == 0x48)
                    && code.get(at_idx - 2) == Some(&0x8B)
                    && code.get(at_idx - 1).is_some_and(|&modrm| (modrm & 0xC7) == 0x05)
                {
                    false
                } else {
                    return Err(PlaceError::Site(ImageError::NotInstruction {
                        symbol,
                        at: off,
                        want: "x86-64 GOT call/jmp (FF 15 / FF 25) or mov r64, [rip+disp32] (48/4C 8B)",
                    }));
                };
                let target = view.target(usize::try_from(r.target).unwrap_or(usize::MAX));
                if target.space == Space::Tls && is_call {
                    return Err(PlaceError::Site(ImageError::NotInstruction {
                        symbol,
                        at: off,
                        want: "mov r64, [rip+disp32] (a thread-local cannot be called)",
                    }));
                }
                let word = words.word(target, is_call)?;
                if word % 8 != 0 {
                    return Err(PlaceError::Misaligned { symbol, what: "a target's word", at: word, align: 8 });
                }
                let disp = x64_disp32(pc, word, r.addend, off, symbol, "x86-64 gotpc32 (±2 GiB)")?;
                write32(code, off, disp);
            }
        }
    }
    for w in 0..view.words() {
        let word = view.word(w);
        let value = match word.target {
            OWN_CODE => at.code,
            OWN_RELRO => at.relro,
            index => {
                let target = view.target(usize::try_from(index).expect("validated record index fits in usize"));
                if target.space.is_outside() && word.addend != 0 {
                    return Err(PlaceError::Site(ImageError::OutsideAddend { symbol: target.symbol }));
                }
                words.value(target)?
            }
        };
        let filled = value.wrapping_add_signed(word.addend);
        let start = usize::try_from(word.at).expect("validated record index fits in usize");
        relro[start..start + 8].copy_from_slice(&filled.to_le_bytes());
    }
    Ok(())
}

/// Computes an x86-64 32-bit RIP-relative displacement `to + addend - pc` (ELF `S + A - P`
/// convention, where `addend == -4` gives `to - (pc + 4)`), refusing displacements past ±2 GiB.
fn x64_disp32(
    pc: u64,
    to: u64,
    addend: i64,
    off: u64,
    symbol: Symbol,
    what: &'static str,
) -> Result<u32, PlaceError> {
    let delta = i128::from(to) + i128::from(addend) - i128::from(pc);
    i32::try_from(delta)
        .map(i32::cast_unsigned)
        .map_err(|_| PlaceError::Site(ImageError::OutOfReach { symbol, at: off, what }))
}

/// The address an address relocation names, its addend added: the record's own code or relro
/// byte, or the target's value (a function's entry thunk, a static's or vtable's address, a C
/// name's address; for `Abs64` on a thread-local, its offset). The seal refused a thread-local
/// under any other kind and an outside name with an addend.
fn address(view: &RecordView<'_>, words: &mut dyn Words, at: At, r: Reloc) -> Result<u64, PlaceError> {
    let base = match r.target {
        OWN_CODE => at.code,
        OWN_RELRO => at.relro,
        index => words.value(view.target(usize::try_from(index).expect("validated record index fits in usize")))?,
    };
    Ok(base.wrapping_add_signed(r.addend))
}

/// The page offset of `to` in an `add` (scale 0) or a load or store of `1 << scale` bytes.
/// Public for blaze-export optimized.rs, which completes `PageOff12` the same way.
pub fn page_offset(inst: u32, scale: u8, to: u64, off: u64, symbol: Symbol) -> Result<u32, PlaceError> {
    let is_add = inst & ADD64.0 == ADD64.1;
    let is_ldst = inst & LDST_UIMM.0 == LDST_UIMM.1;
    let fits = match (is_add, is_ldst) {
        (true, _) => scale == 0,
        (false, true) => access_log2(inst) == u32::from(scale),
        (false, false) => false,
    };
    if !fits {
        return Err(PlaceError::Site(ImageError::NotInstruction {
            symbol,
            at: off,
            want: "add, or load or store (unsigned offset) of the page offset's size",
        }));
    }
    let lo = to & 0xFFF;
    let align = 1u64 << scale;
    if lo % align != 0 {
        return Err(PlaceError::Misaligned { symbol, what: "a page offset's target", at: to, align });
    }
    let imm12 = u32::try_from(lo >> scale).expect("page offset fits in 12 bits");
    Ok((inst & !(0xFFF << 10)) | (imm12 << 10))
}

/// The log2 of the bytes a load or store (unsigned offset) moves: `size`, or 4 for a 128-bit
/// vector register (`V` set, `size` 0, `opc` bit 1 set).
fn access_log2(inst: u32) -> u32 {
    let size = inst >> 30;
    let vector = (inst >> 26) & 1 == 1;
    let opc_high = (inst >> 23) & 1 == 1;
    match vector && size == 0 && opc_high {
        true => 4,
        false => size,
    }
}

/// Whether the `ldr` at `ldr_at` loads x16 or x17 and the next instruction is `blr` of it.
/// Public for blaze-export optimized.rs, which relaxes exactly these GOT pairs into `bl`.
pub fn calls(code: &[u8], ldr_at: u32) -> bool {
    let ldr = read32(code, u64::from(ldr_at));
    let t = ldr & 0x1F;
    if t != 16 && t != 17 {
        return false;
    }
    let next = u64::from(ldr_at) + 4;
    next + 4 <= u64::try_from(code.len()).expect("code length fits in u64") && read32(code, next) == BLR.1 | (t << 5)
}

/// Whether the `adrp` at `page` and the `ldr` at `off` are one GOT pair: same target and addend,
/// the `ldr`'s base the `adrp`'s register.
fn pair(code: &[u8], page: Reloc, off: Reloc) -> bool {
    let rd = read32(code, u64::from(page.at)) & 0x1F;
    let rn = (read32(code, u64::from(off.at)) >> 5) & 0x1F;
    page.target == off.target && page.addend == off.addend && rd == rn
}

/// The first `GotPageOff12` after the `GotPage21` relocation `i` that pairs with it.
fn first_off(view: &RecordView<'_>, i: usize) -> Option<usize> {
    let code = view.code();
    let page = view.reloc(i);
    (i + 1..view.relocs()).find(|&j| {
        let off = view.reloc(j);
        off.kind == RelocKind::GotPageOff12 && pair(code, page, off)
    })
}

/// The last `GotPage21` before the `GotPageOff12` relocation `j` that pairs with it.
fn last_page(view: &RecordView<'_>, j: usize) -> Option<usize> {
    let code = view.code();
    let off = view.reloc(j);
    (0..j).rev().find(|&i| {
        let page = view.reloc(i);
        page.kind == RelocKind::GotPage21 && pair(code, page, off)
    })
}

/// The import word GOT relocation `i` reaches (the module's documentation says which).
fn import_word(view: &RecordView<'_>, words: &mut dyn Words, i: usize, symbol: Symbol) -> Result<u64, PlaceError> {
    let code = view.code();
    let r = view.reloc(i);
    let unpaired = PlaceError::Site(ImageError::NotInstruction {
        symbol,
        at: u64::from(r.at),
        want: "GOT pair (an adrp and the ldr of the same register, target and addend after it)",
    });
    let call = match r.kind {
        RelocKind::GotPage21 => {
            let j = first_off(view, i).ok_or(unpaired)?;
            calls(code, view.reloc(j).at)
        }
        _ => {
            let page = last_page(view, i).ok_or(unpaired)?;
            let first = first_off(view, page).ok_or(unpaired)?;
            let mine = calls(code, r.at);
            if calls(code, view.reloc(first).at) != mine {
                return Err(PlaceError::Site(ImageError::NotInstruction {
                    symbol,
                    at: u64::from(r.at),
                    want: "GOT pair whose adrp serves only calls or only loads",
                }));
            }
            mine
        }
    };
    let target = view.target(usize::try_from(r.target).expect("validated record index fits in usize"));
    let word = words.word(target, call)?;
    if word % 8 != 0 {
        return Err(PlaceError::Misaligned { symbol, what: "a target's word", at: word, align: 8 });
    }
    Ok(word)
}

/// What the instruction at `offset` of `view`'s code is, when it is a trap (`brk #imm16` on
/// AArch64, `ud2` on x86-64): `None` when the offset is outside the code, misaligned on AArch64,
/// or not a trap instruction. Also reports the callee if the trap immediately follows a call site.
pub fn trap_at(view: &RecordView<'_>, offset: u64) -> Option<blaze_code::trap::TrapAt> {
    use blaze_code::trap::{Reason, TrapAt, brk, is_ud2};

    let code = view.code();
    let at = usize::try_from(offset).ok()?;
    let (reason, after_call) = if view.is_x86_64() {
        if !is_ud2(code.get(at..)?) {
            return None;
        }
        let mut after = None;
        for i in 0..view.relocs() {
            let r = view.reloc(i);
            if r.in_relro || u64::from(r.at) + 4 != offset {
                continue;
            }
            let r_at = usize::try_from(r.at).expect("validated record index fits in usize");
            let is_call = match r.kind {
                RelocKind::Pc32 => r_at >= 1 && code.get(r_at - 1) == Some(&0xE8),
                RelocKind::GotPc32 => r_at >= 2 && code.get(r_at - 2..r_at) == Some(&[0xFF, 0x15]),
                _ => false,
            };
            if is_call && r.target != OWN_CODE && r.target != OWN_RELRO {
                let target = view.target(usize::try_from(r.target).expect("validated record index fits in usize"));
                if target.space == Space::Func || target.space.is_outside() {
                    after = Some(target.symbol);
                }
                break;
            }
        }
        (Reason::Unreachable, after)
    } else {
        if at % 4 != 0 {
            return None;
        }
        let word = u32::from_le_bytes(*code.get(at..)?.first_chunk::<4>()?);
        let reason = Reason::of(brk(word)?);
        let mut after = None;
        for i in 0..view.relocs() {
            let r = view.reloc(i);
            if r.in_relro {
                continue;
            }
            let ended_here = match r.kind {
                RelocKind::GotPageOff12 => u64::from(r.at) + 8 == offset && calls(code, r.at),
                RelocKind::Branch26 => u64::from(r.at) + 4 == offset,
                _ => false,
            };
            if ended_here && r.target != OWN_CODE && r.target != OWN_RELRO {
                let target = view.target(usize::try_from(r.target).expect("validated record index fits in usize"));
                if target.space == Space::Func || target.space.is_outside() {
                    after = Some(target.symbol);
                }
                break;
            }
        }
        (reason, after)
    };
    let construct = u32::try_from(at).ok().and_then(|at| view.trap_at(at));
    Some(TrapAt { reason, after_call, construct })
}
