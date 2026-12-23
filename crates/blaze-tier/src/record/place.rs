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
//! entry thunk (a load). A GOT `adrp` must have a matching load before the next page
//! definition of that register. It takes the word its first such `ldr` takes; an `ldr` whose
//! `adrp` also serves an `ldr` of the other answer is refused by name. Treating a load as a call
//! could leave a stale pointer; the rule only calls what the next instruction calls at once.
//!
//! Pure: it writes the bytes the caller hands it and nothing else; the caller does the cache
//! maintenance and the word's release store, as for `bzcode01`.

use blaze_code::a64::{
    ADD64, ADR, ADRP, B_OR_BL, BL, BLR, LDR64, LDST_UIMM, MOVK64, MOVN64, MOVZ64, NOP,
    adrp, expect, ldr_lo12, read32, write32,
};
use blaze_code::image::ImageError;
use blaze_code::place::{At, PlaceError, Words};
use blaze_code::record::{OWN_CODE, OWN_RELRO, PositionPart, Space, Symbol, Target};

use super::form::RecordView;
use super::RelocKind;
use crate::CallClobbers;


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
    let align = 1u64.checked_shl(u32::from(view.code_align()))
        .ok_or(ImageError::OutOfReach { symbol, at: at.code, what: "code alignment" })?;
    if !at.code.is_multiple_of(align) {
        return Err(PlaceError::Misaligned { symbol, what: "the code", at: at.code, align });
    }
    let align = 1u64.checked_shl(u32::from(view.relro_align()))
        .ok_or(ImageError::OutOfReach { symbol, at: at.relro, what: "relro alignment" })?;
    if !at.relro.is_multiple_of(align) {
        return Err(PlaceError::Misaligned { symbol, what: "the relro part", at: at.relro, align });
    }
    // Prove the run ranges before computing instruction PCs. Relro offsets
    // have no instruction PC, and can be much larger than the code.
    let end = |base: u64, len: usize, what: &'static str| {
        let len = u64::try_from(len).map_err(|_| ImageError::OutOfReach { symbol, at: base, what })?;
        base.checked_add(len)
            .ok_or(ImageError::OutOfReach { symbol, at: base, what })
    };
    let code_end = end(at.code, code.len(), "code extent")?;
    let relro_end = end(at.relro, relro.len(), "relro extent")?;
    if at.code.max(at.relro) < code_end.min(relro_end) {
        return Err(PlaceError::Site(ImageError::OutOfReach { symbol, at: at.relro, what: "disjoint code and relro" }));
    }
    code.copy_from_slice(view.code());
    relro.copy_from_slice(view.relro());
    // The slots first: the seal proved none shares a byte with a relocation or relro word.
    for (i, bytes) in values.chunks_exact(4).enumerate() {
        let row = view.position_slot(i);
        let resolved = read32(bytes, 0);
        if resolved == 0 {
            return Err(PlaceError::Site(ImageError::ZeroPosition { symbol, row }));
        }
        let part = match row.part {
            PositionPart::Code => &mut *code,
            PositionPart::Relro => &mut *relro,
        };
        write32(part, u64::from(row.at), resolved);
    }
    let mut write_relro = |offset: u32, value: u64| -> Result<(), PlaceError> {
        let outside = ImageError::OutOfReach { symbol, at: u64::from(offset), what: "relro word" };
        let start = usize::try_from(offset).map_err(|_| outside)?;
        let word = relro.get_mut(start..).and_then(|tail| tail.get_mut(..8)).ok_or(outside)?;
        word.copy_from_slice(&value.to_le_bytes());
        Ok(())
    };
    // Defer each GOT page until its first load chooses the word. A register
    // has only one current page, so repeated loads cost constant time each.
    let mut pages = [Got::Empty; 31];
    let mut scan_from: Option<usize> = None;
    for i in 0..view.relocs() {
        let r = view.reloc(i);
        let off = u64::from(r.at);
        // Code relocations are aligned and ordered. Relro offsets belong to
        // another section and must never advance the instruction cursor.
        if !r.in_relro && (scan_from.is_some() || r.kind == RelocKind::GotPage21) {
            let end = usize::try_from(r.at).map_err(|_| unpaired(symbol, off))?;
            if let Some(start) = scan_from {
                let gap = view.code().get(start..end).ok_or_else(|| unpaired(symbol, off))?;
                // A position patch can change the instruction's destinations.
                if !values.is_empty() && code.get(start..end) != Some(gap) {
                    Got::invalidate_all(&mut pages, symbol)?;
                } else {
                    Got::scan(&mut pages, gap, symbol, off)?;
                }
            }
            scan_from = Some(end.checked_add(4).ok_or_else(|| unpaired(symbol, off))?);
        }
        let resolve = |words: &mut dyn Words| address(view, words, at, r.target, r.addend, off, symbol);
        match r.kind {
            RelocKind::Page21 => {
                let inst = expect(code, off, ADRP, symbol, "adrp")?;
                Got::clobber(&mut pages, inst & 31, symbol)?;
                let to = resolve(words)?;
                write32(code, off, adrp(inst, at.code.strict_add(off), to, symbol)?);
            }
            RelocKind::PageOff12 { scale } => {
                let inst = read32(code, off);
                let to = resolve(words)?;
                let patched = page_offset(inst, scale, to, off, symbol)?;
                if inst & ADD64.0 == ADD64.1 || loads_gpr(inst) {
                    Got::clobber(&mut pages, inst & 31, symbol)?;
                }
                write32(code, off, patched);
            }
            RelocKind::Branch26 => {
                let inst = expect(code, off, B_OR_BL, symbol, "b or bl")?;
                if scan_from.is_some() {
                    if inst & BL.0 == BL.1 {
                        Got::call(&mut pages, symbol)?;
                    } else {
                        Got::invalidate_all(&mut pages, symbol)?;
                    }
                }
                let to = resolve(words)?;
                let delta = i128::from(to).strict_sub(i128::from(at.code.strict_add(off)));
                if delta % 4 != 0 || !(-(1i128 << 27)..(1i128 << 27)).contains(&delta) {
                    return Err(PlaceError::Site(ImageError::OutOfReach { symbol, at: off, what: "b/bl (128 MiB)" }));
                }
                let imm26 = u32::try_from((delta >> 2) & 0x03FF_FFFF)
                    .map_err(|_| ImageError::OutOfReach { symbol, at: off, what: "branch immediate" })?;
                write32(code, off, (inst & 0xFC00_0000) | imm26);
            }
            RelocKind::GotPage21 => {
                let inst = expect(code, off, ADRP, symbol, "adrp")?;
                let rd = usize::try_from(inst & 31).map_err(|_| unpaired(symbol, off))?;
                let page = pages.get_mut(rd).ok_or_else(|| unpaired(symbol, off))?;
                page.finish(symbol)?;
                *page = Got::Pending { target: r.target, at: off };
            }
            RelocKind::GotPageOff12 => {
                let inst = expect(code, off, LDR64, symbol, "ldr")?;
                let rn = usize::try_from((inst >> 5) & 31).map_err(|_| unpaired(symbol, off))?;
                let page = pages.get_mut(rn).ok_or_else(|| unpaired(symbol, off))?;
                let call = calls(view.code(), r.at);
                // A source-position patch must not create or erase the BLR
                // that selects a call slot instead of the stable thunk.
                if calls(code, r.at) != call {
                    return Err(unpaired(symbol, off));
                }
                let word = match *page {
                    Got::Pending { target, at: start } if target == r.target => {
                        let word = import_word(view, words, target, call, symbol, off)?;
                        let patched = adrp(read32(code, start), at.code.strict_add(start), word, symbol)?;
                        write32(code, start, patched);
                        *page = Got::Resolved { target, call, word };
                        word
                    }
                    Got::Resolved { target, call: first, word } if target == r.target && first == call => word,
                    Got::Empty | Got::Pending { .. } | Got::Resolved { .. } => return Err(unpaired(symbol, off)),
                };
                // Read the base first. A load back into its own base consumes
                // the page, and a different destination can kill another page.
                Got::clobber(&mut pages, inst & 31, symbol)?;
                // The gap scan observes the BLR itself before the next code
                // relocation, just like a BLR without a relocated load.
                write32(code, off, ldr_lo12(inst, word));
            }
            RelocKind::Abs64 => {
                let value = resolve(words)?;
                write_relro(r.at, value)?;
            }
            RelocKind::Pc32 => {
                let base = match r.target {
                    OWN_CODE => at.code,
                    OWN_RELRO => at.relro,
                    index => words.value(placement_target(view, index, symbol, off)?)?,
                };
                let disp = x64_disp32(at.code.strict_add(off), base, r.addend, off, symbol, "x86-64 pc32 (±2 GiB)")?;
                write32(code, off, disp);
            }
            RelocKind::GotPc32 => {
                let invalid = ImageError::NotInstruction {
                    symbol,
                    at: off,
                    want: "x86-64 GOT call/jmp (FF 15 / FF 25) or mov r64, [rip+disp32] (48/4C 8B)",
                };
                let end = usize::try_from(r.at).map_err(|_| invalid)?;
                let prefix = view.code().get(..end).ok_or(invalid)?;
                let (is_call, width) = match prefix {
                    [.., 0xFF, 0x15 | 0x25] => (true, 2),
                    [.., rex, 0x8B, mode] if *rex & 0xFB == 0x48 && *mode & 0xC7 == 0x05 => (false, 3),
                    _ => return Err(invalid.into()),
                };
                let start = end.checked_sub(width).ok_or(invalid)?;
                if code.get(start..end) != prefix.get(start..) {
                    return Err(invalid.into());
                }
                let word = import_word(view, words, r.target, is_call, symbol, off)?;
                let disp = x64_disp32(at.code.strict_add(off), word, r.addend, off, symbol, "x86-64 gotpc32 (±2 GiB)")?;
                write32(code, off, disp);
            }
        }
    }
    for page in &pages {
        page.finish(symbol)?;
    }
    for w in 0..view.words() {
        let word = view.word(w);
        let filled = address(view, words, at, word.target, word.addend, u64::from(word.at), symbol)?;
        write_relro(word.at, filled)?;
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
    let adjusted = i128::from(to).strict_add(i128::from(addend));
    // RIP points past the field. Check the effective address, including the
    // +4 bias, so a valid -4 addend on a low address remains representable.
    if u64::try_from(adjusted.strict_add(4)).is_err() {
        return Err(PlaceError::Site(ImageError::OutOfReach { symbol, at: off, what }));
    }
    let delta = adjusted.strict_sub(i128::from(pc));
    i32::try_from(delta)
        .map(i32::cast_unsigned)
        .map_err(|_| PlaceError::Site(ImageError::OutOfReach { symbol, at: off, what }))
}

fn checked_target(view: &RecordView<'_>, index: u32) -> Option<Target> {
    let Ok(slot) = usize::try_from(index) else { return None };
    (slot < view.targets()).then(|| view.target(slot))
}

fn placement_target(view: &RecordView<'_>, index: u32, symbol: Symbol, off: u64) -> Result<Target, ImageError> {
    checked_target(view, index).ok_or(ImageError::OutOfReach { symbol, at: off, what: "target table index" })
}

/// The address an address relocation names, its addend added: the record's own code or relro
/// byte, or the target's value (a function's entry thunk, a static's or vtable's address, a C
/// name's address; for `Abs64` on a thread-local, its offset). The seal refused a thread-local
/// under any other kind and an outside name with an addend.
fn address(
    view: &RecordView<'_>,
    words: &mut dyn Words,
    at: At,
    target: u32,
    addend: i64,
    off: u64,
    symbol: Symbol,
) -> Result<u64, PlaceError> {
    let base = match target {
        OWN_CODE => at.code,
        OWN_RELRO => at.relro,
        index => {
            let t = placement_target(view, index, symbol, off)?;
            let value = words.value(t)?;
            // TLS holds a signed offset in a word, not a virtual address.
            if t.space == Space::Tls {
                return value.cast_signed().checked_add(addend).map(i64::cast_unsigned)
                    .ok_or(PlaceError::Site(ImageError::OutOfReach { symbol, at: off, what: "TLS offset plus addend" }));
            }
            value
        }
    };
    base.checked_add_signed(addend)
        .ok_or(PlaceError::Site(ImageError::OutOfReach { symbol, at: off, what: "address plus addend" }))
}

/// The page offset of `to` in an `add` (scale 0) or a load or store of `1 << scale` bytes.
/// Public for blaze-export optimized.rs, which completes `PageOff12` the same way.
pub fn page_offset(inst: u32, scale: u8, to: u64, off: u64, symbol: Symbol) -> Result<u32, PlaceError> {
    let is_add = inst & ADD64.0 == ADD64.1;
    let is_ldst = inst & LDST_UIMM.0 == LDST_UIMM.1;
    let fits = match (is_add, is_ldst) {
        (true, _) => scale == 0,
        (false, true) => access_log2(inst) == Some(u32::from(scale)),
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
    let scale = u32::from(scale);
    let align = 1u64.checked_shl(scale)
        .ok_or(ImageError::OutOfReach { symbol, at: off, what: "page offset scale" })?;
    if !lo.is_multiple_of(align) {
        return Err(PlaceError::Misaligned { symbol, what: "a page offset's target", at: to, align });
    }
    let imm12 = u32::try_from(lo.strict_shr(scale))
        .map_err(|_| ImageError::OutOfReach { symbol, at: off, what: "page offset" })?;
    Ok((inst & !(0xFFF << 10)) | (imm12 << 10))
}

/// The log2 of the bytes a load or store (unsigned offset) moves: `size`, or 4 for a 128-bit
/// vector register (`V` set, `size` 0, `opc` bit 1 set).
fn access_log2(inst: u32) -> Option<u32> {
    let size = inst >> 30;
    let vector = (inst >> 26) & 1 == 1;
    let opc = (inst >> 22) & 3;
    // High opc encodes Q, sign-extending loads, prefetch or reserved
    // instructions. Only the first two move a register's worth of data.
    if opc < 2 {
        Some(size)
    } else if vector {
        (size == 0).then_some(4)
    } else {
        (size < 2 || (size == 2 && opc == 2)).then_some(size)
    }
}

/// For a validated unsigned-offset access, only integer loads (including
/// sign-extending loads) write Rt. Stores and SIMD accesses preserve GPRs.
fn loads_gpr(inst: u32) -> bool {
    inst & (1 << 26) == 0 && (inst >> 22) & 3 != 0
}

/// Whether the `ldr` at `ldr_at` loads x16 or x17 and the next instruction is `blr` of it.
/// Public for blaze-export optimized.rs, which relaxes exactly these GOT pairs into `bl`.
pub fn calls(code: &[u8], ldr_at: u32) -> bool {
    if ldr_at % 4 != 0 {
        return false;
    }
    let Ok(at) = usize::try_from(ldr_at) else { return false };
    let Some(pair) = code.get(at..).and_then(|tail| tail.first_chunk::<8>()) else { return false };
    let ldr = read32(pair, 0);
    let t = ldr & 0x1F;
    ldr & LDR64.0 == LDR64.1 && matches!(t, 16 | 17) && read32(pair, 4) == BLR.1 | (t << 5)
}

#[derive(Clone, Copy)]
enum Got {
    Empty,
    Pending { target: u32, at: u64 },
    Resolved { target: u32, call: bool, word: u64 },
}

impl Got {
    /// Only carry a page through instructions whose GPR writes are known.
    /// A branch without a return edge or an unknown encoding ends every page.
    fn scan(pages: &mut [Got; 31], gap: &[u8], symbol: Symbol, off: u64) -> Result<(), PlaceError> {
        for bytes in gap.chunks(4) {
            let word = bytes.try_into().map_err(|_| unpaired(symbol, off))?;
            let inst = u32::from_le_bytes(word);
            if inst & BL.0 == BL.1 || inst & BLR.0 == BLR.1 {
                Self::call(pages, symbol)?;
            } else if inst & LDST_UIMM.0 == LDST_UIMM.1 && access_log2(inst).is_some() {
                if loads_gpr(inst) {
                    Self::clobber(pages, inst & 31, symbol)?;
                }
            } else if [ADR, ADRP, ADD64, MOVZ64, MOVK64, MOVN64]
                .into_iter().any(|(mask, opcode)| inst & mask == opcode)
            {
                Self::clobber(pages, inst & 31, symbol)?;
            } else if inst != NOP {
                return Self::invalidate_all(pages, symbol);
            }
        }
        Ok(())
    }

    fn call(pages: &mut [Got; 31], symbol: Symbol) -> Result<(), PlaceError> {
        for reg in 0u8..31 {
            if CallClobbers::C_ABI_ARM64.clobbers_gpr(reg) {
                Self::clobber(pages, u32::from(reg), symbol)?;
            }
        }
        Ok(())
    }

    fn invalidate_all(pages: &mut [Got; 31], symbol: Symbol) -> Result<(), PlaceError> {
        for page in pages {
            page.finish(symbol)?;
            *page = Got::Empty;
        }
        Ok(())
    }

    fn clobber(pages: &mut [Got; 31], register: u32, symbol: Symbol) -> Result<(), PlaceError> {
        let rd = usize::try_from(register).map_err(|_| ImageError::OutOfReach {
            symbol, at: u64::from(register), what: "GOT register index",
        })?;
        if let Some(page) = pages.get_mut(rd) {
            page.finish(symbol)?;
            *page = Got::Empty;
        }
        Ok(())
    }

    fn finish(self, symbol: Symbol) -> Result<(), PlaceError> {
        match self {
            Got::Pending { at, .. } => Err(unpaired(symbol, at)),
            Got::Empty | Got::Resolved { .. } => Ok(()),
        }
    }
}

fn unpaired(symbol: Symbol, at: u64) -> PlaceError {
    PlaceError::Site(ImageError::NotInstruction {
        symbol,
        at,
        want: "GOT adrp and ldr sharing a register, target and call or load role",
    })
}

fn import_word(
    view: &RecordView<'_>,
    words: &mut dyn Words,
    index: u32,
    call: bool,
    symbol: Symbol,
    off: u64,
) -> Result<u64, PlaceError> {
    let target = placement_target(view, index, symbol, off)?;
    if call && target.space == Space::Tls {
        return Err(PlaceError::Site(ImageError::NotInstruction {
            symbol,
            at: off,
            want: "a load (a thread-local cannot be called)",
        }));
    }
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
    let Ok(at) = usize::try_from(offset) else { return None };
    let (reason, after_call) = if view.is_x86_64() {
        if !is_ud2(code.get(at..)?) {
            return None;
        }
        let mut after = None;
        for i in 0..view.relocs() {
            let r = view.reloc(i);
            if r.in_relro || u64::from(r.at).strict_add(4) != offset {
                continue;
            }
            let Ok(r_at) = usize::try_from(r.at) else { return None };
            let is_call = match r.kind {
                RelocKind::Pc32 => code.get(..r_at)?.ends_with(&[0xE8]),
                RelocKind::GotPc32 => code.get(..r_at)?.ends_with(&[0xFF, 0x15]),
                RelocKind::Page21 | RelocKind::PageOff12 { .. } | RelocKind::GotPage21
                | RelocKind::GotPageOff12 | RelocKind::Branch26 | RelocKind::Abs64 => false,
            };
            if is_call && r.target != OWN_CODE && r.target != OWN_RELRO {
                let target = checked_target(view, r.target)?;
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
                RelocKind::GotPageOff12 => u64::from(r.at).strict_add(8) == offset && calls(code, r.at),
                RelocKind::Branch26 => u64::from(r.at).strict_add(4) == offset && read32(code, u64::from(r.at)) & BL.0 == BL.1,
                RelocKind::Page21 | RelocKind::PageOff12 { .. } | RelocKind::GotPage21
                | RelocKind::Pc32 | RelocKind::GotPc32 | RelocKind::Abs64 => false,
            };
            if ended_here && r.target != OWN_CODE && r.target != OWN_RELRO {
                let target = checked_target(view, r.target)?;
                if target.space == Space::Func || target.space.is_outside() {
                    after = Some(target.symbol);
                }
                break;
            }
        }
        (reason, after)
    };
    let Ok(site) = u32::try_from(at) else { return None };
    let construct = view.trap_at(site);
    Some(TrapAt { reason, after_call, construct })
}
