//! The record form's promise, checked from a record's bytes alone (docs/plan/design/run.md,
//! "End state", "The code record"): no instruction of a code record loads a literal word, and
//! every `adrp` begins a site row of the kind it is written as. [`emit_record_measured`] gives
//! the count of instruction bytes at the code's start that [`no_address_word`] needs (what
//! follows them is the function's data holding no address).
//!
//! The emitter's own tests check more (record_tests.rs `holds`: the data after the
//! instructions, the round trip); this is the part a caller outside the crate checks a record
//! by, for every function a run path builds (crates/blaze-ladder/tests/code_records.rs).

use core::fmt;

use blaze_code::record::TrapSource;
use blaze_lir::Verified;
use blaze_own::Alloc;
use blaze_tier::record::{Emitted, RecordView, RelocKind};

use crate::{BULK_INLINE_MOST, Called, Isa, Names, RecordEmitError, RoutinePlaces, record::emit_record_sourced};

/// [`crate::emit_record`], and the bytes of instructions at the start of the record's code;
/// the routines the record calls ([`Called`]) last. Each of the build's `traps` becomes its
/// `unreachable`'s trap row (blaze-code record.rs `TrapSource`).
pub fn emit_record_measured<'a>(
    func: Verified<'_>,
    names: &dyn Names,
    routines: &RoutinePlaces,
    isa: Isa,
    traps: &[TrapSource],
    alloc: Alloc<'a>,
) -> Result<(Emitted<'a>, u32, Called), RecordEmitError> {
    emit_record_sourced(func, names, routines, isa, BULK_INLINE_MOST, traps, alloc)
}

/// The first broken promise of a record's instructions, by its offset in the code.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AddressWord {
    /// `insts` is not a whole number of instructions inside the code's `code` bytes.
    Instructions { insts: u32, code: u32 },
    /// A load of a literal word (A64 "load register (literal)") at `at`: an address the
    /// placement would have to fill.
    LiteralLoad { at: u32 },
    /// An `adr` at `at` reaches `to`, outside the data after the instructions.
    AdrOutside { at: u32, to: i64 },
    /// An `adrp` at `at` that no site row names, or a site row past the last `adrp`.
    UnnamedPage { at: u32 },
    /// The site at `at` is not written as its kind says (`what`: the instruction expected).
    SiteForm { at: u32, what: &'static str },
}

impl fmt::Display for AddressWord {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let rule = "a code record holds no address (run.md, \"The code record\")";
        match *self {
            AddressWord::Instructions { insts, code } => write!(f, "{insts} bytes of instructions in {code} bytes of code: {rule}"),
            AddressWord::LiteralLoad { at } => write!(f, "a load of a literal word at code byte {at}: {rule}"),
            AddressWord::AdrOutside { at, to } => write!(f, "the `adr` at code byte {at} reaches {to}, not the function's own data: {rule}"),
            AddressWord::UnnamedPage { at } => write!(f, "an `adrp` at code byte {at} with no site row (or a site row with no `adrp`): {rule}"),
            AddressWord::SiteForm { at, what } => write!(f, "the site at code byte {at} is not `{what}`: {rule}"),
        }
    }
}

impl core::error::Error for AddressWord {}

fn inst(code: &[u8], at: usize) -> u32 {
    u32::from_le_bytes([code[at], code[at + 1], code[at + 2], code[at + 3]])
}

/// Where an `adr` at `at` reaches: its own offset, or for the far own-data form (pass/reach.rs:
/// `adr xD, #0; movz x10, #lo; movk x10, #hi, lsl #16; add xD, xD, x10`, the whole form inside
/// the first `end` bytes) the `adr`'s offset plus `hi << 16 | lo`. `word` is the `adr`.
pub(crate) fn adr_reaches(code: &[u8], end: usize, at: usize, word: u32) -> i64 {
    // `adr`: 21 signed bits, the low 2 in 29..31.
    let imm = (((word >> 5) & 0x7_ffff) << 2) | ((word >> 29) & 3);
    let near = at as i64 + i64::from(((imm << 11) as i32) >> 11);
    let rd = word & 31;
    if imm != 0 || at + 16 > end {
        return near;
    }
    let (movz, movk, add) = (inst(code, at + 4), inst(code, at + 8), inst(code, at + 12));
    let (lo, hi) = ((movz >> 5) & 0xffff, (movk >> 5) & 0xffff);
    let far = movz == crate::enc::movz(crate::enc::X10, lo, 0)
        && movk == crate::enc::movk(crate::enc::X10, hi, 1)
        && add == crate::enc::add(rd, rd, crate::enc::X10);
    match far {
        true => at as i64 + i64::from((hi << 16) | lo),
        false => near,
    }
}

/// Checks the first `insts` bytes of `view`'s code (the instructions): no load of a literal
/// word (bits 29..27 `011`, bits 25..24 `00`); every `adr` reaches the data after the
/// instructions (the far form's `adr` with its offset added: [`adr_reaches`]); every `adrp` is
/// the first instruction of the next site row, written with a zero page and followed by
/// `ldr xD, [xN]` (a load site, `Rn = xN`, zero offset, `Rt = xD`), `ldr x16, [x16]; blr x16`
/// (a call site), or `add xD, xN, #0` (a relro site, `Rn = xN`, zero offset, `Rd = xD`); and no
/// site row is left over. The number of sites on success.
pub fn no_address_word(view: &RecordView<'_>, insts: u32) -> Result<usize, AddressWord> {
    let code = view.code();
    let end = insts as usize;
    if view.is_x86_64() {
        if end > code.len() {
            return Err(AddressWord::Instructions { insts, code: code.len() as u32 });
        }
        let mut sites = 0usize;
        for i in 0..view.relocs() {
            let r = view.reloc(i);
            if r.in_relro {
                continue;
            }
            if !matches!(r.kind, RelocKind::Pc32 | RelocKind::GotPc32) || (r.at as usize) + 4 > end {
                return Err(AddressWord::SiteForm { at: r.at, what: "x86-64 Pc32 or GotPc32 inside code" });
            }
            sites += 1;
        }
        return Ok(sites);
    }
    if end % 4 != 0 || end > code.len() {
        return Err(AddressWord::Instructions { insts, code: code.len() as u32 });
    }
    let next_code_reloc = |mut idx: usize| -> Option<usize> {
        while idx < view.relocs() {
            if !view.reloc(idx).in_relro {
                return Some(idx);
            }
            idx += 1;
        }
        None
    };
    let (mut at, mut reloc_idx, mut sites) = (0usize, next_code_reloc(0), 0usize);
    while at < end {
        let word = inst(code, at);
        let here = at as u32;
        if word & 0x3b00_0000 == 0x1800_0000 {
            return Err(AddressWord::LiteralLoad { at: here });
        }
        if word & 0x9f00_0000 == 0x1000_0000 {
            let to = adr_reaches(code, end, at, word);
            if to < end as i64 || to > code.len() as i64 {
                return Err(AddressWord::AdrOutside { at: here, to });
            }
        }
        if let Some(ri) = reloc_idx
            && view.reloc(ri).at == here
            && view.reloc(ri).kind == RelocKind::Branch26
        {
            sites += 1;
            reloc_idx = next_code_reloc(ri + 1);
            at += 4;
            continue;
        }
        if word & 0x9f00_0000 != 0x9000_0000 {
            at += 4;
            continue;
        }
        let Some(ri) = reloc_idx else {
            return Err(AddressWord::UnnamedPage { at: here });
        };
        let row = view.reloc(ri);
        if row.at != here {
            return Err(AddressWord::UnnamedPage { at: here });
        }
        let rd = word & 31;
        if word != 0x9000_0000 | rd {
            return Err(AddressWord::SiteForm { at: here, what: "adrp xN, 0" });
        }
        let Some(ri2) = next_code_reloc(ri + 1) else {
            return Err(AddressWord::SiteForm { at: here, what: "low-12 relocation after adrp" });
        };
        let row2 = view.reloc(ri2);
        if at + 8 > end || row2.at != here + 4 {
            return Err(AddressWord::SiteForm { at: here, what: "a whole site inside the instructions" });
        }
        let second = inst(code, at + 4);
        match (row.kind, row2.kind) {
            (RelocKind::Page21, RelocKind::PageOff12 { scale: 0 }) => {
                if (second & !0x1f) != (0x9100_0000 | (rd << 5)) || (second & 0x1f) == 31 {
                    return Err(AddressWord::SiteForm { at: here, what: "add xD, xN, #0" });
                }
                at += 8;
            }
            (RelocKind::Page21, RelocKind::PageOff12 { scale: 3 }) => {
                if (second & !0x1f) != (0xf940_0000 | (rd << 5)) {
                    return Err(AddressWord::SiteForm { at: here, what: "ldr xD/xzr, [xN]" });
                }
                at += 8;
            }
            (RelocKind::GotPage21, RelocKind::GotPageOff12) => {
                if (second & !0x1f) != (0xf940_0000 | (rd << 5)) || (second & 0x1f) == 31 {
                    return Err(AddressWord::SiteForm { at: here, what: "ldr xD, [xN]" });
                }
                let is_call = rd == 16 && (second & 0x1f) == 16 && at + 12 <= end && inst(code, at + 8) == blaze_code::a64::BLR_X16;
                at += if is_call { 12 } else { 8 };
            }
            _ => {
                return Err(AddressWord::SiteForm { at: here, what: "Page21+PageOff12 or GotPage21+GotPageOff12" });
            }
        }
        sites += 1;
        reloc_idx = next_code_reloc(ri2 + 1);
    }
    if let Some(ri) = reloc_idx {
        return Err(AddressWord::UnnamedPage { at: view.reloc(ri).at });
    }
    Ok(sites)
}
