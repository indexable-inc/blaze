//! The bytes a platform's unwinder reads for one placed record (run.md, "End state", "Panics"):
//! a CIE, its one FDE, the zero length that ends a run of entries, and the record's
//! language-specific data area (LSDA), made from the record's unwind rows ([`crate::unwind`]).
//! Sans-IO: addresses in, bytes out; the launcher copies them where it said they would be and
//! tells the unwinder (blaze-launch-rt code_unwind.rs).
//!
//! # The references, and what is mirrored
//!
//! The CIE and FDE are `.eh_frame`'s form: DWARF 5 section 6.4.1 ("Structure of Call Frame
//! Information") with the Linux Standard Base's `.eh_frame` changes (a CIE id of 0, the FDE's
//! CIE pointer counted back from its own field, the `z` augmentation and its `P`, `L`, `R`
//! letters). Every address is `DW_EH_PE_absptr` (8 bytes as they are): the bytes are made for
//! the one address the launcher will copy them to, so nothing in them is relative.
//!
//! The LSDA is the Itanium C++ ABI's exception table in exactly the form the pinned library's
//! personality routine parses (library/std/src/sys/personality/dwarf/eh.rs, `find_eh_action`,
//! nightly-2026-10-27). Its steps and what is written for each:
//!
//! - `let start_encoding = reader.read::<u8>(); if start_encoding != DW_EH_PE_omit {..} else
//!   { func_start }`: `DW_EH_PE_omit`, so landings are offsets from the function's start.
//! - `let ttype_encoding = reader.read::<u8>(); if ttype_encoding != DW_EH_PE_omit {
//!   reader.read_uleb128(); }`: `DW_EH_PE_udata4` and the type table's offset when a row
//!   catches or terminates, else `DW_EH_PE_omit`.
//! - `reader.read::<u8>()` (the call-site encoding): `DW_EH_PE_udata4`; then
//!   `let call_site_table_length = reader.read_uleb128();`.
//! - per row: `let cs_start = read_encoded_offset(..); let cs_len = ..; let cs_lpad = ..;
//!   let cs_action_entry = reader.read_uleb128();`, sorted by start ("Callsite table is sorted
//!   by cs_start, so if we've passed the ip, we may stop searching").
//! - `if cs_lpad == 0 { return Ok(EHAction::None) }`: [`Action::Continue`].
//! - `if cs_action_entry == 0 { EHAction::Cleanup(lpad) }`: [`Action::Cleanup`].
//! - A nonzero `cs_action_entry` is a one-based byte offset into the action table. Read
//!   `ttype_index = read_sleb128(); next_action = read_sleb128();` with `ttype_index > 0`
//!   `EHAction::Catch` and negative `EHAction::Filter`: [`Action::Catch`] is the record
//!   `(1, 0)` (type 1: the catch-all, a null entry in the type table), [`Action::Terminate`]
//!   the record `(-1, 0)` (an empty exception specification at the type table's base).
//! - The routine finds `ip` as `ip.wrapping_sub(1)` of the return address ("The return
//!   address points 1 byte past the call instruction"), so a row covers its call instruction.

use core::fmt;

use blaze_own::blaze_int::Cast;

use crate::ByteSink;

use crate::unwind::{Action, Frame, INST, Unwind, reg};

/// `DW_EH_PE_absptr`, `DW_EH_PE_udata4`, `DW_EH_PE_omit`.
pub const ABSPTR: u8 = 0x00;
pub const UDATA4: u8 = 0x03;
pub const OMIT: u8 = 0xff;

/// The call frame instructions used (DWARF 5 section 6.4.2).
pub const CFA_ADVANCE_LOC: u8 = 0x40;
pub const CFA_OFFSET: u8 = 0x80;
pub const CFA_OFFSET_EXTENDED: u8 = 0x05;
pub const CFA_DEF_CFA: u8 = 0x0c;
pub const CFA_DEF_CFA_REGISTER: u8 = 0x0d;
pub const CFA_DEF_CFA_OFFSET: u8 = 0x0e;
pub const CFA_NOP: u8 = 0x00;

/// The CIE's factors: an advance counts instructions; an offset counts 8-byte words down.
pub const CODE_ALIGN: u64 = {
    let bytes = INST.to_le_bytes();
    u64::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3], 0, 0, 0, 0])
};
pub const DATA_ALIGN: i64 = -8;

/// Where the record's code is, and the routine its landings need.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Placed {
    /// The address the entry's bytes will be copied to.
    pub entry_at: u64,
    /// The address of the record's first code byte.
    pub code_at: u64,
    /// The program's personality routine (its `eh_personality` lang item's entry thunk): asked
    /// only when a row lands.
    pub personality: Option<u64>,
}

/// Where the parts of an entry [`entry`] wrote are, as offsets in its bytes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Entry {
    /// The FDE: what Apple's unwinder is told of; an ELF unwinder of the whole run (offset 0).
    pub fde: usize,
    /// The LSDA, when a row lands.
    pub lsda: Option<usize>,
}

/// Why no entry was made.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EhError {
    /// The record has no frame description: nothing can be unwound through it.
    NoFrame,
    /// A row lands and the run gave no personality routine.
    NoPersonality,
    /// A length is past what its field holds.
    TooLarge { what: &'static str },
}

impl fmt::Display for EhError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EhError::NoFrame => write!(f, "a code record with no frame description has no unwind entry (blaze-code unwind.rs, \"The frame word\")"),
            EhError::NoPersonality => write!(f, "a code record's pads land, and the run named no personality routine (the program's `eh_personality` lang item)"),
            EhError::TooLarge { what } => write!(f, "an unwind entry's {what} is past what its field holds"),
        }
    }
}

impl core::error::Error for EhError {}

fn leb(out: &mut impl ByteSink, (bytes, len): ([u8; blaze_leb128::MAX_LEN], usize)) {
    out.extend_from_slice(&bytes[..len]);
}

/// Ends the CIE or FDE that began at `start`: pads it with `DW_CFA_nop` to a multiple of 8
/// bytes (the address size, DWARF 5 section 6.4.1) and writes its length, which counts what
/// follows the length field.
fn finish(out: &mut impl ByteSink, start: usize) -> Result<(), EhError> {
    while out.bytes_mut().len() % 8 != start % 8 {
        out.push(CFA_NOP);
    }
    let entry = out.bytes_mut().get_mut(start..).ok_or(EhError::TooLarge { what: "CIE or FDE" })?;
    let (field, rest) = entry.split_at_mut_checked(4).ok_or(EhError::TooLarge { what: "CIE or FDE" })?;
    let len = u32::try_from(rest.len()).map_err(|_| EhError::TooLarge { what: "CIE or FDE" })?;
    field.copy_from_slice(&len.to_le_bytes());
    Ok(())
}

/// `DW_CFA_offset` of `reg` at `CFA - 8 * words` (the data factor is -8).
fn offset(out: &mut impl ByteSink, reg: u16, words: u64) {
    match reg < 64 {
        true => out.push(CFA_OFFSET | reg.to_le_bytes()[0]),
        false => {
            out.push(CFA_OFFSET_EXTENDED);
            leb(out, blaze_leb128::encode_u64(u64::from(reg)));
        }
    }
    leb(out, blaze_leb128::encode_u64(words));
}

/// System V AMD64 DWARF register numbers (`rbp`, `rsp`, `rip`) and callee-saved GPRs in prologue
/// push order (`rbx`, `r12`..`r15`), matching `Frame::x_pairs` bits `0..5`.
pub const X64_DWARF_RBP: u16 = 6;
pub const X64_DWARF_RSP: u16 = 7;
pub const X64_DWARF_RIP: u16 = 16;
pub const X64_SAVED: [u16; 5] = [3, 12, 13, 14, 15];

/// Callee-saved System V AMD64 DWARF register numbers pushed by `frame` in prologue order.
pub fn x64_pushes(frame: Frame) -> impl Iterator<Item = u16> {
    assert!(frame.word().is_ok(), "invalid x86-64 frame bits: {frame:?}");
    assert_eq!(frame.d_pairs, 0, "System V AMD64 has no saved D pairs");
    X64_SAVED.into_iter().zip([1, 2, 4, 8, 16]).filter_map(move |(reg, bit)| (frame.x_pairs & bit != 0).then_some(reg))
}

/// The FDE's instructions for `frame` on AArch64 (unwind.rs, "The frame word"): after instruction 0
/// the frame address is `sp + 16` with `x29`, `x30` saved below it; after instruction 1 it is
/// `x29 + 16`; after the `k`th pair's `stp`, its registers are saved at `CFA - 32 - 16k` (the
/// first [`Frame::pairs`] names) and `CFA - 24 - 16k` (the second): x20 below x19.
pub fn frame_program(frame: Frame, out: &mut impl ByteSink) {
    assert!(frame.word().is_ok(), "invalid AArch64 frame bits: {frame:?}");
    out.push(CFA_ADVANCE_LOC | 1);
    out.push(CFA_DEF_CFA_OFFSET);
    leb(out, blaze_leb128::encode_u64(16));
    offset(out, reg::FP, 2);
    offset(out, reg::LR, 1);
    out.push(CFA_ADVANCE_LOC | 1);
    out.push(CFA_DEF_CFA_REGISTER);
    leb(out, blaze_leb128::encode_u64(u64::from(reg::FP)));
    for (words, (at_lower, at_higher)) in (4u64..).step_by(2).zip(frame.pairs()) {
        out.push(CFA_ADVANCE_LOC | 1);
        offset(out, at_lower, words);
        offset(out, at_higher, words.strict_sub(1));
    }
}

/// The FDE's instructions for `frame` on System V AMD64 (`x86_64`): after `push rbp` (1 byte)
/// CFA is `rsp + 16` with `rbp` at `CFA - 16`; after `mov rbp, rsp` (3 bytes) CFA is `rbp + 16`;
/// after the `k`th callee-saved push (1 byte for `rbx` = reg 3, 2 bytes for `r12`..`r15`), that
/// register is at `CFA - 24 - 8k`.
pub fn x64_frame_program(frame: Frame, out: &mut impl ByteSink) {
    let pushes = x64_pushes(frame);
    out.push(CFA_ADVANCE_LOC | 1);
    out.push(CFA_DEF_CFA_OFFSET);
    leb(out, blaze_leb128::encode_u64(16));
    offset(out, X64_DWARF_RBP, 2);
    out.push(CFA_ADVANCE_LOC | 3);
    out.push(CFA_DEF_CFA_REGISTER);
    leb(out, blaze_leb128::encode_u64(u64::from(X64_DWARF_RBP)));
    for (words, reg_num) in (3u64..).zip(pushes) {
        out.push(CFA_ADVANCE_LOC | if reg_num == 3 { 1 } else { 2 });
        offset(out, reg_num, words);
    }
}

/// Clears `out` and writes the entry of `unwind`'s record placed as `at` says: a CIE (with a
/// personality and an LSDA encoding when a row lands), the FDE, a zero length ending the run,
/// then the LSDA. Supports both AArch64 (`!unwind.is_x86_64()`) and System V AMD64
/// (`unwind.is_x86_64()`). The same rows and addresses give the same bytes.
pub fn entry(unwind: &Unwind<'_>, at: Placed, out: &mut impl ByteSink) -> Result<Entry, EhError> {
    let frame = unwind.frame().ok_or(EhError::NoFrame)?;
    // The unwinder computes the exclusive PC limit from the two FDE fields.
    at.code_at.checked_add(u64::from(unwind.code_len())).ok_or(EhError::TooLarge { what: "code end" })?;
    let personality = match unwind.lands() {
        true => Some(at.personality.ok_or(EhError::NoPersonality)?),
        false => None,
    };
    let is_x64 = unwind.is_x86_64();
    out.clear();
    // The CIE: its length (by `finish`), id 0, version 1, the augmentation, the factors, the
    // return address register (`x30` on AArch64; `rip` = 16 on x86-64), the augmentation data,
    // then the initial CFA rule (`sp + 0` on AArch64; `rsp + 8`, `rip` at `CFA - 8` on x86-64).
    out.extend_from_slice(&[0; 8]);
    out.push(1);
    out.extend_from_slice(if personality.is_some() { b"zPLR\0" } else { b"zR\0" });
    leb(out, blaze_leb128::encode_u64(if is_x64 { 1 } else { CODE_ALIGN }));
    leb(out, blaze_leb128::encode_i64(DATA_ALIGN));
    leb(out, blaze_leb128::encode_u64(u64::from(if is_x64 { X64_DWARF_RIP } else { reg::LR })));
    match personality {
        Some(routine) => {
            leb(out, blaze_leb128::encode_u64(1 + 8 + 1 + 1));
            out.push(ABSPTR);
            out.extend_from_slice(&routine.to_le_bytes());
            out.push(ABSPTR);
            out.push(ABSPTR);
        }
        None => {
            leb(out, blaze_leb128::encode_u64(1));
            out.push(ABSPTR);
        }
    }
    out.push(CFA_DEF_CFA);
    if is_x64 {
        leb(out, blaze_leb128::encode_u64(u64::from(X64_DWARF_RSP)));
        leb(out, blaze_leb128::encode_u64(8));
        offset(out, X64_DWARF_RIP, 1);
    } else {
        leb(out, blaze_leb128::encode_u64(u64::from(reg::SP)));
        leb(out, blaze_leb128::encode_u64(0));
    }
    finish(out, 0)?;
    // The FDE: its length, then how far back its CIE begins, counted from this field.
    let fde = out.bytes_mut().len();
    out.extend_from_slice(&[0; 4]);
    let back = u32::try_from(out.bytes_mut().len()).map_err(|_| EhError::TooLarge { what: "CIE pointer" })?;
    out.extend_from_slice(&back.to_le_bytes());
    out.extend_from_slice(&at.code_at.to_le_bytes());
    out.extend_from_slice(&u64::from(unwind.code_len()).to_le_bytes());
    let lsda_word = match personality {
        Some(_) => {
            leb(out, blaze_leb128::encode_u64(8));
            let word = out.bytes_mut().len();
            out.extend_from_slice(&[0; 8]);
            Some(word)
        }
        None => {
            leb(out, blaze_leb128::encode_u64(0));
            None
        }
    };
    if is_x64 {
        x64_frame_program(frame, out);
    } else {
        frame_program(frame, out);
    }
    finish(out, fde)?;
    out.extend_from_slice(&[0; 4]);
    let lsda = match lsda_word {
        Some(word) => {
            let lsda = out.bytes_mut().len();
            let offset = Cast::<usize, u64>::widen(lsda);
            let address = at.entry_at.checked_add(offset).ok_or(EhError::TooLarge { what: "LSDA address" })?;
            crate::put_field(out.bytes_mut(), word, address.to_le_bytes());
            lsda_table(unwind, out)?;
            Some(lsda)
        }
        None => None,
    };
    // The LSDA address alone does not bound its contents, or entries without an LSDA.
    let size = u64::try_from(out.bytes_mut().len()).map_err(|_| EhError::TooLarge { what: "entry length" })?;
    at.entry_at.checked_add(size).ok_or(EhError::TooLarge { what: "entry end" })?;
    Ok(Entry { fde, lsda })
}

/// The LSDA's action records: `(1, 0)` for a catch, `(-1, 0)` for a terminate, each two
/// one-byte SLEBs. Gives each one's `cs_action_entry` (its offset plus one), 0 when absent.
fn action_entries(unwind: &Unwind<'_>) -> (u64, u64) {
    let has = |want: Action| (0..unwind.rows()).any(|i| unwind.row(i).action == want);
    let catch = match has(Action::Catch) {
        true => 1,
        false => 0,
    };
    let terminate = match has(Action::Terminate) {
        true => 1 + 2 * catch,
        false => 0,
    };
    (catch, terminate)
}

/// Appends the LSDA (the module's doc quotes each step it is read by). Every offset in it is
/// relative to the function's start, so the bytes do not depend on where they are placed:
/// blaze-export's eh_out.rs writes a file's `__gcc_except_tab` with it.
pub fn lsda_table(unwind: &Unwind<'_>, out: &mut impl ByteSink) -> Result<(), EhError> {
    let (catch, terminate) = action_entries(unwind);
    let typed = catch != 0 || terminate != 0;
    // Each row has three u32s and a one-byte action index (0, 1 or 3).
    // Both input representations use 16 bytes per row, so this fits even on 32-bit hosts.
    let table = unwind.rows().strict_mul(13);
    let table_bytes = Cast::<usize, u64>::widen(table);
    out.push(OMIT);
    match typed {
        true => {
            out.push(UDATA4);
            // One byte for the encoding, two per action, four for the catch-all type.
            let actions = if catch != 0 && terminate != 0 { 4 } else { 2 };
            let type_offset = table.strict_add(blaze_leb128::len_u64(table_bytes)).strict_add(actions).strict_add(5);
            leb(out, blaze_leb128::encode_u64(Cast::<usize, u64>::widen(type_offset)));
        }
        false => out.push(OMIT),
    }
    out.push(UDATA4);
    leb(out, blaze_leb128::encode_u64(table_bytes));
    for i in 0..unwind.rows() {
        let row = unwind.row(i);
        let (lpad, entry) = match row.action {
            Action::Continue => (0, 0),
            Action::Cleanup => (row.landing, 0),
            Action::Catch => (row.landing, catch),
            Action::Terminate => (row.landing, terminate),
        };
        out.extend_from_slice(&row.start.to_le_bytes());
        out.extend_from_slice(&row.len.to_le_bytes());
        out.extend_from_slice(&lpad.to_le_bytes());
        leb(out, blaze_leb128::encode_u64(entry));
    }
    if catch != 0 {
        leb(out, blaze_leb128::encode_i64(1));
        leb(out, blaze_leb128::encode_i64(0));
    }
    if terminate != 0 {
        leb(out, blaze_leb128::encode_i64(-1));
        leb(out, blaze_leb128::encode_i64(0));
    }
    if typed {
        // Type 1: the catch-all (a null type), the 4 bytes before the base.
        out.extend_from_slice(&[0; 4]);
        // At the base: the empty exception specification a filter of -1 names (its list of
        // type indices, ended by 0).
        out.push(0);
    }
    Ok(())
}
