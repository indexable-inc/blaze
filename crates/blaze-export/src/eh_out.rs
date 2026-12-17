//! The unwind tables an exported file carries (UNWIND.md 3.9, piece P10): what lets a panic
//! raised in the file unwind through its functions, land in their cleanups and be caught.
//! Sans-IO: the laid-out program and its records in, each section's bytes and image offset out;
//! the platform's writer copies them into the code segment (macho.rs `write`, elf.rs `write`).
//!
//! # What is written
//!
//! - `eh_frame` (Mach-O `__TEXT,__eh_frame`, ELF `.eh_frame`): one CIE `zR` for frames whose
//!   rows do not land, one CIE `zPLR` naming the program's personality routine when any row
//!   lands, then one FDE per placed function whose record has a frame description, then a zero
//!   length ending the run. The form is DWARF 5 section 6.4.1 with the Linux Standard Base's
//!   `.eh_frame` changes, as blaze-code eh.rs writes it for one record; every pointer here is
//!   `DW_EH_PE_pcrel | DW_EH_PE_sdata4` (0x1b), because a file is slid as a whole by its loader
//!   and a pc-relative pointer needs no fixup. The frame's instructions are blaze-code eh.rs's
//!   `frame_program`, the one home of "what the prologue saves where".
//! - `except_tab` (`__TEXT,__gcc_except_tab`, `.gcc_except_table`): each landing function's
//!   language-specific data area, made by blaze-code eh.rs's `lsda_table` (the Itanium C++
//!   ABI's table in the form the pinned library's `find_eh_action` reads), each 4-aligned.
//! - On Mach-O, `unwind_info` (`__TEXT,__unwind_info`, the form of
//!   `<mach-o/compact_unwind_encoding.h>`): one second-level regular page per 511 functions, an
//!   entry for every placed function in address order (so no function's range runs into the
//!   next), each with its compact encoding ([`compact`]) where one describes the frame and the
//!   function has no LSDA, `UNWIND_ARM64_MODE_DWARF | fde_offset` where it has an FDE
//!   otherwise, and `0` (no unwind information) where its record has no frame description.
//! - On ELF, `eh_frame_hdr` (`.eh_frame_hdr`, found through `PT_GNU_EH_FRAME`): version 1,
//!   `eh_frame_ptr` as `pcrel|sdata4`, the FDE count as `udata4`, and the table sorted by
//!   initial location as `datarel|sdata4` pairs (LSB 5.0, "Exception Frames", `.eh_frame_hdr`).
//!
//! # Choices, with their reasons
//!
//! - The personality pointer is direct (`pcrel|sdata4`), not `indirect|pcrel|sdata4` through a
//!   GOT cell as blaze-link unwind.rs writes it: in an exported file the routine is std's
//!   `rust_eh_personality` instance placed in the same image like any function (UNWIND.md 3.9),
//!   so a pc-relative pointer reaches it and no loader-fixed word is needed.
//! - A function with an LSDA is given DWARF mode in `unwind_info`, never a compact encoding
//!   with `UNWIND_HAS_LSDA`: a compact encoding names its personality through the section's
//!   personality array, whose entries are image offsets of pointer cells the loader fills,
//!   which this file does not have; libunwind reads the personality and the LSDA from the FDE
//!   in DWARF mode (its `setInfoBasedOnIPRegister`: "Found info in table, done unless encoding
//!   says to use dwarf"). The LSDA index is therefore empty.
//! - [`compact`] gives `UNWIND_ARM64_MODE_FRAME` with the frame's pair bits. Apple's frame mode
//!   restores a saved pair from `fp - 8` downwards, its lower register first (libunwind
//!   `stepWithCompactEncodingFrame`: `savedRegisterLoc = fp - 8`, x19 there, x20 at `fp - 16`),
//!   which is blaze's one frame form (blaze-code unwind.rs, "The frame word"; unwind-P8a-4): the
//!   frame word's pair bits ARE the encoding's `UNWIND_ARM64_FRAME_*_PAIR` bits.
//! - A function whose rows never land carries no LSDA, as blaze-code eh.rs `entry` decides
//!   (`Unwind::lands`): an unwind through any of its calls goes on to the caller.
//!
//! The section sizes do not depend on addresses (every pointer has a fixed width), so
//! [`eh_room`] measures them before layout by writing them for the functions laid end to end,
//! and the layout keeps that many bytes between the code and the const region
//! (`Laid::tables_room`); [`eh_sections`] refuses, in every build, tables that end past it
//! (`ROOM_SLACK` says why the measure is an upper bound).

use blaze_code::eh::{
    CFA_ADVANCE_LOC, CFA_DEF_CFA, CFA_DEF_CFA_OFFSET, CFA_DEF_CFA_REGISTER, CFA_NOP,
    CFA_OFFSET, CFA_OFFSET_EXTENDED, CODE_ALIGN, DATA_ALIGN, OMIT,
};
use blaze_code::record::Symbol;
use blaze_code::unwind::{self, Action, Frame, Row as UnwindRow, reg};
use blaze_leb128::len_u64 as uleb_len;
use blaze_own::{Alloc, LinearGuard, cap::Vec};
use blaze_unwind::{self as native_unwind, Row};

#[cfg(feature = "native")]
use blaze_native::image::Region as NativeRegion;
use crate::input::Image;

use crate::bytes::{sleb, uleb};
use crate::error::{ExportError, u64_of, up, usize_of};
use crate::input::Platform;
use crate::layout::{Laid, Member};
#[cfg(feature = "native")]
use crate::native_merge::MergeError;
use crate::par::{ExportRunner, SequentialExportRunner, resize_zero, usize_to_u64};

fn unwind_index_error(error: blaze_unwind::UnwindInfoError) -> ExportError {
    ExportError::NativeUnwind { error }
}

/// `DW_EH_PE_pcrel | DW_EH_PE_sdata4`.
pub const PCREL_SDATA4: u8 = 0x1b;
/// `DW_EH_PE_udata4`.
pub const UDATA4: u8 = 0x03;
/// `DW_EH_PE_datarel | DW_EH_PE_sdata4`.
pub const DATAREL_SDATA4: u8 = 0x3b;
/// `UNWIND_ARM64_MODE_FRAME`: `fp`, `lr` at `[fp]`, `[fp + 8]`, the caller's `sp` at `fp + 16`.
pub const COMPACT_FRAME: u32 = 0x0400_0000;
/// `UNWIND_ARM64_MODE_DWARF`: the low 24 bits are the FDE's offset in `__eh_frame`.
pub const COMPACT_DWARF: u32 = 0x0300_0000;
/// `UNWIND_ARM64_DWARF_SECTION_OFFSET`.
const DWARF_OFFSET: u32 = 0x00ff_ffff;
/// `UNWIND_ARM64_MODE_MASK`.
#[cfg(feature = "native")]
const MODE_MASK: u32 = 0x0f00_0000;
/// The page a native image's stand-in place is rounded to while the room is measured.
#[cfg(feature = "native")]
const NATIVE_PAGE: u64 = 0x4000;
/// The alignment of the first table (`eh_frame`'s entries are 8-byte multiples) after the code.
const TABLES_ALIGN: u64 = 2 * TABLE_ALIGN;
/// The alignment of `except_tab` and of the index after the table before each.
const TABLE_ALIGN: u64 = 4;

fn table_end(start: u64, length: u64, align: u64) -> Result<u64, ExportError> {
    let end = start.checked_add(length)
        .ok_or(ExportError::TooLarge { what: "unwind table address", len: u64::MAX })?;
    up(end, align)
}
/// What the real sections can take past [`eh_room`]'s measure: only the start's 8-alignment
/// after the code (up to 7 bytes). The measure and the real tables both start 8-aligned, so the
/// two 4-alignments inside them ([`TABLE_ALIGN`] divides [`TABLES_ALIGN`]) fall alike and are
/// already in the measured length; the measure counts every function the layout can place, and
/// a subset (folded or dropped functions) is never longer: each table's length is a sum over
/// functions, `except_tab`'s padded tail is taken up by the index's 4-alignment either way, and
/// the Rust rows reach each other in `__unwind_info` (one entry each, no gap entries between
/// them). [`eh_sections`] refuses tables past the measure by type ([`ExportError::EhRoom`]).
const ROOM_SLACK: u64 = TABLES_ALIGN - 1;

/// The tables of one exported file, each at its image offset in the code segment, in this
/// order: `eh_frame`, `except_tab`, then `unwind_info` (Mach-O) or `eh_frame_hdr` (ELF). The
/// other platform's index is empty, at the index's place.
#[blaze::linear]
pub struct EhSections {
    pub platform: Platform,
    pub eh_frame_at: u64,
    pub eh_frame: Vec<u8>,
    pub except_tab_at: u64,
    pub except_tab: Vec<u8>,
    /// Mach-O only.
    pub unwind_info_at: u64,
    pub unwind_info: Vec<u8>,
    /// ELF only.
    pub eh_frame_hdr_at: u64,
    pub eh_frame_hdr: Vec<u8>,
    /// Functions given an FDE.
    pub functions: u32,
    /// Of them, those given an LSDA.
    pub landing: u32,
}

impl EhSections {
    /// Releases the section buffers in the active allocator.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.eh_frame.free();
        self.except_tab.free();
        self.unwind_info.free();
        self.eh_frame_hdr.free();
    }

    /// The image offset past the last table. Constructors reject overflow; a manually
    /// assembled out-of-range table reports the largest possible extent.
    pub fn end(&self) -> u64 {
        let ends = [
            self.eh_frame_at.saturating_add(usize_to_u64(self.eh_frame.len())),
            self.except_tab_at.saturating_add(usize_to_u64(self.except_tab.len())),
            self.unwind_info_at.saturating_add(usize_to_u64(self.unwind_info.len())),
            self.eh_frame_hdr_at.saturating_add(usize_to_u64(self.eh_frame_hdr.len())),
        ];
        let mut end = 0;
        for e in ends {
            end = end.max(e);
        }
        end
    }
}

/// The native image's unwind data the file carries (native_merge.rs, NATIVE.md W9; main's ruling
/// (a)): its rows, FDEs and eh_frame pointers as data (blaze-native `Image::unwind`, `frames`,
/// `eh_pointers`), the image placed at `shift` (image address + `shift` = image offset here).
/// [`tables`] copies the image's eh_frame after the Rust FDEs (one `__eh_frame`), re-encodes each
/// of its pc-relative fields, and writes one `__unwind_info` over both row lists with
/// the `blaze-unwind` writer (one builder, rule 30); the image's personality is named by its GOT
/// cell in the personality array.
pub struct Outside<'o, 'n> {
    pub image: &'o Image<'n>,
    pub shift: u64,
}

#[cfg(feature = "native")]
impl Outside<'_, '_> {
    fn fde_offset(base: u64, bytes: &[u8], frame: &blaze_native::image::Frame) -> Result<u64, ExportError> {
        let invalid = ExportError::Native(MergeError::Shape { what: "invalid native FDE extent", at: frame.at });
        let offset = frame.at.checked_sub(base).ok_or(invalid)?;
        let start = usize_of(offset, "native FDE offset")?;
        let len = usize_of(u64::from(frame.len), "native FDE length")?;
        // At least the length, CIE pointer, initial location and range. The
        // metadata includes the length word, while the encoded value does not.
        let fde = bytes.get(start..).and_then(|tail| tail.get(..len)).ok_or(invalid)?;
        if len < 16 || crate::bytes::rd_u32(fde, 0) != Some(frame.len - 4) {
            return Err(invalid);
        }
        // The backward distance is measured from the pointer, four bytes
        // after the FDE starts. The whole referenced CIE must precede it.
        let back = crate::bytes::rd_u32(fde, 4).ok_or(invalid)?;
        let cie_at = offset.checked_add(4).and_then(|at| at.checked_sub(u64::from(back))).ok_or(invalid)?;
        let prefix = bytes.get(usize_of(cie_at, "native CIE offset")?..start).ok_or(invalid)?;
        let body_len = crate::bytes::rd_u32(prefix, 0).ok_or(invalid)?;
        let end = usize_of(u64::from(body_len.checked_add(4).ok_or(invalid)?), "native CIE length")?;
        let cie = prefix.get(..end).ok_or(invalid)?;
        if crate::bytes::rd_u32(cie, 4) != Some(0) {
            return Err(invalid);
        }
        Ok(offset)
    }

    fn append_rows(&self, native_at: usize, rows: &mut Vec<Row>) -> Result<(), ExportError> using alloc: Alloc<'_> {
        let moved = u64_of(native_at, "native FDE offset")?;
        let (base, bytes) = self.eh_frame()?;
        let shift = |at: u64| at.checked_add(self.shift)
            .ok_or(ExportError::TooLarge { what: "native unwind address", len: u64::MAX });
        for r in self.image.unwind.iter() {
            let mut encoding = r.encoding;
            if encoding & MODE_MASK == COMPACT_DWARF {
                let offset = u64::from(encoding & DWARF_OFFSET);
                let at = table_end(base, offset, 1)?;
                let invalid = ExportError::Native(MergeError::Shape { what: "compact unwind offset names no native FDE", at });
                let Ok(index) = self.image.frames.binary_search_by_key(&at, |frame| frame.at) else {
                    return Err(invalid);
                };
                let frame = self.image.frames.get(index).ok_or(invalid)?;
                if frame.start != r.start {
                    return Err(invalid);
                }
                let fde = table_end(moved, Self::fde_offset(base, bytes, frame)?, 1)?;
                if fde > u64::from(DWARF_OFFSET) {
                    return Err(ExportError::TooLarge { what: "an FDE's offset in __unwind_info's DWARF mode (24 bits)", len: fde });
                }
                encoding = (encoding & !DWARF_OFFSET) | u32_of(fde, "native FDE offset")?;
            }
            rows.push(Row {
                start: shift(r.start)?,
                length: r.length,
                encoding,
                personality: r.personality.map(shift).transpose()?,
                lsda: r.lsda.map(shift).transpose()?,
            });
        }
        Ok(())
    }

    /// The image's merged eh_frame: its image address and bytes.
    fn eh_frame(&self) -> Result<(u64, &[u8]), ExportError> {
        let missing = ExportError::Native(MergeError::NoRegion { region: NativeRegion::EhFrame });
        let region = self.image.region(NativeRegion::EhFrame).ok_or(missing)?;
        let from = usize_of(region.at.checked_sub(self.image.file_start).ok_or(missing)?, "native eh_frame start")?;
        let len = usize_of(region.len, "native eh_frame length")?;
        let bytes = self.image.bytes.get(from..).and_then(|tail| tail.get(..len)).ok_or(missing)?;
        Ok((region.at, bytes))
    }

    /// Only copied native bytes are writable. Rust FDEs and the terminator stay outside this slice.
    fn relocate_eh_frame(&self, was: u64, base: u64, start: usize, dst: &mut [u8]) -> Result<(), ExportError> {
        let len = u64_of(dst.len(), "native eh_frame length")?;
        let now = base.checked_add(u64_of(start, "native eh_frame offset")?)
            .ok_or(ExportError::TooLarge { what: "native eh_frame address", len: u64::MAX })?;
        let map = |x: u64| {
            let moved = match x.checked_sub(was) {
                Some(offset) if offset < len => now.checked_add(offset),
                Some(_) | None => x.checked_add(self.shift),
            };
            moved.ok_or(ExportError::Native(MergeError::Shape { what: "native eh_frame address overflow", at: x }))
        };
        let mut previous_end = 0;
        for p in self.image.eh_pointers.iter() {
            let invalid = ExportError::Native(MergeError::Shape { what: "invalid native eh_frame pointer field", at: p.at });
            let offset = usize_of(p.at.checked_sub(was).ok_or(invalid)?, "native eh_frame pointer offset")?;
            if offset < previous_end {
                return Err(invalid);
            }
            let field = dst.get_mut(offset..).and_then(|tail| tail.get_mut(..usize::from(p.width))).ok_or(invalid)?;
            previous_end = offset + field.len();
            let to = map(p.to)?;
            let minus = map(p.minus)?;
            match p.width {
                4 => {
                    field.copy_from_slice(&rel32(to, minus, "a native eh_frame pointer past 32 bits once moved")?);
                }
                8 => {
                    let value = i64::try_from(i128::from(to) - i128::from(minus))
                        .map_err(|cause| ExportError::Integer { cause, what: "native eh_frame pointer", len: to.abs_diff(minus) })?;
                    field.copy_from_slice(&value.to_le_bytes());
                }
                _ => return Err(invalid),
            }
        }
        Ok(())
    }
}

/// The compact encoding of `frame`: frame mode, with `UNWIND_ARM64_FRAME_X19_X20_PAIR`
/// (0x001) .. `X27_X28_PAIR` (0x010) from the frame word's x bits and `D8_D9_PAIR` (0x100) ..
/// `D14_D15_PAIR` (0x800) from its d bits (`<mach-o/compact_unwind_encoding.h>`:296-304). The
/// layouts agree (the module's doc), so every frame has one.
pub fn compact(frame: Frame) -> u32 {
    COMPACT_FRAME | u32::from(frame.x_pairs) | (u32::from(frame.d_pairs) << 8)
}

/// System V AMD64 DWARF register number for `rbp`.
const X64_DWARF_RBP: u16 = 6;
/// System V AMD64 DWARF register numbers for callee-saved GPRs in push order (`rbx`, `r12`..`r15`),
/// matching `blaze-emit`'s `CALLEE_SAVED_SYSV_GPR` and `Frame::x_pairs` bits `0..5`.
const X64_SAVED: [u16; 5] = [3, 12, 13, 14, 15];

/// Callee-saved System V AMD64 DWARF register numbers pushed by `frame` in prologue order.
fn x64_pushes(frame: Frame) -> impl Iterator<Item = u16> {
    X64_SAVED.into_iter().enumerate()
        .filter(move |&(k, _)| frame.x_pairs & (1u8 << k) != 0)
        .map(|(_, reg)| reg)
}

/// Validated unwind metadata for one `bzcode10` member (ARM64 4-byte or x86-64 1-byte granularity).
#[derive(Clone, Copy)]
struct MemberUnwind<'r> {
    frame: Option<Frame>,
    rows: &'r [UnwindRow],
    code_len: u32,
}

impl<'r> MemberUnwind<'r> {
    fn frame(&self) -> Option<Frame> {
        self.frame
    }

    fn code_len(&self) -> u32 {
        self.code_len
    }

    fn lands(&self) -> bool {
        self.rows.iter().any(|r| r.action != Action::Continue)
    }
}

/// One placed function the tables cover, at its image offset.
#[derive(Clone, Copy)]
struct Covered<'r> {
    symbol: Symbol,
    at: u64,
    unwind: MemberUnwind<'r>,
}

/// What a function was given: its FDE's offset in `eh_frame` (exactly when its record has a
/// frame) and its LSDA's offset in `except_tab` (exactly when a row lands).
#[derive(Clone, Copy)]
struct Given {
    fde: Option<u32>,
    lsda: Option<u64>,
}

/// Where a pc-relative field in `eh_frame` points.
#[derive(Clone, Copy)]
enum PatchTo {
    /// An image offset.
    Image(u64),
    /// An offset in `except_tab`.
    Lsda(u64),
}

/// `target - field` as the 4 bytes of an `sdata4`, or the distance named as too large.
fn rel32(target: u64, field: u64, what: &'static str) -> Result<[u8; 4], ExportError> {
    let distance = i128::from(target) - i128::from(field);
    match i32::try_from(distance) {
        Ok(v) => Ok(v.to_le_bytes()),
        Err(cause) => Err(ExportError::Integer { cause, what, len: target.abs_diff(field) }),
    }
}

fn u32_of(value: u64, what: &'static str) -> Result<u32, ExportError> {
    u32::try_from(value).map_err(|cause| ExportError::Integer { cause, what, len: value })
}

/// Ends the CIE or FDE that began at `start`: `DW_CFA_nop` to a multiple of 8 bytes, then its
/// length, which counts what follows the length field (as blaze-code eh.rs `finish`).
fn finish(f: &mut Vec<u8>, start: usize) -> Result<(), ExportError> using alloc: Alloc<'_> {
    let invalid = ExportError::IncompleteWorker { what: "eh_frame entry header" };
    let body_start = start.checked_add(4).filter(|&end| end <= f.len()).ok_or(invalid)?;
    while (f.len() - start) % 8 != 0 {
        f.push(CFA_NOP);
    }
    let len = u32_of(u64_of(f.len() - body_start, "eh_frame length")?, "an eh_frame entry's length")?;
    crate::bytes::put32(f, start, len).ok_or(invalid)?;
    Ok(())
}

/// Appends a CIE: id 0, version 1, the augmentation (`zPLR` with a personality, else `zR`),
/// target-specific code factor / return register / initial CFA rule (AArch64: code factor 4,
/// return register `x30` (30), `CFA = sp + 0`; x86-64 System V AMD64: code factor 1, return
/// register `rip` (16), `CFA = rsp + 8`, `rip = *(CFA - 8)`), data factor -8, and augmentation.
fn cie(f: &mut Vec<u8>, platform: Platform, personality: Option<u64>, patches: &mut Vec<(usize, PatchTo)>) -> Result<(), ExportError> using alloc: Alloc<'_> {
    let start = f.len();
    f.extend_from_slice(&[0; 8]);
    f.push(1);
    match personality {
        Some(_) => f.extend_from_slice(b"zPLR\0"),
        None => f.extend_from_slice(b"zR\0"),
    }
    let (code_align, ra_reg): (u64, u64) = match platform {
        Platform::LinuxX86_64 | Platform::WindowsX86_64 => (1, 16), // x86-64: variable-length insns, DWARF reg 16 = RIP
        Platform::MacosArm64 | Platform::LinuxArm64 | Platform::WindowsArm64 => (CODE_ALIGN, u64::from(reg::LR)),
    };
    uleb(f, code_align);
    sleb(f, DATA_ALIGN);
    uleb(f, ra_reg);
    match personality {
        Some(routine) => {
            // P: its encoding and the pointer; L: the FDEs' LSDA encoding; R: their pc encoding.
            uleb(f, 1 + 4 + 1 + 1);
            f.push(PCREL_SDATA4);
            patches.push((f.len(), PatchTo::Image(routine)));
            f.extend_from_slice(&[0; 4]);
            f.push(PCREL_SDATA4);
            f.push(PCREL_SDATA4);
        }
        None => {
            uleb(f, 1);
            f.push(PCREL_SDATA4);
        }
    }
    match platform {
        Platform::LinuxX86_64 | Platform::WindowsX86_64 => {
            // System V AMD64 entry: RSP points at return address, so CFA = RSP + 8, RIP at CFA - 8.
            f.push(CFA_DEF_CFA);
            uleb(f, 7); // DWARF reg 7 = RSP
            uleb(f, 8);
            f.push(CFA_OFFSET | 16); // DWARF reg 16 = RIP
            uleb(f, 1); // 1 * (-8) = -8
        }
        Platform::MacosArm64 | Platform::LinuxArm64 | Platform::WindowsArm64 => {
            f.push(CFA_DEF_CFA);
            uleb(f, u64::from(reg::SP));
            uleb(f, 0);
        }
    }
    finish(f, start)
}

/// Computes the exact byte end of [`tables`] without allocating or writing `eh_frame`,
/// `except_tab`, `patches`, `unwind_info`, or `eh_frame_hdr` (eliminating double EH table
/// construction on every export while preserving byte-exact [`eh_room`] bounds).
#[cfg(test)]
fn measure_tables(
    covered: &[Covered<'_>],
    personality_at: Option<u64>,
    at: u64,
    platform: Platform,
    outside: Option<&Outside<'_, '_>>,
) -> Result<u64, ExportError> using alloc: Alloc<'_> {
    #[cfg(not(feature = "native"))]
    let _ = outside;
    let mut scratch_lsda = LinearGuard::new(Vec::new(), |v: Vec<u8>| v.free());
    let mut given = LinearGuard::new(Vec::with_capacity(covered.len()), |v: Vec<Given>| v.free());
    let mut except_len = 0u64;
    let mut landing = 0u32;
    for c in covered {
        let lsda = match c.unwind.frame().is_some() && c.unwind.lands() {
            false => None,
            true => {
                if personality_at.is_none() {
                    return Err(ExportError::NoPersonality { symbol: c.symbol });
                }
                except_len = up(except_len, 4)?;
                let offset = except_len;
                let lsda_len = lsda_table_len(&c.unwind);
                scratch_lsda.clear();
                scratch_lsda.resize(lsda_len, 0);
                write_lsda_into_slice(&c.unwind, scratch_lsda.as_mut_slice());
                except_len += u64_of(scratch_lsda.len(), "LSDA length")?;
                landing += 1;
                Some(offset)
            }
        };
        given.push(Given { fde: None, lsda });
    }

    let mut scratch_cie = LinearGuard::new(Vec::with_capacity(64), |v: Vec<u8>| v.free());
    let mut scratch_patches = LinearGuard::new(Vec::new(), |v: Vec<(usize, PatchTo)>| v.free());
    let mut eh_frame_len = 0u64;
    let plain_cie = match platform {
        Platform::MacosArm64 | Platform::WindowsX86_64 | Platform::WindowsArm64 => None,
        Platform::LinuxArm64 | Platform::LinuxX86_64 => {
            scratch_cie.clear();
            scratch_patches.clear();
            cie(&mut scratch_cie, platform, None, &mut scratch_patches)?;
            let off = eh_frame_len;
            eh_frame_len += u64_of(scratch_cie.len(), "CIE length")?;
            Some(off)
        }
    };
    let landing_cie = match (landing, personality_at) {
        (0, Some(_)) | (_, None) => plain_cie,
        (_, Some(routine)) => {
            scratch_cie.clear();
            scratch_patches.clear();
            cie(&mut scratch_cie, platform, Some(routine), &mut scratch_patches)?;
            let off = eh_frame_len;
            eh_frame_len += u64_of(scratch_cie.len(), "CIE length")?;
            Some(off)
        }
    };

    let mut scratch_prog = LinearGuard::new(Vec::with_capacity(64), |v: Vec<u8>| v.free());
    let mut functions = 0u32;
    for (k, c) in covered.iter().enumerate() {
        let Some(frame) = c.unwind.frame() else {
            continue;
        };
        functions += 1;
        if platform == Platform::MacosArm64 && given[k].lsda.is_none() {
            continue;
        }
        let Some(cie_at) = (match given[k].lsda {
            Some(_) => landing_cie,
            None => plain_cie,
        }) else {
            continue;
        };
        let start = eh_frame_len;
        let _ = u32_of((start + 4) - cie_at, "an FDE's CIE pointer")?;
        scratch_prog.clear();
        let prog_len = frame_program_len(frame, platform);
        scratch_prog.resize(prog_len, 0);
        let mut pw = SliceWriter::new(scratch_prog.as_mut_slice());
        write_frame_program(frame, platform, &mut pw);
        let aug_len: u64 = if given[k].lsda.is_some() { 1 + 4 } else { 1 };
        let raw_len = 4 + 4 + 4 + 4 + aug_len + u64_of(scratch_prog.len(), "frame program length")?;
        let fde_len = up(raw_len, 8)?;
        let _ = u32_of(fde_len - 4, "an eh_frame entry's length")?;
        given[k].fde = Some(u32_of(start, "an FDE's offset in eh_frame")?);
        eh_frame_len += fde_len;
    }
    #[cfg(feature = "native")]
    let native_at = usize_of(eh_frame_len, "native eh_frame offset")?;
    #[cfg(feature = "native")]
    if let Some(o) = outside {
        let (_, bytes) = o.eh_frame()?;
        eh_frame_len += u64_of(bytes.len(), "native eh_frame length")?;
        functions = functions.checked_add(u32_of(u64_of(o.image.frames.len(), "native FDE count")?, "native FDE count")?)
            .ok_or(ExportError::TooLarge { what: "combined FDE count", len: u64::MAX })?;
    }
    eh_frame_len += 4;

    let eh_frame_at = at;
    let except_tab_at = table_end(eh_frame_at, eh_frame_len, TABLE_ALIGN)?;
    let index_at = table_end(except_tab_at, except_len, TABLE_ALIGN)?;

    let index_len: u64 = match platform {
        Platform::MacosArm64 => {
            #[cfg(feature = "native")]
            let native_rows = outside.map_or(0, |o| o.image.unwind.len());
            #[cfg(not(feature = "native"))]
            let native_rows = 0;
            let mut rows = LinearGuard::new(Vec::with_capacity(covered.len() + native_rows), |v: Vec<Row>| v.free());
            for (k, c) in covered.iter().enumerate() {
                let end = match covered.get(k + 1) {
                    Some(next) => next.at,
                    None => c.at + u64::from(c.unwind.code_len()),
                };
                let length = u32_of(end - c.at, "a function's length in __unwind_info")?;
                rows.push(Row { start: c.at, length, encoding: encoding(c, given[k])?, personality: None, lsda: None });
            }
            #[cfg(feature = "native")]
            if let Some(o) = outside {
                o.append_rows(native_at, &mut rows)?;
            }
            u64_of(native_unwind::unwind_info_len(&rows).map_err(unwind_index_error)?, "unwind index length")?
        }
        Platform::LinuxArm64 | Platform::LinuxX86_64 => native_unwind::header_size(functions),
        Platform::WindowsX86_64 | Platform::WindowsArm64 => 0,
    };

    // The aligned index starts after both preceding tables.
    table_end(index_at, index_len, 1)
}

/// Zero-allocation slice writer for parallel worker encoding directly into pre-sized section buffers.
struct SliceWriter<'a> {
    buf: &'a mut [u8],
    pos: usize,
}

impl<'a> SliceWriter<'a> {
    fn new(buf: &'a mut [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    #[inline]
    fn push(&mut self, byte: u8) {
        if let Some(slot) = self.buf.get_mut(self.pos) {
            *slot = byte;
        }
        self.pos = self.pos.saturating_add(1);
    }

    #[inline]
    fn extend(&mut self, bytes: &[u8]) {
        let end = self.pos.saturating_add(bytes.len());
        if let Some(dst) = self.buf.get_mut(self.pos..).and_then(|tail| tail.get_mut(..bytes.len())) {
            dst.copy_from_slice(bytes);
        }
        self.pos = end;
    }

    #[inline]
    fn uleb(&mut self, value: u64) {
        let (bytes, len) = blaze_leb128::encode_u64(value);
        for &byte in bytes.iter().take(len) {
            self.push(byte);
        }
    }

    #[inline]
    fn sleb(&mut self, value: i64) {
        let (bytes, len) = blaze_leb128::encode_i64(value);
        for &byte in bytes.iter().take(len) {
            self.push(byte);
        }
    }
}

fn action_entries(unwind: &MemberUnwind<'_>) -> (u64, u64) {
    let has = |want: Action| unwind.rows.iter().any(|row| row.action == want);
    let catch = if has(Action::Catch) { 1 } else { 0 };
    let terminate = if has(Action::Terminate) { 1 + 2 * catch } else { 0 };
    (catch, terminate)
}

/// Exact byte length of `blaze_code::eh::lsda_table(unwind, ..)` computed in O(rows) with zero allocation.
fn lsda_table_len(unwind: &MemberUnwind<'_>) -> usize {
    let (catch, terminate) = action_entries(unwind);
    let typed = catch != 0 || terminate != 0;
    let mut table = 0usize;
    for row in unwind.rows {
        let entry = match row.action {
            Action::Catch => catch,
            Action::Terminate => terminate,
            Action::Continue | Action::Cleanup => 0,
        };
        table += 12 + uleb_len(entry);
    }
    let actions = 2 * usize::from(catch != 0) + 2 * usize::from(terminate != 0);
    let types = if typed { 4 } else { 0 };
    let table_u64 = usize_to_u64(table);
    let ttype_hdr = if typed {
        let ttype_off = 1usize + uleb_len(table_u64) + table + actions + types;
        1 + uleb_len(usize_to_u64(ttype_off))
    } else {
        1
    };
    let tail_types = if typed { 5 } else { 0 };
    1 + ttype_hdr + 1 + uleb_len(table_u64) + table + actions + tail_types
}

/// Writes `blaze_code::eh::lsda_table(unwind, ..)` directly into a pre-sized `&mut [u8]` slice.
fn write_lsda_into_slice(unwind: &MemberUnwind<'_>, out: &mut [u8]) -> usize {
    let mut w = SliceWriter::new(out);
    let (catch, terminate) = action_entries(unwind);
    let typed = catch != 0 || terminate != 0;
    let mut table = 0usize;
    for row in unwind.rows {
        let entry = match row.action {
            Action::Catch => catch,
            Action::Terminate => terminate,
            Action::Continue | Action::Cleanup => 0,
        };
        table += 12 + uleb_len(entry);
    }
    let actions = 2 * usize::from(catch != 0) + 2 * usize::from(terminate != 0);
    let types = if typed { 4 } else { 0 };
    let table_u64 = usize_to_u64(table);
    w.push(OMIT);
    if typed {
        w.push(UDATA4);
        let ttype_off = 1usize + uleb_len(table_u64) + table + actions + types;
        w.uleb(usize_to_u64(ttype_off));
    } else {
        w.push(OMIT);
    }
    w.push(UDATA4);
    w.uleb(table_u64);
    for row in unwind.rows {
        let (lpad, entry) = match row.action {
            Action::Continue => (0, 0),
            Action::Cleanup => (row.landing, 0),
            Action::Catch => (row.landing, catch),
            Action::Terminate => (row.landing, terminate),
        };
        w.extend(&row.start.to_le_bytes());
        w.extend(&row.len.to_le_bytes());
        w.extend(&lpad.to_le_bytes());
        w.uleb(entry);
    }
    if catch != 0 {
        w.sleb(1);
        w.sleb(0);
    }
    if terminate != 0 {
        w.sleb(-1);
        w.sleb(0);
    }
    if typed {
        w.extend(&[0; 4]);
        w.push(0);
    }
    w.pos
}

#[inline]
fn cfa_offset_len(reg_num: u16, words: u64) -> usize {
    let reg_bytes = if reg_num < 64 {
        1
    } else {
        1 + uleb_len(u64::from(reg_num))
    };
    reg_bytes + uleb_len(words)
}

#[inline]
fn write_cfa_offset(w: &mut SliceWriter<'_>, reg_num: u16, words: u64) {
    if let Some(low) = u8::try_from(reg_num).ok().filter(|&n| n < 64) {
        w.push(CFA_OFFSET | low);
    } else {
        w.push(CFA_OFFSET_EXTENDED);
        w.uleb(u64::from(reg_num));
    }
    w.uleb(words);
}

/// Exact byte length of the FDE's DWARF frame program for `frame` on `platform`, computed in registers.
fn frame_program_len(frame: Frame, platform: Platform) -> usize {
    if platform.is_x86_64() {
        // adv 1, def_cfa_offset 16, offset rbp 2; adv 3, def_cfa_register rbp; per push adv, offset.
        return 8 + 3 * x64_pushes(frame).count();
    }
    let mut len = 10usize;
    for (k, (at_lower, at_higher)) in frame.pairs().enumerate() {
        let k_u64 = usize_to_u64(k);
        let below = 16 + 16 * (k_u64 + 1);
        len += 1 + cfa_offset_len(at_lower, below / 8) + cfa_offset_len(at_higher, (below - 8) / 8);
    }
    len
}

/// Writes the FDE's DWARF frame program for `frame` on `platform` directly into a [`SliceWriter`].
///
/// - AArch64: `blaze_code::eh::frame_program` (`stp x29, x30`, `mov x29, sp`, saved pairs).
/// - x86-64 System V AMD64: after `push rbp` (1 byte) CFA is `rsp + 16` with `rbp` at `CFA - 16`;
///   after `mov rbp, rsp` (3 bytes) CFA is `rbp + 16`; after the `k`th callee-saved push
///   (1 byte for `rbx` = DWARF reg 3, 2 bytes for `r12`..`r15` = DWARF regs 12..15) that
///   register is at `CFA - 24 - 8k`.
fn write_frame_program(frame: Frame, platform: Platform, w: &mut SliceWriter<'_>) {
    if platform.is_x86_64() {
        w.push(CFA_ADVANCE_LOC | 1);
        w.push(CFA_DEF_CFA_OFFSET);
        w.uleb(16);
        write_cfa_offset(w, X64_DWARF_RBP, 2);
        w.push(CFA_ADVANCE_LOC | 3);
        w.push(CFA_DEF_CFA_REGISTER);
        w.uleb(u64::from(X64_DWARF_RBP));
        for (k, reg_num) in x64_pushes(frame).enumerate() {
            w.push(CFA_ADVANCE_LOC | if reg_num == 3 { 1 } else { 2 });
            write_cfa_offset(w, reg_num, 3 + usize_to_u64(k));
        }
        return;
    }
    w.push(CFA_ADVANCE_LOC | 1);
    w.push(CFA_DEF_CFA_OFFSET);
    w.uleb(16);
    write_cfa_offset(w, reg::FP, 2);
    write_cfa_offset(w, reg::LR, 1);
    w.push(CFA_ADVANCE_LOC | 1);
    w.push(CFA_DEF_CFA_REGISTER);
    w.uleb(u64::from(reg::FP));
    for (k, (at_lower, at_higher)) in frame.pairs().enumerate() {
        let k_u64 = usize_to_u64(k);
        let below = 16 + 16 * (k_u64 + 1);
        w.push(CFA_ADVANCE_LOC | 1);
        write_cfa_offset(w, at_lower, below / 8);
        write_cfa_offset(w, at_higher, (below - 8) / 8);
    }
}

fn fde_size(frame: Frame, platform: Platform, lands: bool) -> Option<usize> {
    if platform == Platform::MacosArm64 && !lands {
        return Some(0);
    }
    let header = if lands { 21usize } else { 17usize };
    let raw = header.checked_add(frame_program_len(frame, platform))?;
    raw.checked_add(7).map(|n| n & !7)
}

#[derive(Clone, Copy, Default)]
struct FnEhMeta {
    has_frame: bool,
    lands: bool,
    lsda_len: usize,
    fde_len: Option<usize>,
}

/// Parallel version of [`tables`]: measures LSDA & FDE lengths in parallel, computes exact
/// section offsets deterministically, writes all LSDAs and FDEs (including final pc-relative
/// pointers) directly into disjoint slices via `runner.try_map_splits_mut`, and builds `__unwind_info`
/// / `.eh_frame_hdr` rows in parallel. Byte-for-byte identical to [`tables`] (Rule 25).
fn tables_par<R: ExportRunner>(
    covered: &[Covered<'_>],
    personality_at: Option<u64>,
    at: u64,
    platform: Platform,
    outside: Option<&Outside<'_, '_>>,
    runner: &R,
) -> Result<EhSections, ExportError> using alloc: Alloc<'_> {
    let n = covered.len();
    u32_of(u64_of(n, "covered function count")?, "covered function count")?;
    for c in covered {
        table_end(c.at, u64::from(c.unwind.code_len()), 1)?;
    }
    let mut meta = LinearGuard::new(
        Vec::try_from_elem(FnEhMeta::default(), n)
            .map_err(|cause| ExportError::Allocation { what: "EH metadata", cause })?,
        |v: Vec<FnEhMeta>| v.free(),
    );
    runner.try_for_each_chunk_mut(meta.as_mut_slice(), 256, |start, chunk| {
        for (i, slot) in chunk.iter_mut().enumerate() {
            let Some(&c) = covered.get(start.saturating_add(i)) else {
                continue;
            };
            let Some(frame) = c.unwind.frame() else {
                continue;
            };
            let lands = c.unwind.lands();
            let lsda_len = if lands {
                lsda_table_len(&c.unwind)
            } else {
                0
            };
            let fde_len = fde_size(frame, platform, lands);
            *slot = FnEhMeta { has_frame: true, lands, lsda_len, fde_len };
        }
    }).map_err(|error| ExportError::Runner { what: "EH frame metadata", error })?;

    // Pass 1 (sequential prefix sum): check personality, compute `given[k].lsda` & `except_tab` splits.
    let mut given = LinearGuard::new(
        Vec::try_with_capacity(n)
            .map_err(|cause| ExportError::Allocation { what: "EH offsets", cause })?,
        |v: Vec<Given>| v.free(),
    );
    let mut lsda_indices = LinearGuard::new(Vec::new(), |v: Vec<usize>| v.free());
    let mut lsda_splits = LinearGuard::new(Vec::new(), |v: Vec<usize>| v.free());
    lsda_splits.push(0);
    let mut except_len = 0usize;
    let mut landing = 0u32;
    for (k, (&c, &m)) in covered.iter().zip(meta.iter()).enumerate() {
        if m.has_frame != c.unwind.frame().is_some() {
            return Err(ExportError::IncompleteWorker { what: "EH frame metadata" });
        }
        let lsda = if m.lands {
            if personality_at.is_none() {
                return Err(ExportError::NoPersonality { symbol: c.symbol });
            }
            let padded = except_len.checked_add(3).map(|n| n & !3)
                .ok_or(ExportError::TooLarge { what: "except_tab offset", len: u64::MAX })?;
            let offset = u64_of(padded, "except_tab offset")?;
            let len = m.lsda_len;
            let end = padded.checked_add(len).ok_or(ExportError::TooLarge { what: "except_tab length", len: u64::MAX })?;
            lsda_indices.push(k);
            // Each split covers `[prev_end .. end]`; the worker writes at `padded - prev_end .. end - prev_end`
            // while leading 0..3 pad bytes stay zero-initialized.
            lsda_splits.push(end);
            except_len = end;
            landing += 1;
            Some(offset)
        } else {
            None
        };
        given.push(Given { fde: None, lsda });
    }

    // Pass 2 (parallel): write every landing function's LSDA directly into its disjoint slice of `except`.
    let mut except = LinearGuard::new(Vec::new(), |v: Vec<u8>| v.free());
    except.try_reserve_exact(except_len).map_err(|cause| ExportError::Allocation { what: "except_tab", cause })?;
    resize_zero(&mut except, except_len)?;
    if !lsda_indices.is_empty() {
        let mut lsda_done = LinearGuard::new(
            Vec::try_from_elem(None, lsda_indices.len())
                .map_err(|cause| ExportError::Allocation { what: "LSDA results", cause })?,
            |v: Vec<Option<bool>>| v.free(),
        );
        let lsda_idx_slice = lsda_indices.as_slice();
        let lsda_splits_slice = lsda_splits.as_slice();
        let given_slice = given.as_slice();
        runner.try_map_splits_mut(
            except.as_mut_slice(),
            lsda_splits_slice,
            lsda_done.as_mut_slice(),
            |part_idx, slice| {
                let Some(&k) = lsda_idx_slice.get(part_idx) else { return false };
                let Some(&prev_end) = lsda_splits_slice.get(part_idx) else { return false };
                let Some(g) = given_slice.get(k) else { return false };
                let Some(c) = covered.get(k) else { return false };
                let Some(offset) = g.lsda else { return false };
                let Ok(lsda_off) = usize::try_from(offset) else { return false };
                let Some(pad_lead) = lsda_off.checked_sub(prev_end) else { return false };
                let Some(dst) = slice.get_mut(pad_lead..) else { return false };
                write_lsda_into_slice(&c.unwind, dst) == dst.len()
            },
        ).map_err(|error| ExportError::Runner { what: "LSDA encoding", error })?;
        if lsda_done.iter().any(|&done| done != Some(true)) {
            return Err(ExportError::IncompleteWorker { what: "LSDA encoding" });
        }
    }

    // Pass 3 (sequential prefix sum): write CIEs and compute exact FDE offsets & splits.
    let mut cie_bytes = LinearGuard::new(Vec::with_capacity(96), |v: Vec<u8>| v.free());
    let mut cie_patches = LinearGuard::new(Vec::new(), |v: Vec<(usize, PatchTo)>| v.free());
    let plain_cie = match platform {
        Platform::MacosArm64 | Platform::WindowsX86_64 | Platform::WindowsArm64 => None,
        Platform::LinuxArm64 | Platform::LinuxX86_64 => {
            let offset = cie_bytes.len();
            cie(&mut cie_bytes, platform, None, &mut cie_patches)?;
            Some(offset)
        }
    };
    let landing_cie = match (landing, personality_at) {
        (0, Some(_)) | (_, None) => plain_cie,
        (_, Some(routine)) => {
            let offset = cie_bytes.len();
            cie(&mut cie_bytes, platform, Some(routine), &mut cie_patches)?;
            Some(offset)
        }
    };

    let cie_len = cie_bytes.len();
    let mut fde_cursor = cie_len;
    let mut fde_entries = LinearGuard::new(Vec::new(), |v: Vec<(usize, u32, usize)>| v.free()); // (k, CIE back reference, fde_start)
    let mut fde_splits = LinearGuard::new(Vec::new(), |v: Vec<usize>| v.free());
    fde_splits.push(0);
    let mut functions = 0u32;
    for (k, (&m, g)) in meta.iter().zip(given.iter_mut()).enumerate() {
        if !m.has_frame {
            continue;
        }
        functions += 1;
        if platform == Platform::MacosArm64 && g.lsda.is_none() {
            continue;
        }
        let Some(cie_at) = (match g.lsda {
            Some(_) => landing_cie,
            None => plain_cie,
        }) else {
            continue;
        };
        let fde_len = m.fde_len.ok_or(ExportError::TooLarge { what: "FDE length", len: u64::MAX })?;
        let start = fde_cursor;
        let back = start.checked_add(4).and_then(|at| at.checked_sub(cie_at))
            .ok_or(ExportError::TooLarge { what: "FDE back reference", len: u64::MAX })?;
        let back = u32_of(u64_of(back, "FDE back reference")?, "an FDE's CIE pointer")?;
        let _ = u32_of(usize_to_u64(fde_len.saturating_sub(4)), "an eh_frame entry's length")?;
        g.fde = Some(u32_of(usize_to_u64(start), "an FDE's offset in eh_frame")?);
        fde_entries.push((k, back, start));
        fde_cursor = start.checked_add(fde_len).ok_or(ExportError::TooLarge { what: "eh_frame length", len: u64::MAX })?;
        fde_splits.push(fde_cursor - cie_len);
    }
    let fdes_total = fde_cursor - cie_len;
    let native_at = fde_cursor;
    #[cfg(not(feature = "native"))]
    let native_bytes: &[u8] = &[];
    #[cfg(feature = "native")]
    let native_bytes = match outside {
        Some(o) => {
            let (_, bytes) = o.eh_frame()?;
            functions = functions.checked_add(u32_of(u64_of(o.image.frames.len(), "native FDE count")?, "native FDE count")?)
                .ok_or(ExportError::TooLarge { what: "combined FDE count", len: u64::MAX })?;
            bytes
        }
        None => &[],
    };
    let eh_frame_len = native_at
        .checked_add(native_bytes.len())
        .and_then(|v| v.checked_add(4))
        .ok_or(ExportError::TooLarge { what: "eh_frame total length", len: u64::MAX })?;

    let eh_frame_at = at;
    let except_tab_at = table_end(eh_frame_at, usize_to_u64(eh_frame_len), TABLE_ALIGN)?;
    let index_at = table_end(except_tab_at, usize_to_u64(except.len()), TABLE_ALIGN)?;

    // Patch CIE pc-relative fields (0 or 1 entry).
    for &(field, to) in cie_patches.iter() {
        let target = match to {
            PatchTo::Image(image) => image,
            PatchTo::Lsda(lsda) => except_tab_at + lsda,
        };
        let field_u64 = usize_to_u64(field);
        let bytes = rel32(target, eh_frame_at + field_u64, "a pc-relative pointer in eh_frame")?;
        crate::bytes::put32(&mut cie_bytes, field, u32::from_le_bytes(bytes))
            .ok_or(ExportError::IncompleteWorker { what: "CIE pointer" })?;
    }

    // Pass 4 (parallel): allocate final `eh_frame` once and write every FDE directly into its disjoint slice.
    let mut f = LinearGuard::new(Vec::new(), |v: Vec<u8>| v.free());
    f.try_reserve_exact(eh_frame_len).map_err(|cause| ExportError::Allocation { what: "eh_frame", cause })?;
    resize_zero(&mut f, eh_frame_len)?;
    f.get_mut(..cie_len).ok_or(ExportError::IncompleteWorker { what: "CIE prefix" })?
        .copy_from_slice(cie_bytes.as_slice());

    if !fde_entries.is_empty() {
        let mut fde_results = LinearGuard::new(
            Vec::try_from_elem(None, fde_entries.len())
                .map_err(|cause| ExportError::Allocation { what: "FDE results", cause })?,
            |v: Vec<Option<Result<(), ExportError>>>| v.free(),
        );
        let fde_entries_slice = fde_entries.as_slice();
        let fde_splits_slice = fde_splits.as_slice();
        let given_slice = given.as_slice();
        if let Some(fde_region) = f.get_mut(cie_len..cie_len + fdes_total) {
            runner.try_map_splits_mut(
                fde_region,
                fde_splits_slice,
                fde_results.as_mut_slice(),
                |part_idx, slice| {
                    let Some(&(k, back, fde_start)) = fde_entries_slice.get(part_idx) else {
                        return Err(ExportError::IncompleteWorker { what: "FDE encoding" });
                    };
                    let Some(&c) = covered.get(k) else {
                        return Err(ExportError::IncompleteWorker { what: "FDE encoding" });
                    };
                    let Some(frame) = c.unwind.frame() else {
                        return Err(ExportError::IncompleteWorker { what: "FDE encoding" });
                    };
                    let slice_len = slice.len();
                    if fde_splits_slice.get(part_idx + 1).and_then(|end| end.checked_sub(fde_start - cie_len)) != Some(slice_len) {
                        return Err(ExportError::IncompleteWorker { what: "FDE split length" });
                    }
                    let mut w = SliceWriter::new(slice);
                    let fde_body_len = u32_of(
                        usize_to_u64(slice_len.saturating_sub(4)),
                        "an eh_frame entry's length",
                    )?;
                    w.extend(&fde_body_len.to_le_bytes());
                    w.extend(&back.to_le_bytes());
                    let pc_field = eh_frame_at + usize_to_u64(fde_start + 8);
                    w.extend(&rel32(c.at, pc_field, "a pc-relative pointer in eh_frame")?);
                    w.extend(&c.unwind.code_len().to_le_bytes());
                    match given_slice.get(k).and_then(|g| g.lsda) {
                        Some(lsda) => {
                            w.uleb(4);
                            let lsda_field = eh_frame_at + usize_to_u64(fde_start + w.pos);
                            w.extend(&rel32(except_tab_at + lsda, lsda_field, "a pc-relative pointer in eh_frame")?);
                        }
                        None => w.uleb(0),
                    }
                    write_frame_program(frame, platform, &mut w);
                    if w.pos > slice_len {
                        return Err(ExportError::Remeasured {
                            what: "FDE", measured: u64_of(slice_len, "FDE length")?, written: u64_of(w.pos, "FDE length")?,
                        });
                    }
                    while w.pos < slice_len {
                        w.push(CFA_NOP);
                    }
                    Ok(())
                },
            ).map_err(|error| ExportError::Runner { what: "FDE encoding", error })?;
        }
        for res in fde_results.iter().copied() {
            res.ok_or(ExportError::IncompleteWorker { what: "FDE encoding" })??;
        }
    }

    // Native `eh_frame` tail + pc-relative relocations (followed by the 4 zero terminator bytes already in `f`).
    #[cfg(feature = "native")]
    if let Some(o) = outside {
        let (was, bytes) = o.eh_frame()?;
        let dst = f.get_mut(native_at..).and_then(|tail| tail.get_mut(..bytes.len()))
            .ok_or(ExportError::IncompleteWorker { what: "native eh_frame tail" })?;
        dst.copy_from_slice(bytes);
        o.relocate_eh_frame(was, eh_frame_at, native_at, dst)?;
    }

    let mut unwind_info = LinearGuard::new(Vec::new(), |v: Vec<u8>| v.free());
    let mut eh_frame_hdr = LinearGuard::new(Vec::new(), |v: Vec<u8>| v.free());
    match platform {
        Platform::MacosArm64 => write_unwind_info_par(covered, &given, outside, native_at, &mut unwind_info, runner)?,
        Platform::LinuxArm64 | Platform::LinuxX86_64 => write_eh_frame_hdr(covered, &given, outside, native_at, eh_frame_at, index_at, functions, &mut eh_frame_hdr)?,
        Platform::WindowsX86_64 | Platform::WindowsArm64 => {}
    }
    table_end(index_at, u64_of(unwind_info.len().max(eh_frame_hdr.len()), "unwind index length")?, 1)?;
    Ok(EhSections {
        platform,
        eh_frame_at,
        eh_frame: LinearGuard::dismiss(f),
        except_tab_at,
        except_tab: LinearGuard::dismiss(except),
        unwind_info_at: index_at,
        unwind_info: LinearGuard::dismiss(unwind_info),
        eh_frame_hdr_at: index_at,
        eh_frame_hdr: LinearGuard::dismiss(eh_frame_hdr),
        functions,
        landing,
    })
}

/// Reserve the measured index once and emit directly into the export buffer.
fn append_unwind_info(rows: &[Row], out: &mut Vec<u8>) -> Result<(), ExportError> using alloc: Alloc<'_> {
    let len = native_unwind::unwind_info_len(rows).map_err(unwind_index_error)?;
    out.try_reserve_exact(len).map_err(|cause| ExportError::Allocation { what: "__unwind_info", cause })?;
    native_unwind::write_unwind_info(rows, |word| out.extend_from_slice(&word.to_le_bytes()))
        .map_err(unwind_index_error)
}

/// Parallel row-building variant of [`write_unwind_info`].
fn write_unwind_info_par<R: ExportRunner>(
    covered: &[Covered<'_>],
    given: &[Given],
    outside: Option<&Outside<'_, '_>>,
    native_at: usize,
    out: &mut Vec<u8>,
    runner: &R,
) -> Result<(), ExportError> using alloc: Alloc<'_> {
    #[cfg(not(feature = "native"))]
    let _ = (outside, native_at);
    #[cfg(feature = "native")]
    let native_rows = outside.map_or(0, |o| o.image.unwind.len());
    #[cfg(not(feature = "native"))]
    let native_rows = 0;
    let mut rust_rows = LinearGuard::new(
        Vec::try_from_elem(Err(ExportError::IncompleteWorker { what: "compact unwind row" }), covered.len())
            .map_err(|cause| ExportError::Allocation { what: "compact unwind results", cause })?,
        |v: Vec<Result<Row, ExportError>>| v.free(),
    );
    runner.try_for_each_chunk_mut(rust_rows.as_mut_slice(), 512, |start, chunk| {
        for (i, slot) in chunk.iter_mut().enumerate() {
            let k = start.saturating_add(i);
            let Some(c) = covered.get(k) else { continue };
            let Some(&g) = given.get(k) else { continue };
            let end = match covered.get(k + 1) {
                Some(next) => next.at,
                None => c.at + u64::from(c.unwind.code_len()),
            };
            *slot = u32_of(end - c.at, "a function's length in __unwind_info").and_then(|length| {
                encoding(c, g).map(|enc| Row {
                    start: c.at,
                    length,
                    encoding: enc,
                    personality: None,
                    lsda: None,
                })
            });
        }
    }).map_err(|error| ExportError::Runner { what: "compact unwind row", error })?;
    let row_count = covered.len().checked_add(native_rows)
        .ok_or(ExportError::TooLarge { what: "compact unwind row count", len: u64::MAX })?;
    let mut rows = LinearGuard::new(
        Vec::try_with_capacity(row_count)
            .map_err(|cause| ExportError::Allocation { what: "compact unwind rows", cause })?,
        |v: Vec<Row>| v.free(),
    );
    for r in rust_rows.iter().copied() {
        rows.push(r?);
    }
    #[cfg(feature = "native")]
    if let Some(o) = outside {
        o.append_rows(native_at, &mut rows)?;
    }
    append_unwind_info(&rows, out)
}

/// The tables for `covered` (sorted by address), the personality routine at `personality_at`,
/// the first table at `at` ([`TABLES_ALIGN`]-aligned).
#[cfg(test)]
fn tables(
    covered: &[Covered<'_>],
    personality_at: Option<u64>,
    at: u64,
    platform: Platform,
    outside: Option<&Outside<'_, '_>>,
) -> Result<EhSections, ExportError> using alloc: Alloc<'_> {
    // The LSDAs first: their bytes do not depend on where anything is.
    let mut except = LinearGuard::new(Vec::new(), |v: Vec<u8>| v.free());
    let mut given = LinearGuard::new(Vec::with_capacity(covered.len()), |v: Vec<Given>| v.free());
    let mut landing = 0u32;
    for c in covered {
        let lsda = match c.unwind.frame().is_some() && c.unwind.lands() {
            false => None,
            true => {
                if personality_at.is_none() {
                    return Err(ExportError::NoPersonality { symbol: c.symbol });
                }
                crate::bytes::pad(&mut except, 4, ExportError::TooLarge { what: "except_tab padding", len: u64::MAX },
                    |cause| ExportError::Allocation { what: "except_tab padding", cause })?;
                let offset = u64_of(except.len(), "except_tab offset")?;
                let lsda_len = lsda_table_len(&c.unwind);
                let base = except.len();
                except.resize(base + lsda_len, 0);
                write_lsda_into_slice(&c.unwind, &mut except[base..base + lsda_len]);
                landing += 1;
                Some(offset)
            }
        };
        given.push(Given { fde: None, lsda });
    }

    // `eh_frame`, its pc-relative fields filled once every table's place is known.
    // On Mach-O, every framed Rust function without an LSDA uses `COMPACT_FRAME` directly in
    // `__unwind_info` and never references `__eh_frame` (matching Apple `ld64`/`lld`), so only
    // landing functions emit a Rust FDE. Skipping dead FDEs keeps `__eh_frame` compact so
    // DWARF-mode FDE offsets stay within `__unwind_info`'s 24-bit field even on large binaries.
    let mut f = LinearGuard::new(Vec::new(), |v: Vec<u8>| v.free());
    let mut patches = LinearGuard::new(Vec::new(), |v: Vec<(usize, PatchTo)>| v.free());
    let plain_cie = match platform {
        Platform::MacosArm64 | Platform::WindowsX86_64 | Platform::WindowsArm64 => None,
        Platform::LinuxArm64 | Platform::LinuxX86_64 => {
            let offset = f.len();
            cie(&mut f, platform, None, &mut patches)?;
            Some(offset)
        }
    };
    let landing_cie = match (landing, personality_at) {
        (0, Some(_)) | (_, None) => plain_cie,
        (_, Some(routine)) => {
            let offset = f.len();
            cie(&mut f, platform, Some(routine), &mut patches)?;
            Some(offset)
        }
    };
    let mut functions = 0u32;
    for (k, c) in covered.iter().enumerate() {
        let Some(frame) = c.unwind.frame() else {
            continue;
        };
        functions += 1;
        if platform == Platform::MacosArm64 && given[k].lsda.is_none() {
            continue;
        }
        let Some(cie_at) = (match given[k].lsda {
            Some(_) => landing_cie,
            None => plain_cie,
        }) else {
            continue;
        };
        let start = f.len();
        f.extend_from_slice(&[0; 4]);
        let back = u32_of(u64_of(f.len() - cie_at, "FDE back reference")?, "an FDE's CIE pointer")?;
        f.extend_from_slice(&back.to_le_bytes());
        patches.push((f.len(), PatchTo::Image(c.at)));
        f.extend_from_slice(&[0; 4]);
        f.extend_from_slice(&c.unwind.code_len().to_le_bytes());
        match given[k].lsda {
            Some(lsda) => {
                uleb(&mut f, 4);
                patches.push((f.len(), PatchTo::Lsda(lsda)));
                f.extend_from_slice(&[0; 4]);
            }
            None => uleb(&mut f, 0),
        }
        let prog_len = frame_program_len(frame, platform);
        let prog_base = f.len();
        f.resize(prog_base + prog_len, 0);
        let mut pw = SliceWriter::new(&mut f[prog_base..prog_base + prog_len]);
        write_frame_program(frame, platform, &mut pw);
        finish(&mut f, start)?;
        given[k].fde = Some(u32_of(u64_of(start, "FDE offset")?, "an FDE's offset in eh_frame")?);
    }
    // The native image's CIEs and FDEs, after Rust's, before the one terminator.
    let native_at = f.len();
    #[cfg(feature = "native")]
    if let Some(o) = outside {
        let (was, bytes) = o.eh_frame()?;
        f.extend_from_slice(bytes);
        o.relocate_eh_frame(was, at, native_at, &mut f[native_at..])?;
        functions = functions.checked_add(u32_of(u64_of(o.image.frames.len(), "native FDE count")?, "native FDE count")?)
            .ok_or(ExportError::TooLarge { what: "combined FDE count", len: u64::MAX })?;
    }
    f.extend_from_slice(&[0; 4]);

    let eh_frame_at = at;
    let except_tab_at = table_end(eh_frame_at, u64_of(f.len(), "eh_frame length")?, TABLE_ALIGN)?;
    let index_at = table_end(except_tab_at, u64_of(except.len(), "except_tab length")?, TABLE_ALIGN)?;
    for &(field, to) in patches.iter() {
        let target = match to {
            PatchTo::Image(image) => image,
            PatchTo::Lsda(lsda) => except_tab_at + lsda,
        };
        let bytes = rel32(target, eh_frame_at + u64_of(field, "eh_frame field offset")?, "a pc-relative pointer in eh_frame")?;
        f[field..field + 4].copy_from_slice(&bytes);
    }

    let mut unwind_info = LinearGuard::new(Vec::new(), |v: Vec<u8>| v.free());
    let mut eh_frame_hdr = LinearGuard::new(Vec::new(), |v: Vec<u8>| v.free());
    match platform {
        Platform::MacosArm64 => write_unwind_info(covered, &given, outside, native_at, &mut unwind_info)?,
        Platform::LinuxArm64 | Platform::LinuxX86_64 => write_eh_frame_hdr(covered, &given, outside, native_at, eh_frame_at, index_at, functions, &mut eh_frame_hdr)?,
        Platform::WindowsX86_64 | Platform::WindowsArm64 => {}
    }
    Ok(EhSections {
        platform,
        eh_frame_at,
        eh_frame: LinearGuard::dismiss(f),
        except_tab_at,
        except_tab: LinearGuard::dismiss(except),
        unwind_info_at: index_at,
        unwind_info: LinearGuard::dismiss(unwind_info),
        eh_frame_hdr_at: index_at,
        eh_frame_hdr: LinearGuard::dismiss(eh_frame_hdr),
        functions,
        landing,
    })
}

/// The `unwind_info` encoding of one function (the module's doc says which form when).
fn encoding(c: &Covered<'_>, given: Given) -> Result<u32, ExportError> {
    let Some(frame) = c.unwind.frame() else {
        return Ok(0);
    };
    match given.lsda {
        None => Ok(compact(frame)),
        Some(_) => match given.fde {
            Some(fde) if fde & !DWARF_OFFSET == 0 => Ok(COMPACT_DWARF | fde),
            Some(fde) => Err(ExportError::TooLarge { what: "an FDE's offset in __unwind_info's DWARF mode (24 bits)", len: u64::from(fde) }),
            None => Ok(0),
        },
    }
}

/// Mach-O's one `__unwind_info`, by the `blaze-unwind` writer (the one builder of the format, rule
/// 30): a row per placed Rust function, reaching the next one's start (so the padding between
/// two needs no entry of its own), then the native image's rows moved by its `shift`, their
/// DWARF-mode offsets moved by where its FDEs sit in the one eh_frame (`native_at`), their
/// personalities (GOT cells) and LSDAs by `shift`.
#[cfg(test)]
fn write_unwind_info(
    covered: &[Covered<'_>],
    given: &[Given],
    outside: Option<&Outside<'_, '_>>,
    native_at: usize,
    out: &mut Vec<u8>,
) -> Result<(), ExportError> using alloc: Alloc<'_> {
    #[cfg(not(feature = "native"))]
    let _ = (outside, native_at);
    #[cfg(feature = "native")]
    let native_rows = outside.map_or(0, |o| o.image.unwind.len());
    #[cfg(not(feature = "native"))]
    let native_rows = 0;
    let mut rows = LinearGuard::new(Vec::with_capacity(covered.len() + native_rows), |v: Vec<Row>| v.free());
    for (k, c) in covered.iter().enumerate() {
        let end = match covered.get(k + 1) {
            Some(next) => next.at,
            None => c.at + u64::from(c.unwind.code_len()),
        };
        let length = u32_of(end - c.at, "a function's length in __unwind_info")?;
        rows.push(Row { start: c.at, length, encoding: encoding(c, given[k])?, personality: None, lsda: None });
    }
    #[cfg(feature = "native")]
    if let Some(o) = outside {
        o.append_rows(native_at, &mut rows)?;
    }
    append_unwind_info(&rows, out)
}

// The header is already serialized. Heap-sort its eight-byte rows in place
// without casting the byte buffer or allocating another table.
#[cfg(feature = "native")]
fn sort_eh_rows(rows: &mut [u8]) -> Option<()> {
    fn row(rows: &mut [u8], index: usize) -> Option<&mut [u8; 8]> {
        rows.get_mut(index.checked_mul(8)?..)?.get_mut(..8)?.try_into().ok()
    }
    fn key(rows: &mut [u8], index: usize) -> Option<(i32, i32)> {
        let [a, b, c, d, e, f, g, h] = *row(rows, index)?;
        Some((i32::from_le_bytes([a, b, c, d]), i32::from_le_bytes([e, f, g, h])))
    }
    fn swap(rows: &mut [u8], a: usize, b: usize) -> Option<()> {
        let left = *row(rows, a)?;
        let right = core::mem::replace(row(rows, b)?, left);
        *row(rows, a)? = right;
        Some(())
    }
    fn sift(rows: &mut [u8], mut root: usize, len: usize) -> Option<()> {
        while root < len / 2 {
            let mut child = 2 * root + 1;
            if child + 1 < len && key(rows, child)? < key(rows, child + 1)? {
                child += 1;
            }
            if key(rows, root)? >= key(rows, child)? {
                break;
            }
            swap(rows, root, child)?;
            root = child;
        }
        Some(())
    }
    if rows.len() % 8 != 0 {
        return None;
    }
    let count = rows.len() / 8;
    for root in (0..count / 2).rev() {
        sift(rows, root, count)?;
    }
    for end in (1..count).rev() {
        swap(rows, 0, end)?;
        sift(rows, 0, end)?;
    }
    Some(())
}

/// ELF's `.eh_frame_hdr` at image offset `hdr_at`, for the `functions` FDEs of `eh_frame` at
/// `eh_frame_at` (both the program's FDEs and any merged native image's FDEs, sorted by initial
/// location as LSB 5.0 requires for binary search).
fn write_eh_frame_hdr(
    covered: &[Covered<'_>],
    given: &[Given],
    outside: Option<&Outside<'_, '_>>,
    native_at: usize,
    eh_frame_at: u64,
    hdr_at: u64,
    functions: u32,
    out: &mut Vec<u8>,
) -> Result<(), ExportError> using alloc: Alloc<'_> {
    #[cfg(not(feature = "native"))]
    let _ = (outside, native_at);
    let size = native_unwind::header_size(functions);
    table_end(hdr_at, size, 1)?;
    let size = usize_of(size, "eh_frame_hdr length")?;
    out.try_reserve_exact(size).map_err(|cause| ExportError::Allocation { what: "eh_frame_hdr", cause })?;
    out.push(1);
    out.push(PCREL_SDATA4);
    out.push(UDATA4);
    out.push(DATAREL_SDATA4);
    out.extend_from_slice(&rel32(eh_frame_at, table_end(hdr_at, 4, 1)?, "eh_frame_hdr's eh_frame_ptr")?);
    out.extend_from_slice(&functions.to_le_bytes());
    #[cfg(feature = "native")]
    let table_start = out.len();
    for (k, c) in covered.iter().enumerate() {
        let entry = given.get(k).ok_or(ExportError::IncompleteWorker { what: "eh_frame_hdr entry" })?;
        let Some(fde) = entry.fde else {
            continue;
        };
        out.extend_from_slice(&rel32(c.at, hdr_at, "an initial location in eh_frame_hdr")?);
        let fde_at = table_end(eh_frame_at, u64::from(fde), 1)?;
        out.extend_from_slice(&rel32(fde_at, hdr_at, "an FDE address in eh_frame_hdr")?);
    }
    #[cfg(feature = "native")]
    if let Some(o) = outside {
        let (was, bytes) = o.eh_frame()?;
        let native_off = u64_of(native_at, "native eh_frame offset")?;
        let native_base = table_end(eh_frame_at, native_off, 1)?;
        for frame in o.image.frames.iter() {
            let fde_off = Outside::fde_offset(was, bytes, frame)?;
            let fde_at = table_end(native_base, fde_off, 1)?;
            let initial = frame.start.checked_add(o.shift)
                .ok_or(ExportError::TooLarge { what: "native FDE initial location", len: u64::MAX })?;
            table_end(initial, u64::from(frame.range), 1)?;
            out.extend_from_slice(&rel32(initial, hdr_at, "a native initial location in eh_frame_hdr")?);
            out.extend_from_slice(&rel32(fde_at, hdr_at, "a native FDE address in eh_frame_hdr")?);
        }
        out.get_mut(table_start..).and_then(sort_eh_rows)
            .ok_or(ExportError::IncompleteWorker { what: "eh_frame_hdr rows" })?;
    }
    Ok(())
}

/// Flattens every member's `bzcode10` unwind rows into one contiguous slice plus per-member
/// start offsets (`offsets.len() == members.len() + 1`), enabling lock-free parallel
/// [`unwind::of_rows`] construction with zero per-worker allocation.
fn collect_unwind_rows(members: &[Member<'_>]) -> Result<(Vec<UnwindRow>, Vec<usize>), ExportError> using alloc: Alloc<'_> {
    let mut total = 0usize;
    for m in members {
        total = total.checked_add(m.record.unwind_rows())
            .ok_or(ExportError::TooLarge { what: "unwind row count", len: u64::MAX })?;
    }
    let mut rows = LinearGuard::new(Vec::new(), |v: Vec<UnwindRow>| v.free());
    rows.try_reserve_exact(total).map_err(|cause| ExportError::Allocation { what: "unwind rows", cause })?;
    let mut offsets = LinearGuard::new(
        Vec::try_with_capacity(members.len().saturating_add(1))
            .map_err(|cause| ExportError::Allocation { what: "unwind member offsets", cause })?,
        |v: Vec<usize>| v.free(),
    );
    offsets.push(0);
    for m in members {
        let r = m.record;
        for k in 0..r.unwind_rows() {
            rows.push(r.unwind_row(k));
        }
        offsets.push(rows.len());
    }
    Ok((LinearGuard::dismiss(rows), LinearGuard::dismiss(offsets)))
}

/// The two offsets are consecutive entries in the prefix sum from collect_unwind_rows.
fn member_rows<'a>(rows: &'a [UnwindRow], offsets: &[usize], index: usize) -> Result<&'a [UnwindRow], ExportError> {
    let invalid = ExportError::IncompleteWorker { what: "unwind member row range" };
    let mut bounds = offsets.get(index..).ok_or(invalid)?.iter();
    let start = *bounds.next().ok_or(invalid)?;
    let end = *bounds.next().ok_or(invalid)?;
    rows.get(start..end).ok_or(invalid)
}

/// Validates and builds one member's [`MemberUnwind`] from its `bzcode10` frame and materialized rows.
fn member_unwind<'r>(m: &Member<'_>, rows: &'r [UnwindRow], platform: Platform) -> Result<MemberUnwind<'r>, ExportError> {
    let code_len = u32::try_from(m.record.code().len())
        .map_err(|cause| ExportError::Integer { cause, what: "a function's code length", len: crate::par::usize_to_u64(m.record.code().len()) })?;
    let frame = m.record.unwind_frame();
    // DW_EH_PE_sdata4 also governs the FDE's address_range field.
    if frame.is_some() && !platform.is_windows() && (platform != Platform::MacosArm64 || rows.iter().any(|row| row.action != Action::Continue)) {
        i32::try_from(code_len).map_err(|cause| ExportError::Integer { cause, what: "FDE address range", len: u64::from(code_len) })?;
    }
    match platform {
        Platform::LinuxX86_64 => unwind::of_rows_x86_64(frame, rows, code_len),
        Platform::WindowsX86_64 => {
            // Win64 uses d_pairs for extra saves. Only validate the shared GPR prologue here.
            let gprs = frame.map(|fr| Frame { d_pairs: 0, ..fr });
            unwind::of_rows_x86_64(gprs, rows, code_len)
        }
        Platform::LinuxArm64 | Platform::MacosArm64 | Platform::WindowsArm64 => unwind::of_rows(frame, rows, code_len),
    }.map_err(|error| ExportError::UnwindRows { symbol: m.symbol, error })?;
    Ok(MemberUnwind { frame, rows, code_len })
}

/// The bytes the tables of `functions` take at most, measured before layout: every function's
/// tables written as if laid end to end, plus what alignment can add. `lay_out` keeps this many
/// bytes after the code.
pub fn eh_room(functions: &[Member<'_>], personality: Option<Symbol>, platform: Platform) -> Result<u64, ExportError> using alloc: Alloc<'_> {
    eh_room_with(functions, personality, platform, None)
}

/// Per-member unwind metadata measured in parallel by [`eh_room_with_par`] without allocating
/// LSDA or frame-program byte buffers.
#[derive(Clone, Copy, Default)]
struct RoomMemberMeta {
    code_len: u32,
    frame: Option<Frame>,
    lands: bool,
    lsda_len: usize,
    fde_len: Option<usize>,
}

/// [`eh_room`] with the program's native image (native_merge.rs): its eh_frame bytes and rows
/// join the measure, the image at a stand-in place after the code (the size depends on the
/// rows' count, not their addresses).
pub fn eh_room_with(functions: &[Member<'_>], personality: Option<Symbol>, platform: Platform, natives: Option<&Image<'_>>) -> Result<u64, ExportError> using alloc: Alloc<'_> {
    eh_room_with_par(functions, personality, platform, natives, &SequentialExportRunner)
}

/// Parallel [`eh_room_with`]: runs per-member `unwind::of_rows`, zero-allocation LSDA/FDE length
/// computation, and Mach-O `__unwind_info` row construction across `runner`, folded in exact
/// member order for bit-for-bit identical room bounds regardless of worker count (Rule 25).
pub fn eh_room_with_par<R: ExportRunner>(
    functions: &[Member<'_>],
    personality: Option<Symbol>,
    platform: Platform,
    natives: Option<&Image<'_>>,
    runner: &R,
) -> Result<u64, ExportError> using alloc: Alloc<'_> {
    if platform.is_windows() {
        // PE32+ places `.pdata` / `.xdata` unwind tables in dedicated sections after `.data`,
        // not trailing `.text`.
        return Ok(0);
    }
    let n = functions.len();
    u32_of(u64_of(n, "function count")?, "function count")?;
    let (rows_buf, row_offsets) = collect_unwind_rows(functions)?;
    let rows_buf = LinearGuard::new(rows_buf, |v| v.free());
    let row_offsets = LinearGuard::new(row_offsets, |v| v.free());
    let rows_slice = rows_buf.as_slice();
    let offsets_slice = row_offsets.as_slice();
    let mut raw_meta = LinearGuard::new(
        Vec::try_from_elem(None, n)
            .map_err(|cause| ExportError::Allocation { what: "EH room results", cause })?,
        |v: Vec<Option<Result<RoomMemberMeta, ExportError>>>| v.free(),
    );
    runner.try_for_each_chunk_mut(raw_meta.as_mut_slice(), 256, |start, chunk| {
        for (i, slot) in chunk.iter_mut().enumerate() {
            let idx = start.saturating_add(i);
            let Some(f) = functions.get(idx) else {
                continue;
            };
            let unwind = member_rows(rows_slice, offsets_slice, idx)
                .and_then(|rows| member_unwind(f, rows, platform));
            *slot = Some(unwind.map(|unwind| {
                let frame = unwind.frame();
                let lands = frame.is_some() && unwind.lands();
                let lsda_len = if lands {
                    lsda_table_len(&unwind)
                } else {
                    0
                };
                let fde_len = frame.and_then(|fr| fde_size(fr, platform, lands));
                RoomMemberMeta { code_len: unwind.code_len(), frame, lands, lsda_len, fde_len }
            }));
        }
    }).map_err(|error| ExportError::Runner { what: "EH member metadata", error })?;

    // Deterministic fold pass 1: unwrap `unwind::read` errors in exact member order and compute
    // each member's stand-in address `at`.
    let mut meta = LinearGuard::new(
        Vec::try_with_capacity(n)
            .map_err(|cause| ExportError::Allocation { what: "EH metadata", cause })?,
        |v: Vec<RoomMemberMeta>| v.free(),
    );
    let mut member_at = LinearGuard::new(
        Vec::try_with_capacity(n)
            .map_err(|cause| ExportError::Allocation { what: "EH member addresses", cause })?,
        |v: Vec<u64>| v.free(),
    );
    let mut at = 0u64;
    for slot in raw_meta.iter().copied() {
        let m = slot.ok_or(ExportError::IncompleteWorker { what: "EH room metadata" })??;
        at = table_end(at, 0, 16)?;
        member_at.push(at);
        at = table_end(at, u64::from(m.code_len), 1)?;
        meta.push(m);
    }

    let base = table_end(at, 0, TABLES_ALIGN)?;
    let personality_at = personality.map(|_| 0u64);
    #[cfg(feature = "native")]
    let page = match platform {
        Platform::MacosArm64 => NATIVE_PAGE,
        Platform::LinuxArm64 => crate::elf::PAGE,
        Platform::LinuxX86_64 | Platform::WindowsX86_64 | Platform::WindowsArm64 => crate::elf::PAGE_X86_64,
    };
    #[cfg(feature = "native")]
    let standin = match natives {
        Some(image) => Some(Outside { image, shift: table_end(base, page, page)? }),
        None => None,
    };
    #[cfg(feature = "native")]
    let outside = standin.as_ref();
    #[cfg(not(feature = "native"))]
    let _ = natives;

    // Deterministic fold pass 2: compute `except_tab` length and landing count.
    let mut except_len = 0u64;
    let mut landing = 0u32;
    for (k, m) in meta.iter().enumerate() {
        if m.lands {
            if personality_at.is_none() {
                let sym = functions.get(k).ok_or(ExportError::IncompleteWorker { what: "EH member symbol" })?.symbol;
                return Err(ExportError::NoPersonality { symbol: sym });
            }
            let len = u64_of(m.lsda_len, "LSDA length")?;
            except_len = crate::error::aligned(except_len, TABLE_ALIGN).and_then(|at| at.checked_add(len))
                .ok_or(ExportError::TooLarge { what: "except_tab length", len: u64::MAX })?;
            landing += 1;
        }
    }

    // Deterministic fold pass 3: measure CIEs and FDE offsets in exact member order.
    let mut scratch_cie = LinearGuard::new(Vec::with_capacity(64), |v: Vec<u8>| v.free());
    let mut scratch_patches = LinearGuard::new(Vec::new(), |v: Vec<(usize, PatchTo)>| v.free());
    let mut eh_frame_len = 0u64;
    let plain_cie = match platform {
        Platform::MacosArm64 | Platform::WindowsX86_64 | Platform::WindowsArm64 => None,
        Platform::LinuxArm64 | Platform::LinuxX86_64 => {
            scratch_cie.clear();
            scratch_patches.clear();
            cie(&mut scratch_cie, platform, None, &mut scratch_patches)?;
            let off = eh_frame_len;
            eh_frame_len += usize_to_u64(scratch_cie.len());
            Some(off)
        }
    };
    let landing_cie = match (landing, personality_at) {
        (0, Some(_)) | (_, None) => plain_cie,
        (_, Some(routine)) => {
            scratch_cie.clear();
            scratch_patches.clear();
            cie(&mut scratch_cie, platform, Some(routine), &mut scratch_patches)?;
            let off = eh_frame_len;
            eh_frame_len += usize_to_u64(scratch_cie.len());
            Some(off)
        }
    };

    let mut fde_offs = LinearGuard::new(
        Vec::try_with_capacity(n)
            .map_err(|cause| ExportError::Allocation { what: "FDE offsets", cause })?,
        |v: Vec<Option<u32>>| v.free(),
    );
    let mut fn_count = 0u32;
    for m in meta.iter() {
        let mut fde = None;
        if m.frame.is_some() {
            fn_count += 1;
            let emit_fde = platform != Platform::MacosArm64 || m.lands;
            if emit_fde {
                let cie = if m.lands { landing_cie } else { plain_cie };
                if let Some(cie_at) = cie {
                    let start = eh_frame_len;
                    let _ = u32_of((start + 4) - cie_at, "an FDE's CIE pointer")?;
                    let size = m.fde_len.ok_or(ExportError::TooLarge { what: "FDE length", len: u64::MAX })?;
                    let fde_len = u64_of(size, "FDE length")?;
                    let _ = u32_of(fde_len.saturating_sub(4), "an eh_frame entry's length")?;
                    fde = Some(u32_of(start, "an FDE's offset in eh_frame")?);
                    eh_frame_len += fde_len;
                }
            }
        }
        fde_offs.push(fde);
    }

    #[cfg(feature = "native")]
    let native_at = usize_of(eh_frame_len, "native eh_frame offset")?;
    #[cfg(feature = "native")]
    if let Some(o) = outside {
        let (_, bytes) = o.eh_frame()?;
        eh_frame_len += usize_to_u64(bytes.len());
        fn_count = fn_count.checked_add(u32_of(u64_of(o.image.frames.len(), "native FDE count")?, "native FDE count")?)
            .ok_or(ExportError::TooLarge { what: "combined FDE count", len: u64::MAX })?;
    }
    eh_frame_len += 4;

    let eh_frame_at = base;
    let except_tab_at = table_end(eh_frame_at, eh_frame_len, TABLE_ALIGN)?;
    let index_at = table_end(except_tab_at, except_len, TABLE_ALIGN)?;

    let index_len: u64 = match platform {
        Platform::MacosArm64 => {
            #[cfg(feature = "native")]
            let native_rows = outside.map_or(0, |o| o.image.unwind.len());
            #[cfg(not(feature = "native"))]
            let native_rows = 0;
            let mut rust_rows = LinearGuard::new(
                Vec::try_from_elem(Err(ExportError::IncompleteWorker { what: "compact unwind row" }), n)
                    .map_err(|cause| ExportError::Allocation { what: "compact unwind results", cause })?,
                |v: Vec<Result<Row, ExportError>>| v.free(),
            );
            let meta_slice = meta.as_slice();
            let member_at_slice = member_at.as_slice();
            let fde_offs_slice = fde_offs.as_slice();
            runner.try_for_each_chunk_mut(rust_rows.as_mut_slice(), 512, |start, chunk| {
                for (i, slot) in chunk.iter_mut().enumerate() {
                    let k = start.saturating_add(i);
                    let Some(&m) = meta_slice.get(k) else { continue };
                    let Some(&cur_at) = member_at_slice.get(k) else { continue };
                    let end = match member_at_slice.get(k + 1) {
                        Some(&next_at) => next_at,
                        None => cur_at + u64::from(m.code_len),
                    };
                    let enc = match m.frame {
                        None => Ok(0),
                        Some(frame) if !m.lands => Ok(compact(frame)),
                        Some(_) => match fde_offs_slice.get(k).copied().flatten() {
                            Some(fde) if fde & !DWARF_OFFSET == 0 => Ok(COMPACT_DWARF | fde),
                            Some(fde) => Err(ExportError::TooLarge {
                                what: "an FDE's offset in __unwind_info's DWARF mode (24 bits)",
                                len: u64::from(fde),
                            }),
                            None => Ok(0),
                        },
                    };
                    *slot = u32_of(end - cur_at, "a function's length in __unwind_info").and_then(|length| {
                        enc.map(|encoding| Row {
                            start: cur_at,
                            length,
                            encoding,
                            personality: None,
                            lsda: None,
                        })
                    });
                }
            }).map_err(|error| ExportError::Runner { what: "compact unwind measurement", error })?;
            let row_count = n.checked_add(native_rows)
                .ok_or(ExportError::TooLarge { what: "compact unwind row count", len: u64::MAX })?;
            let mut rows = LinearGuard::new(
                Vec::try_with_capacity(row_count)
                    .map_err(|cause| ExportError::Allocation { what: "compact unwind rows", cause })?,
                |v: Vec<Row>| v.free(),
            );
            for r in rust_rows.iter().copied() {
                rows.push(r?);
            }
            #[cfg(feature = "native")]
            if let Some(o) = outside {
                o.append_rows(native_at, &mut rows)?;
            }
            usize_to_u64(native_unwind::unwind_info_len(&rows).map_err(unwind_index_error)?)
        }
        Platform::LinuxArm64 | Platform::LinuxX86_64 => native_unwind::header_size(fn_count),
        Platform::WindowsX86_64 | Platform::WindowsArm64 => 0,
    };

    let measured_end = table_end(index_at, index_len, 1)?;
    table_end(measured_end - base, ROOM_SLACK, 1)
}

/// The tables written for `laid` at their place after the code, refused unless they end within
/// the room [`eh_room`] measured (`laid.tables_room`): the second pass's check, in every build,
/// against the measure itself rather than the page `lay_out` rounded it up to (which would hide
/// a measure that came out short by less than the rounding).
fn within_room(laid: &Laid<'_, '_>, tables: EhSections) -> Result<EhSections, ExportError> using alloc: Alloc<'_> {
    let tables = LinearGuard::new(tables, |v| v.free());
    let need = tables.end() - laid.text_end();
    if need > laid.tables_room || tables.end() > laid.const_at {
        return Err(ExportError::EhRoom { need, room: laid.tables_room.min(laid.const_at.saturating_sub(laid.text_end())) });
    }
    Ok(LinearGuard::dismiss(tables))
}

/// The tables of the laid-out program: one entry per placed function that is not folded (a
/// folded function's code, and so its rows, are its representative's), placed after the code
/// at the next 8-aligned offset, in the room [`eh_room`] measured. `functions` are the members
/// `laid` was made of; `personality` is the program's `eh_personality` routine, one of them.
pub fn eh_sections(laid: &Laid<'_, '_>, functions: &[Member<'_>], personality: Option<Symbol>, platform: Platform) -> Result<EhSections, ExportError> using alloc: Alloc<'_> {
    eh_sections_with(laid, functions, personality, platform, None)
}

/// [`eh_sections`] with the program's native image placed by native_merge.rs (`outside`): one
/// `__eh_frame` and one `__unwind_info` over the Rust functions and the image (main's ruling (a)).
pub fn eh_sections_with(
    laid: &Laid<'_, '_>,
    functions: &[Member<'_>],
    personality: Option<Symbol>,
    platform: Platform,
    outside: Option<&Outside<'_, '_>>,
) -> Result<EhSections, ExportError> using alloc: Alloc<'_> {
    eh_sections_with_par(laid, functions, personality, platform, outside, &SequentialExportRunner)
}

/// Parallel [`eh_sections_with`]: runs per-function `unwind::of_rows`, LSDA encoding, FDE
/// encoding, and compact-unwind row building across `runner`, producing byte-for-byte identical
/// sections regardless of worker count (Rule 25).
pub fn eh_sections_with_par<R: ExportRunner>(
    laid: &Laid<'_, '_>,
    functions: &[Member<'_>],
    personality: Option<Symbol>,
    platform: Platform,
    outside: Option<&Outside<'_, '_>>,
    runner: &R,
) -> Result<EhSections, ExportError> using alloc: Alloc<'_> {
    let personality_at = match personality {
        None => None,
        Some(routine) => {
            let mut at = None;
            for p in laid.placed.iter() {
                if p.symbol == routine {
                    at = Some(p.at);
                    break;
                }
            }
            match at {
                Some(at) => Some(at),
                None => return Err(ExportError::PersonalityNotPlaced { personality: routine }),
            }
        }
    };
    let (rows_buf, row_offsets) = collect_unwind_rows(functions)?;
    let rows_buf = LinearGuard::new(rows_buf, |v| v.free());
    let row_offsets = LinearGuard::new(row_offsets, |v| v.free());
    let rows_slice = rows_buf.as_slice();
    let offsets_slice = row_offsets.as_slice();
    let mut active_placed = LinearGuard::new(
        Vec::try_with_capacity(laid.placed.len())
            .map_err(|cause| ExportError::Allocation { what: "active placements", cause })?,
        |v: Vec<usize>| v.free(),
    );
    for (idx, p) in laid.placed.iter().enumerate() {
        if !p.folded {
            active_placed.push(idx);
        }
    }
    let mut covered_slots = LinearGuard::new(
        Vec::try_from_elem(None, active_placed.len())
            .map_err(|cause| ExportError::Allocation { what: "covered function results", cause })?,
        |v: Vec<Option<Result<Covered<'_>, ExportError>>>| v.free(),
    );
    if laid.placed_member.len() == laid.placed.len() {
        let active_slice = active_placed.as_slice();
        let placed_slice = laid.placed.as_slice();
        let member_idx_slice = laid.placed_member.as_slice();
        runner.try_for_each_chunk_mut(covered_slots.as_mut_slice(), 256, |start, chunk| {
            for (i, slot) in chunk.iter_mut().enumerate() {
                let Some(&p_idx) = active_slice.get(start.saturating_add(i)) else { continue };
                let Some(p) = placed_slice.get(p_idx) else { continue };
                let m_idx = member_idx_slice
                    .get(p_idx)
                    .and_then(|&v| usize::try_from(v).ok())
                    .unwrap_or(usize::MAX);
                *slot = Some(match functions.get(m_idx) {
                    Some(func) if func.symbol == p.symbol => {
                        member_rows(rows_slice, offsets_slice, m_idx)
                            .and_then(|rows| member_unwind(func, rows, platform))
                            .map(|unwind| Covered { symbol: p.symbol, at: p.at, unwind })
                    }
                    Some(_) | None => Err(ExportError::EhNoRecord { symbol: p.symbol }),
                });
            }
        }).map_err(|error| ExportError::Runner { what: "covered function", error })?;
    } else {
        let mut by_symbol = LinearGuard::new(
            Vec::try_with_capacity(functions.len())
                .map_err(|cause| ExportError::Allocation { what: "EH member index", cause })?,
            |v: Vec<u32>| v.free(),
        );
        for i in 0..functions.len() {
            let idx = u32::try_from(i).map_err(|cause| ExportError::Integer { cause, what: "function member count", len: crate::par::usize_to_u64(i) })?;
            by_symbol.push(idx);
        }
        by_symbol.sort_unstable_by(|&a, &b| {
            let sa = usize::try_from(a).ok().and_then(|i| functions.get(i)).map(|m| m.symbol);
            let sb = usize::try_from(b).ok().and_then(|i| functions.get(i)).map(|m| m.symbol);
            sa.cmp(&sb)
        });
        let active_slice = active_placed.as_slice();
        let placed_slice = laid.placed.as_slice();
        let by_sym_slice = by_symbol.as_slice();
        runner.try_for_each_chunk_mut(covered_slots.as_mut_slice(), 256, |start, chunk| {
            for (i, slot) in chunk.iter_mut().enumerate() {
                let Some(&p_idx) = active_slice.get(start.saturating_add(i)) else { continue };
                let Some(p) = placed_slice.get(p_idx) else { continue };
                let res = match by_sym_slice.binary_search_by(|&m_i| {
                    let sym = usize::try_from(m_i).ok().and_then(|u| functions.get(u)).map(|m| m.symbol);
                    sym.cmp(&Some(p.symbol))
                }) {
                    Ok(k) => {
                        let m_idx = by_sym_slice.get(k).and_then(|&v| usize::try_from(v).ok()).unwrap_or(usize::MAX);
                        match functions.get(m_idx) {
                            Some(func) => {
                                member_rows(rows_slice, offsets_slice, m_idx)
                                    .and_then(|rows| member_unwind(func, rows, platform))
                                    .map(|unwind| Covered { symbol: p.symbol, at: p.at, unwind })
                            }
                            None => Err(ExportError::EhNoRecord { symbol: p.symbol }),
                        }
                    }
                    Err(_) => Err(ExportError::EhNoRecord { symbol: p.symbol }),
                };
                *slot = Some(res);
            }
        }).map_err(|error| ExportError::Runner { what: "covered function", error })?;
    }
    let mut covered = LinearGuard::new(
        Vec::try_with_capacity(active_placed.len())
            .map_err(|cause| ExportError::Allocation { what: "covered functions", cause })?,
        |v: Vec<Covered<'_>>| v.free(),
    );
    for slot in covered_slots.iter().copied() {
        covered.push(slot.ok_or(ExportError::IncompleteWorker { what: "covered function" })??);
    }
    let key = |c: &Covered<'_>| (c.at, c.symbol);
    if covered.iter().zip(covered.iter().skip(1)).any(|(a, b)| key(a) > key(b)) {
        covered.sort_unstable_by_key(key);
    }
    let at = table_end(laid.text_at, laid.text_len_bytes(), TABLES_ALIGN)?;
    within_room(laid, tables_par(&covered, personality_at, at, platform, outside, runner)?)
}

#[cfg(test)]
#[path = "eh_out_tests.rs"]
mod tests;

#[cfg(test)]
mod par_tests {
    #[cfg(feature = "native")]
    use super::Outside;
    use super::{
        Alloc, CFA_ADVANCE_LOC, CFA_DEF_CFA_OFFSET, CFA_DEF_CFA_REGISTER, CFA_OFFSET, Covered,
        ExportError, ExportRunner, LinearGuard, Member, Platform, ROOM_SLACK, SequentialExportRunner,
        SliceWriter, Symbol, TABLES_ALIGN, Vec, collect_unwind_rows, eh_room, eh_room_with,
        eh_room_with_par, eh_sections_with_par, frame_program_len, measure_tables, member_unwind,
        native_unwind, tables, unwind, up, write_eh_frame_hdr, write_frame_program,
    };
    use blaze_code::record::{Space, Target};
    use blaze_code::unwind::{Action, Frame, Row as UnwindRow};
    use blaze_tier::record::{
        Declare, DeclaredKind, Declares, Emitted, Reloc, RelocKind, declare, encoded,
        read as read_v2, seal,
    };
    use crate::input::Tier;
    use crate::layout::lay_out;
    use core::fmt::Write as _;

    use blaze_own::FixedString;

    use crate::tests::ThreadExportRunner;
    use crate::{elf, macho};

    struct TestDeclares;
    impl Declares for TestDeclares {
        fn declared(&self, t: Target) -> Option<Declare<'_>> {
            match t.space {
                Space::Func => Some(Declare { kind: DeclaredKind::Instance, item: 1, name: b"fn" }),
                Space::Static => Some(Declare { kind: DeclaredKind::Static, item: 1, name: b"" }),
                Space::Vtable => Some(Declare { kind: DeclaredKind::Vtable, item: 1, name: b"vt" }),
                Space::Tls => Some(Declare { kind: DeclaredKind::ThreadLocal, item: 1, name: b"" }),
                Space::Outside | Space::WeakOutside => None,
            }
        }
    }

    fn encode_v2(mut r: Emitted<'_>) -> Vec<u8> using alloc: Alloc<'_> {
        declare(&mut r, &TestDeclares).unwrap();
        encoded(&seal(r).unwrap(), alloc).into_vec()
    }

    #[cfg(feature = "native")]
    #[test]
    fn native_fde_extent_includes_the_length_word() {
        let frame = blaze_native::image::Frame { at: 0x1008, len: 16, start: 0, range: 4 };
        let mut bytes = [0; 24];
        bytes[..4].copy_from_slice(&4u32.to_le_bytes());
        bytes[8..12].copy_from_slice(&12u32.to_le_bytes());
        bytes[12..16].copy_from_slice(&12u32.to_le_bytes());
        assert_eq!(Outside::fde_offset(0x1000, &bytes, &frame), Ok(8));
        assert!(Outside::fde_offset(0x1000, &bytes[..23], &frame).is_err());
        for (field, word) in [(12, 0u32), (12, 13), (4, 1), (0, 3), (0, 5), (0, u32::MAX)] {
            let mut bad = bytes;
            bad[field..field + 4].copy_from_slice(&word.to_le_bytes());
            assert!(Outside::fde_offset(0x1000, &bad, &frame).is_err());
        }
        bytes[8..12].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(Outside::fde_offset(0x1000, &bytes, &frame).is_err());
    }

    #[test]
    fn sysv_rejects_win64_only_saved_registers() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut r = Emitted::new_in(alloc);
            r.is_x86_64 = true;
            r.code.extend_from_slice(&[0x55, 0x48, 0x89, 0xe5, 0xc3]);
            r.unwind_frame = Some(Frame { x_pairs: 0, d_pairs: 1 });
            let bytes = LinearGuard::new(encode_v2(r), |v| v.free());
            let m = Member { symbol: Symbol::of_name("frame"), record: read_v2(bytes.as_slice()).unwrap(), tier: Some(Tier::Fast) };
            assert!(matches!(member_unwind(&m, &[], Platform::LinuxX86_64),
                Err(ExportError::UnwindRows { error: unwind::UnwindError::FrameBits { .. }, .. })));
            assert!(member_unwind(&m, &[], Platform::WindowsX86_64).is_ok());
        }
    }

    #[test]
    fn eh_sections_with_par_is_byte_identical_to_serial_tables_across_platforms_and_workers() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let personality_sym = Symbol::of_name("rust_eh_personality");
            let main_sym = Symbol::of_name("main");

            let num_fns = 128usize;
            let mut name_buf = FixedString::<64>::new();

            for platform in [Platform::MacosArm64, Platform::LinuxArm64, Platform::LinuxX86_64] {
                let mut records = LinearGuard::new(Vec::new(), |mut v: Vec<(Symbol, Vec<u8>)>| {
                    while let Some((_, bytes)) = v.pop() {
                        bytes.free();
                    }
                    v.free();
                });
                // Personality (no frame)
                {
                    let mut r = Emitted::new_in(alloc);
                    if platform == Platform::LinuxX86_64 {
                        r.code.push(0xC3); // ret
                    } else {
                        r.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes());
                    }
                    records.push((personality_sym, encode_v2(r)));
                }
                // Mix of plain frames, x-pair + d-pair frames, Cleanup / Catch / Terminate landing pads, and no-frame fns.
                for idx in 0..num_fns {
                    let sym = if idx == 0 {
                        main_sym
                    } else {
                        name_buf.clear();
                        assert_eq!(write!(name_buf, "fn_{idx}"), Ok(()));
                        Symbol::of_name(name_buf.as_str())
                    };
                    let mut r = Emitted::new_in(alloc);
                    // Unique instruction sequence so records do not fold identically.
                    r.code.extend_from_slice(&0xA9BF_7BFDu32.to_le_bytes()); // stp x29, x30, [sp, #-16]!
                    r.code.extend_from_slice(&0x9100_03FDu32.to_le_bytes()); // mov x29, sp
                    name_buf.clear();
                    assert_eq!(write!(name_buf, "fn_{}", (idx + 1) % num_fns), Ok(()));
                    let next_sym = Symbol::of_name(name_buf.as_str());
                    let target = u32::try_from(r.targets.len()).unwrap();
                    r.targets.push(Target { space: Space::Func, symbol: if idx + 1 == num_fns { main_sym } else { next_sym } });
                    r.code.extend_from_slice(&0x9000_0010u32.to_le_bytes());
                    r.code.extend_from_slice(&0xF940_0210u32.to_le_bytes());
                    r.code.extend_from_slice(&0xD63F_0200u32.to_le_bytes());
                    if platform == Platform::LinuxX86_64 {
                        r.relocs.push(Reloc { at: 8, in_relro: false, kind: RelocKind::Pc32, target, addend: -4 });
                    } else {
                        r.relocs.push(Reloc { at: 8, in_relro: false, kind: RelocKind::GotPage21, target, addend: 0 });
                        r.relocs.push(Reloc { at: 12, in_relro: false, kind: RelocKind::GotPageOff12, target, addend: 0 });
                    }
                    let imm = u32::try_from(idx & 0xFFFF).unwrap();
                    r.code.extend_from_slice(&(0x5280_0000u32 | (imm << 5)).to_le_bytes()); // mov w0, #idx
                    for _ in 0..10 {
                        r.code.extend_from_slice(&0xD503_201Fu32.to_le_bytes()); // nop
                    }
                    r.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes()); // ret
                    r.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes()); // landing pad at offset 68

                    match idx % 5 {
                        0 => {
                            r.unwind_frame = Some(Frame { x_pairs: 0b00101, d_pairs: if platform.is_x86_64() { 0 } else { 0b0011 } });
                            r.unwind.push(UnwindRow { start: 48, len: 12, landing: 68, action: Action::Cleanup });
                        }
                        1 => {
                            r.unwind_frame = Some(Frame { x_pairs: 0b11111, d_pairs: if platform.is_x86_64() { 0 } else { 0b1111 } });
                            r.unwind.push(UnwindRow { start: 48, len: 8, landing: 68, action: Action::Catch });
                            r.unwind.push(UnwindRow { start: 56, len: 4, landing: 68, action: Action::Terminate });
                        }
                        2 => {
                            r.unwind_frame = Some(Frame::PLAIN);
                            r.unwind.push(UnwindRow { start: 48, len: 12, landing: 68, action: Action::Terminate });
                        }
                        3 => {
                            r.unwind_frame = Some(Frame { x_pairs: 0b00011, d_pairs: 0 });
                        }
                        _ => {
                            // No frame description
                        }
                    }
                    records.push((sym, encode_v2(r)));
                }

                let mut members = LinearGuard::new(Vec::with_capacity(records.len()), |v: Vec<Member<'_>>| v.free());
                for (sym, bytes) in records.iter() {
                    members.push(Member { symbol: *sym, record: read_v2(bytes.as_slice()).unwrap(), tier: Some(Tier::Fast) });
                }

                let plan = match platform {
                    Platform::MacosArm64 => macho::plan(),
                    Platform::LinuxArm64 => elf::plan(),
                    Platform::LinuxX86_64 => elf::plan_x86_64(),
                    Platform::WindowsX86_64 | Platform::WindowsArm64 => crate::pe::plan_for(),
                };
                let room = eh_room(&members, Some(personality_sym), platform).unwrap();
                let laid = LinearGuard::new(lay_out(&members, &[], main_sym, None, plan, room, alloc).unwrap(), |v| v.free());

                // Reference output directly from serial `tables(...)`.
                let personality_at = laid.placed.iter().find(|p| p.symbol == personality_sym).map(|p| p.at);
                let (rows_buf, row_offsets) = collect_unwind_rows(&members).unwrap();
                let rows_buf = LinearGuard::new(rows_buf, |v| v.free());
                let row_offsets = LinearGuard::new(row_offsets, |v| v.free());
                let mut covered = LinearGuard::new(Vec::new(), |v: Vec<Covered<'_>>| v.free());
                for (p, &m_idx) in laid.placed.iter().zip(laid.placed_member.iter()) {
                    if !p.folded {
                        let idx = usize::try_from(m_idx).unwrap();
                        let unwind = member_unwind(&members[idx], &rows_buf[row_offsets[idx]..row_offsets[idx + 1]], platform).unwrap();
                        covered.push(Covered { symbol: p.symbol, at: p.at, unwind });
                    }
                }
                covered.sort_unstable_by_key(|c| (c.at, c.symbol));
                let at = up(laid.text_end(), TABLES_ALIGN).unwrap();
                let ref_eh = LinearGuard::new(tables(&covered, personality_at, at, platform, None).unwrap(), |v| v.free());

                for workers in [1usize, 2, 4, 8] {
                    let runner = ThreadExportRunner::new_forced(workers);
                    let par_eh = LinearGuard::new(eh_sections_with_par(
                        &laid,
                        &members,
                        Some(personality_sym),
                        platform,
                        None,
                        &runner,
                    )
                    .unwrap(), |v| v.free());
                    assert_eq!(par_eh.eh_frame_at, ref_eh.eh_frame_at);
                    assert_eq!(par_eh.except_tab_at, ref_eh.except_tab_at);
                    assert_eq!(par_eh.unwind_info_at, ref_eh.unwind_info_at);
                    assert_eq!(par_eh.eh_frame_hdr_at, ref_eh.eh_frame_hdr_at);
                    assert_eq!(par_eh.functions, ref_eh.functions);
                    assert_eq!(par_eh.landing, ref_eh.landing);
                    assert_eq!(par_eh.eh_frame.as_slice(), ref_eh.eh_frame.as_slice(), "{platform:?} eh_frame mismatch at {workers} workers");
                    assert_eq!(par_eh.except_tab.as_slice(), ref_eh.except_tab.as_slice(), "{platform:?} except_tab mismatch at {workers} workers");
                    assert_eq!(par_eh.unwind_info.as_slice(), ref_eh.unwind_info.as_slice(), "{platform:?} unwind_info mismatch at {workers} workers");
                    assert_eq!(par_eh.eh_frame_hdr.as_slice(), ref_eh.eh_frame_hdr.as_slice(), "{platform:?} eh_frame_hdr mismatch at {workers} workers");
                }
            }
        }
    }

    /// Deterministic reverse-chunk runner verifying chunk-order independence of [`eh_room_with_par`].
    struct ReverseChunkRunner {
        chunks: usize,
    }

    impl ExportRunner for ReverseChunkRunner {
        fn for_each_chunk_mut<T: Send, F>(&self, out: &mut [T], _min_chunk: usize, f: F)
        where
            F: Fn(usize, &mut [T]) + Sync,
        {
            if out.is_empty() {
                return;
            }
            let alloc = blaze_own::testing::heap().alloc();
            with alloc = alloc {
                let n = self.chunks.max(1).min(out.len());
                let step = out.len() / n + usize::from(out.len() % n != 0);
                let mut rest = out;
                let mut start = 0usize;
                let mut parts = LinearGuard::new(Vec::with_capacity(n), |v: Vec<(usize, &mut [T])>| v.free());
                while !rest.is_empty() {
                    let take = step.min(rest.len());
                    let (head, tail) = rest.split_at_mut(take);
                    parts.push((start, head));
                    start += take;
                    rest = tail;
                }
                // Visit chunks in reverse order to verify strict order independence.
                while let Some((chunk_start, slice)) = parts.pop() {
                    f(chunk_start, slice);
                }
            }
        }

        fn map_splits_mut<T: Send, R: Send, F>(
            &self,
            buf: &mut [T],
            splits: &[usize],
            results: &mut [Option<R>],
            f: F,
        ) where
            F: Fn(usize, &mut [T]) -> R + Sync,
        {
            SequentialExportRunner.map_splits_mut(buf, splits, results, f);
        }
    }

    #[test]
    fn empty_elf_index_cannot_wrap_the_address_space() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let platform = Platform::LinuxArm64;
            let span = measure_tables(&[], None, 0, platform, None).unwrap();
            // The CIE and terminator fit. Only the final header crosses 2^64.
            let base = u64::MAX - (span - 1);
            assert_eq!(measure_tables(&[], None, base - 8, platform, None).unwrap(), u64::MAX - 7);
            assert!(matches!(measure_tables(&[], None, base, platform, None), Err(ExportError::TooLarge { .. })));
            let mut out = LinearGuard::new(Vec::new(), |v: Vec<u8>| v.free());
            let hdr = u64::MAX - (native_unwind::header_size(0) - 1);
            assert!(write_eh_frame_hdr(&[], &[], None, 0, base, hdr, 0, &mut out).is_err());
            assert!(out.is_empty());
        }
    }

    #[test]
    fn eh_room_with_par_matches_serial_measure_tables_across_platforms_workers_and_shuffles() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let personality_sym = Symbol::of_name("rust_eh_personality");
            let main_sym = Symbol::of_name("main");

            let mut records = LinearGuard::new(Vec::new(), |mut v: Vec<(Symbol, Vec<u8>)>| {
                while let Some((_, bytes)) = v.pop() {
                    bytes.free();
                }
                v.free();
            });
            {
                let mut r = Emitted::new_in(alloc);
                r.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes());
                records.push((personality_sym, encode_v2(r)));
            }
            let num_fns = 160usize;
            let mut name_buf = FixedString::<64>::new();
            for idx in 0..num_fns {
                let sym = if idx == 0 {
                    main_sym
                } else {
                    name_buf.clear();
                    assert_eq!(write!(name_buf, "room_fn_{idx}"), Ok(()));
                    Symbol::of_name(name_buf.as_str())
                };
                let mut r = Emitted::new_in(alloc);
                r.code.extend_from_slice(&0xA9BF_7BFDu32.to_le_bytes());
                r.code.extend_from_slice(&0x9100_03FDu32.to_le_bytes());
                let imm = u32::try_from(idx & 0xFFFF).unwrap();
                r.code.extend_from_slice(&(0x5280_0000u32 | (imm << 5)).to_le_bytes());
                for _ in 0..14 {
                    r.code.extend_from_slice(&0xD503_201Fu32.to_le_bytes());
                }
                r.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes());
                r.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes());
                match idx % 5 {
                    0 => {
                        r.unwind_frame = Some(Frame { x_pairs: 0b00101, d_pairs: 0 });
                        r.unwind.push(UnwindRow { start: 48, len: 12, landing: 68, action: Action::Cleanup });
                    }
                    1 => {
                        r.unwind_frame = Some(Frame { x_pairs: 0b11111, d_pairs: 0 });
                        r.unwind.push(UnwindRow { start: 48, len: 8, landing: 68, action: Action::Catch });
                        r.unwind.push(UnwindRow { start: 56, len: 4, landing: 68, action: Action::Terminate });
                    }
                    2 => {
                        r.unwind_frame = Some(Frame::PLAIN);
                        r.unwind.push(UnwindRow { start: 48, len: 12, landing: 68, action: Action::Terminate });
                    }
                    3 => {
                        r.unwind_frame = Some(Frame { x_pairs: 0b00011, d_pairs: 0 });
                    }
                    _ => {}
                }
                records.push((sym, encode_v2(r)));
            }

            let mut members = LinearGuard::new(Vec::with_capacity(records.len()), |v: Vec<Member<'_>>| v.free());
            for (sym, bytes) in records.iter() {
                members.push(Member { symbol: *sym, record: read_v2(bytes.as_slice()).unwrap(), tier: Some(Tier::Fast) });
            }

            for platform in [Platform::MacosArm64, Platform::LinuxArm64, Platform::LinuxX86_64] {
                // Exact serial `measure_tables` oracle.
                let (rows_buf, row_offsets) = collect_unwind_rows(&members).unwrap();
                let rows_buf = LinearGuard::new(rows_buf, |v| v.free());
                let row_offsets = LinearGuard::new(row_offsets, |v| v.free());
                let mut covered = LinearGuard::new(Vec::with_capacity(members.len()), |v: Vec<Covered<'_>>| v.free());
                let mut at = 0u64;
                for (idx, f) in members.iter().enumerate() {
                    let unwind = member_unwind(f, &rows_buf[row_offsets[idx]..row_offsets[idx + 1]], platform).unwrap();
                    at = up(at, 16).unwrap();
                    covered.push(Covered { symbol: f.symbol, at, unwind });
                    at += u64::from(unwind.code_len());
                }
                let base = up(at, TABLES_ALIGN).unwrap();
                let oracle_room = measure_tables(&covered, Some(0), base, platform, None).unwrap() - base + ROOM_SLACK;
                let seq_room = eh_room_with(&members, Some(personality_sym), platform, None).unwrap();
                assert_eq!(seq_room, oracle_room, "{platform:?} sequential eh_room_with must match measure_tables oracle");

                for workers in [1usize, 2, 4, 8] {
                    let runner = ThreadExportRunner::new_forced(workers);
                    let par_room = eh_room_with_par(&members, Some(personality_sym), platform, None, &runner).unwrap();
                    assert_eq!(par_room, oracle_room, "{platform:?} eh_room_with_par mismatch at {workers} workers");
                }
                let shuffled = ReverseChunkRunner { chunks: 11 };
                let shuf_room = eh_room_with_par(&members, Some(personality_sym), platform, None, &shuffled).unwrap();
                assert_eq!(shuf_room, oracle_room, "{platform:?} eh_room_with_par mismatch under reverse chunk order");

                // Error parity: missing personality reports the FIRST landing member deterministically.
                let err_seq = eh_room_with(&members, None, platform, None).unwrap_err();
                let err_par = eh_room_with_par(&members, None, platform, None, &shuffled).unwrap_err();
                assert_eq!(err_seq, err_par, "{platform:?} missing-personality error must match serial order");
                assert_eq!(err_par, ExportError::NoPersonality { symbol: main_sym });
            }
        }
    }

    #[test]
    fn x86_64_frame_program_matches_hardware_verified_dwarf_encoding() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            // Plain frame (no callee-saved GPRs beyond rbp).
            let plain = Frame { x_pairs: 0, d_pairs: 0 };
            assert_eq!(frame_program_len(plain, Platform::LinuxX86_64), 8);
            let mut buf = LinearGuard::new(Vec::with_capacity(32), |v: Vec<u8>| v.free());
            buf.resize(8, 0);
            let mut w = SliceWriter::new(buf.as_mut_slice());
            write_frame_program(plain, Platform::LinuxX86_64, &mut w);
            assert_eq!(w.pos, 8);
            assert_eq!(
                buf.as_slice(),
                &[
                    CFA_ADVANCE_LOC | 1,
                    CFA_DEF_CFA_OFFSET,
                    16,
                    CFA_OFFSET | 6,
                    2,
                    CFA_ADVANCE_LOC | 3,
                    CFA_DEF_CFA_REGISTER,
                    6,
                ],
            );

            // rbx (bit 0 -> reg 3, 1-byte push) + r12 (bit 1 -> reg 12, 2-byte push) + r15 (bit 4 -> reg 15, 2-byte push).
            let saved = Frame { x_pairs: 0b10011, d_pairs: 0 };
            let len = frame_program_len(saved, Platform::LinuxX86_64);
            assert_eq!(len, 8 + 3 * 3);
            let mut sbuf = LinearGuard::new(Vec::with_capacity(len), |v: Vec<u8>| v.free());
            sbuf.resize(len, 0);
            let mut sw = SliceWriter::new(sbuf.as_mut_slice());
            write_frame_program(saved, Platform::LinuxX86_64, &mut sw);
            assert_eq!(sw.pos, len);
            assert_eq!(
                sbuf.as_slice(),
                &[
                    CFA_ADVANCE_LOC | 1,
                    CFA_DEF_CFA_OFFSET,
                    16,
                    CFA_OFFSET | 6,
                    2,
                    CFA_ADVANCE_LOC | 3,
                    CFA_DEF_CFA_REGISTER,
                    6,
                    // push rbx (1 byte): reg 3 at cfa - 24 (word 3)
                    CFA_ADVANCE_LOC | 1,
                    CFA_OFFSET | 3,
                    3,
                    // push r12 (2 bytes): reg 12 at cfa - 32 (word 4)
                    CFA_ADVANCE_LOC | 2,
                    CFA_OFFSET | 12,
                    4,
                    // push r15 (2 bytes): reg 15 at cfa - 40 (word 5)
                    CFA_ADVANCE_LOC | 2,
                    CFA_OFFSET | 15,
                    5,
                ],
            );
        }
    }
}
