//! Deterministic PE32+ executable and DLL writer & structural validator for
//! `x86_64-pc-windows-msvc` (`IMAGE_FILE_MACHINE_AMD64`) and
//! `aarch64-pc-windows-msvc` (`IMAGE_FILE_MACHINE_ARM64`).
//!
//! Sans-IO, `#![no_std]`, zero `core::fmt`, zero `as` casts, and zero
//! stored-allocator ADTs:
//!
//! - [`emit_pe32plus`] emits byte-deterministic PE32+ EXE and DLL images (`TimeDateStamp = 0`,
//!   sorted exports, sorted `.pdata`/`.xdata` unwind records, sorted `.reloc` `DIR64` base
//!   relocation blocks, full `.idata` IAT + ILT + Import Directory Table, `HIGH_ENTROPY_VA |
//!   DYNAMIC_BASE | NX_COMPAT | TERMINAL_SERVER_AWARE`, and standard Windows PE checksum).
//! - The records exporter also embeds its image identity as a CodeView RSDS GUID in a
//!   read-only `.buildid` section. The running compiler uses that identity to key its caches.
//! - [`verify_pe32plus`] is a pure `#![no_std]`, zero-allocation structural validator checking
//!   DOS/PE headers, `0x1000` VA / `0x200` file alignment, data directory bounds, IAT/ILT/IDT
//!   parity, Export Directory sort order, `.pdata`/`.xdata` unwind tables, base relocation block
//!   parity, and PE checksum.

use core::num::TryFromIntError;

use blaze_ids::Hasher;
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_own::cap::Vec;

use crate::bytes;
use crate::error::ExportError;
use crate::input::Platform;
use crate::layout::{FixTo, Laid, Member, Plan, TextEmitPlan, to_idx as u32_to_usize};

mod float_to_wide;
pub mod ucrt;
mod wide_div;
mod wide_to_float;
use crate::par::{
    ContiguousSink, EmitError, EmitImage, EmitSink, ExportLinkTimes, ExportRunner, ImageSink,
    OffsetSink, SequentialExportRunner, SliceOutputSink, VecImageSink, usize_to_u64,
};

/// Append a Windows ARM64 compiler builtin shared by PE and hosted code.
/// These leaves use only volatile registers, with no stack, calls or relocations.
/// Other names leave `code` unchanged, including UCRT wrappers that need an IAT.
pub fn arm64_builtin(name: &str, code: &mut Vec<u8>) -> bool using alloc: Alloc<'_> {
    let mut emit = |word| bytes::u32(code, word);
    match name {
        "__udivti3" => wide_div::div_rem(false, false, &mut emit),
        "__umodti3" => wide_div::div_rem(false, true, &mut emit),
        "__divti3" => wide_div::div_rem(true, false, &mut emit),
        "__modti3" => wide_div::div_rem(true, true, &mut emit),
        "__floatuntisf" => wide_to_float::to_float(false, false, &mut emit),
        "__floatuntidf" => wide_to_float::to_float(false, true, &mut emit),
        "__floattisf" => wide_to_float::to_float(true, false, &mut emit),
        "__floattidf" => wide_to_float::to_float(true, true, &mut emit),
        "__fixunssfti" => float_to_wide::from_float(false, false, &mut emit),
        "__fixunsdfti" => float_to_wide::from_float(false, true, &mut emit),
        "__fixsfti" => float_to_wide::from_float(true, false, &mut emit),
        "__fixdfti" => float_to_wide::from_float(true, true, &mut emit),
        _ => return false,
    }
    true
}

/// Statically linked compiler builtins and UCRT inline functions. The caller
/// uses the same rebased GOT slot for direct calls and function pointers.
pub(crate) struct Arm64Runtime {
    pub(crate) code: Vec<u8>,
    /// Import index and RVA in the same order as the deduplicated imports.
    entries: Vec<(usize, u64)>,
    /// Calls in these functions need the final IAT slot RVA.
    calls: Vec<(usize, &'static str)>,
}

impl Arm64Runtime {
    /// Derive dependencies from the exact instructions to be emitted. Only
    /// direct requests for inline wrappers pull in their backing UCRT exports.
    pub(crate) fn add_dependencies(imports: &mut Vec<crate::layout::Import<'_>>) using alloc: Alloc<'_> {
        use blaze_code::record::Symbol;
        for i in 0..imports.len() {
            if let Some(shim) = ucrt::Shim::named(imports[i].name) {
                shim.emit(&mut |inst| {
                    if let ucrt::Inst::Call(name) = inst {
                        imports.push(crate::layout::Import { symbol: Symbol::of_name(name), name, weak: false });
                    }
                });
            }
        }
    }

    pub(crate) fn plan(
        platform: Platform,
        imports: &[crate::layout::Import<'_>],
        start: u64,
    ) -> Self using alloc: Alloc<'_> {
        let mut code = Vec::new();
        let mut entries = Vec::new();
        let mut calls = Vec::new();
        if platform == Platform::WindowsArm64 {
            for (index, import) in imports.iter().enumerate() {
                let at = start + usize_to_u64(code.len());
                if !arm64_builtin(import.name, &mut code) {
                    let Some(shim) = ucrt::Shim::named(import.name) else { continue };
                    shim.emit(&mut |inst| match inst {
                        ucrt::Inst::Word(word) => bytes::u32(&mut code, word),
                        ucrt::Inst::Call(target) => {
                            calls.push((code.len(), target));
                            code.extend_from_slice(&[0; 12]); // adrp / ldr / blr
                        }
                    });
                }
                entries.push((index, at));
            }
        }
        Self { code, entries, calls }
    }

    fn bind_calls(
        &self, text: &mut [u8], text_at: u64, imports: &[crate::layout::Import<'_>], iat: &[u64],
    ) -> Result<(), ExportError> {
        let start = text.len().checked_sub(self.code.len())
            .ok_or(ExportError::PeEmit(PeEmitError::RelocOutOfBounds))?;
        for &(offset, name) in self.calls.as_slice() {
            let slot = imports.iter().position(|item| item.name == name)
                .and_then(|i| iat.get(i))
                .ok_or(ExportError::PeEmit(PeEmitError::RelocOutOfBounds))?;
            let at = start.checked_add(offset).ok_or(ExportError::PeEmit(PeEmitError::RelocOutOfBounds))?;
            let pc = text_at.checked_add(usize_to_u64(at)).ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
            crate::layout::emit_got_stub(text, usize_to_u64(at), pc, *slot, blaze_code::record::Symbol::of_name(name), false)?;
            bytes::put32(text, at + 8, blaze_code::a64::BLR_X16)
                .ok_or(ExportError::PeEmit(PeEmitError::RelocOutOfBounds))?;
        }
        Ok(())
    }

    pub(crate) fn len(&self) -> usize {
        self.entries.len()
    }

    pub(crate) fn address(&self, index: usize) -> Option<u64> {
        self.entries.iter().find(|&&(k, _)| k == index).map(|&(_, at)| at)
    }

    #[blaze::consumes]
    pub(crate) fn free(self) using alloc: Alloc<'_> {
        self.calls.free();
        self.entries.free();
        self.code.free();
    }
}

// ---- PE32+ Format Constants ----

pub const DOS_MAGIC: u16 = 0x5A4D; // "MZ"
pub const PE_SIGNATURE: u32 = 0x0000_4550; // "PE\0\0"
pub const PE32_PLUS_MAGIC: u16 = 0x020B;

pub const IMAGE_FILE_MACHINE_AMD64: u16 = 0x8664;
pub const IMAGE_FILE_MACHINE_ARM64: u16 = 0xAA64;

pub const SECTION_ALIGNMENT: u32 = 0x1000;
pub const FILE_ALIGNMENT: u32 = 0x0200;
pub const IMAGE_BASE_ALIGNMENT: u64 = 0x1_0000;

// PE32+ permits a 64-bit image base but caps the mapped image at 2 GiB,
// including the headers, zero-fill and the last section's alignment padding.
const MAX_IMAGE_SIZE: u32 = 1 << 31;

pub const DEFAULT_EXE_IMAGE_BASE: u64 = 0x0000_0001_4000_0000;
pub const DEFAULT_DLL_IMAGE_BASE: u64 = 0x0000_0001_8000_0000;

// COFF File Characteristics.
pub const IMAGE_FILE_EXECUTABLE_IMAGE: u16 = 0x0002;
pub const IMAGE_FILE_LARGE_ADDRESS_AWARE: u16 = 0x0020;
pub const IMAGE_FILE_DLL: u16 = 0x2000;

// PE32+ DLL Characteristics.
pub const IMAGE_DLLCHARACTERISTICS_HIGH_ENTROPY_VA: u16 = 0x0020;
pub const IMAGE_DLLCHARACTERISTICS_DYNAMIC_BASE: u16 = 0x0040;
pub const IMAGE_DLLCHARACTERISTICS_NX_COMPAT: u16 = 0x0100;
pub const IMAGE_DLLCHARACTERISTICS_TERMINAL_SERVER_AWARE: u16 = 0x8000;

pub const DEFAULT_DLL_CHARACTERISTICS: u16 = IMAGE_DLLCHARACTERISTICS_HIGH_ENTROPY_VA
    | IMAGE_DLLCHARACTERISTICS_DYNAMIC_BASE
    | IMAGE_DLLCHARACTERISTICS_NX_COMPAT
    | IMAGE_DLLCHARACTERISTICS_TERMINAL_SERVER_AWARE;

// Section Characteristics.
pub const IMAGE_SCN_CNT_CODE: u32 = 0x0000_0020;
pub const IMAGE_SCN_CNT_INITIALIZED_DATA: u32 = 0x0000_0040;
pub const IMAGE_SCN_MEM_DISCARDABLE: u32 = 0x0200_0000;
pub const IMAGE_SCN_MEM_EXECUTE: u32 = 0x2000_0000;
pub const IMAGE_SCN_MEM_READ: u32 = 0x4000_0000;
pub const IMAGE_SCN_MEM_WRITE: u32 = 0x8000_0000;

// Base Relocation Types.
pub const IMAGE_REL_BASED_ABSOLUTE: u16 = 0;
pub const IMAGE_REL_BASED_DIR64: u16 = 10;

// Data Directory Indices.
pub const DIR_EXPORT: usize = 0;
pub const DIR_IMPORT: usize = 1;
pub const DIR_EXCEPTION: usize = 3;
pub const DIR_BASERELOC: usize = 5;
pub const DIR_DEBUG: usize = 6;
pub const DIR_TLS: usize = 9;
pub const DIR_IAT: usize = 12;
pub const DIR_DELAY_IMPORT: usize = 13;
pub const NUM_DATA_DIRECTORIES: usize = 16;
const NUM_DATA_DIRECTORIES_U32: u32 = 16;

// Fixed Header Geometry.
const DOS_HEADER_AND_STUB_LEN: usize = 0x80;
const PE_SIG_LEN: usize = 4;
const COFF_HEADER_LEN: usize = 20;
const OPTIONAL_HEADER_LEN: usize = 240;
const SECTION_HEADER_LEN: usize = 40;
const SECTION_HEADER_LEN_U32: u32 = 40;
const CHECKSUM_OPT_OFFSET: usize = 64;
const DEBUG_DIRECTORY_SIZE: u32 = 28;
const IMAGE_DEBUG_TYPE_CODEVIEW: u32 = 2;
// RSDS signature, GUID, age and a NUL for the empty PDB path.
const RSDS_SIZE: u32 = 4 + 16 + 4 + 1;
const BUILD_ID_SIZE: u32 = DEBUG_DIRECTORY_SIZE + RSDS_SIZE;
const IMPORT_DESCRIPTOR_LEN: usize = 20;
const IMPORT_DESCRIPTOR_LEN_U32: u32 = 20;
const EXPORT_DIRECTORY_LEN: usize = 40;
const EXPORT_DIRECTORY_LEN_U32: u32 = 40;
const ORDINAL_IMPORT_FLAG_64: u64 = 0x8000_0000_0000_0000;

/// Maximum section headers supported by the zero-allocation [`verify_pe32plus`] validator.
const MAX_VERIFY_SECTIONS: usize = 32;

/// Minimal deterministic 128-byte DOS header + DOS stub with `e_lfanew = 0x80`.
const DOS_STUB: [u8; DOS_HEADER_AND_STUB_LEN] = [
    // DOS MZ header (64 bytes)
    0x4D, 0x5A, 0x90, 0x00, 0x03, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00, 0xFF, 0xFF, 0x00, 0x00,
    0xB8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x00, 0x00, 0x00,
    // 16-bit DOS stub: prints "This program cannot be run in DOS mode.\r\n$" and exits with 1
    0x0E, 0x1F, 0xBA, 0x0E, 0x00, 0xB4, 0x09, 0xCD, 0x21, 0xB8, 0x01, 0x4C, 0xCD, 0x21, 0x54, 0x68,
    0x69, 0x73, 0x20, 0x70, 0x72, 0x6F, 0x67, 0x72, 0x61, 0x6D, 0x20, 0x63, 0x61, 0x6E, 0x6E, 0x6F,
    0x74, 0x20, 0x62, 0x65, 0x20, 0x72, 0x75, 0x6E, 0x20, 0x69, 0x6E, 0x20, 0x44, 0x4F, 0x53, 0x20,
    0x6D, 0x6F, 0x64, 0x65, 0x2E, 0x0D, 0x0A, 0x24, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
];

// ---- Public Specification Types (0 stored allocators, 0 `core::fmt`) ----

/// Target PE32+ CPU architecture.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PeArch {
    X86_64,
    Aarch64,
}

impl PeArch {
    fn valid_entry(self, offset: u32, len: u32) -> bool {
        match self {
            Self::X86_64 => offset < len,
            Self::Aarch64 => offset & 3 == 0 && offset <= len && len - offset >= 4,
        }
    }

    pub const fn of_platform(platform: Platform) -> Option<Self> {
        match platform {
            Platform::WindowsX86_64 => Some(Self::X86_64),
            Platform::WindowsArm64 => Some(Self::Aarch64),
            Platform::MacosArm64 | Platform::LinuxArm64 | Platform::LinuxX86_64 => None,
        }
    }

    pub const fn machine(self) -> u16 {
        match self {
            Self::X86_64 => IMAGE_FILE_MACHINE_AMD64,
            Self::Aarch64 => IMAGE_FILE_MACHINE_ARM64,
        }
    }

    pub fn from_machine(machine: u16) -> Option<Self> {
        match machine {
            IMAGE_FILE_MACHINE_AMD64 => Some(Self::X86_64),
            IMAGE_FILE_MACHINE_ARM64 => Some(Self::Aarch64),
            _ => None,
        }
    }
}

/// PE32+ image kind: standalone executable or dynamically linked library.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PeKind {
    Executable,
    Dll,
}

impl PeKind {
    // The main thread can enter the same compiler routines as a bstd worker.
    // Match its 16 MiB reserve on ARM64. Windows commits pages on demand.
    fn stack_reserve(self, arch: PeArch) -> u64 {
        match (self, arch) {
            (Self::Executable, PeArch::Aarch64) => 16 << 20,
            _ => 1 << 20,
        }
    }

    pub const fn default_image_base(self) -> u64 {
        match self {
            Self::Executable => DEFAULT_EXE_IMAGE_BASE,
            Self::Dll => DEFAULT_DLL_IMAGE_BASE,
        }
    }
}

/// PE32+ Windows subsystem identifier.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PeSubsystem {
    Native,
    WindowsGui,
    WindowsCui,
    EfiApplication,
}

impl PeSubsystem {
    pub const fn to_u16(self) -> u16 {
        match self {
            Self::Native => 1,
            Self::WindowsGui => 2,
            Self::WindowsCui => 3,
            Self::EfiApplication => 10,
        }
    }

    pub fn from_u16(raw: u16) -> Option<Self> {
        match raw {
            1 => Some(Self::Native),
            2 => Some(Self::WindowsGui),
            3 => Some(Self::WindowsCui),
            10 => Some(Self::EfiApplication),
            _ => None,
        }
    }
}

/// Logical input section selector for exports and base relocations.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PeSectionKind {
    Text,
    Rdata,
    Data,
}

/// One imported symbol within a DLL's import list.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PeImportSymbol<'a> {
    ByName { hint: u16, name: &'a str },
    ByOrdinal { ordinal: u16 },
}

/// All symbols imported from one DLL (e.g. `"kernel32.dll"`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PeImportDll<'a> {
    pub dll_name: &'a str,
    pub symbols: &'a [PeImportSymbol<'a>],
}

/// One symbol exported by a DLL's `.edata` Export Directory Table.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PeExportSymbol<'a> {
    pub name: &'a str,
    pub section: PeSectionKind,
    pub offset: u32,
}

/// Export directory configuration for a PE32+ DLL.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PeExports<'a> {
    pub dll_name: &'a str,
    pub ordinal_base: u32,
    pub symbols: &'a [PeExportSymbol<'a>],
}

/// One function's unwind descriptor for `.pdata` / `.xdata`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PeUnwindEntry {
    /// Byte offset of function start within `.text`.
    pub begin_offset: u32,
    /// Byte offset of function end within `.text` (`end_offset > begin_offset`).
    pub end_offset: u32,
    /// Prolog byte length (used for x86_64 `UNWIND_INFO.SizeOfProlog`).
    pub prolog_size: u8,
}

/// Keep the ARM64 unwind recipe paired with its range when sorting the exception directory.
#[derive(Clone, Copy)]
struct PlannedUnwind {
    range: PeUnwindEntry,
    arm64: Arm64Unwind,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Arm64Unwind {
    /// Raw ranges and records that declare no frame.
    EndOnly,
    /// Scope words in the shared table, retained by index through the .pdata sort.
    /// For protected frames the handler and action table immediately follow the scopes.
    Frame { first: u32, count: u16, chained: bool, saves: Arm64Saves, protected: bool },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Arm64Saves {
    /// X19-X28 then D8-D15 in push order. FP/LR sit above the selected pairs.
    Pairs(u16),
    /// The reference emitter's Windows C variadic prologue saves the incoming
    /// X0-X7 above FP/LR to make va_list contiguous with the stack arguments.
    Variadic,
}

impl Arm64Saves {
    fn mask(self) -> u16 {
        match self {
            Self::Pairs(mask) => mask,
            Self::Variadic => 0,
        }
    }

    fn count(self) -> u32 {
        self.mask().count_ones()
    }

    fn code_bytes(self, chained: bool) -> u32 {
        let pairs = self.count();
        u32::from(chained) + 3 + u32::from(pairs != 0) + 2 * pairs
    }

    fn pop_fp_lr(self) -> u32 {
        match self {
            Self::Pairs(_) => blaze_code::a64::LDP_FP_LR,
            Self::Variadic => 0xa8c5_7bfd, // ldp fp, lr, [sp], #80
        }
    }

    fn prologue(self, code: &[u8]) -> bool {
        use blaze_code::a64::{self, Reg};
        match self {
            Self::Pairs(_) => bytes::rd_u32(code, 0) == Some(a64::STP_FP_LR) && self.matches_pairs(code, 4, false),
            Self::Variadic => {
                if code.len() < 28 || bytes::rd_u32(code, 0) != Some(0xa9bb_7bfd) { // stp fp, lr, [sp, #-80]!
                    return false;
                }
                // Require the four argument homes from blaze-emit/pass.rs. An arbitrary
                // frame without a frame word (e.g. naked asm) is not a variadic function.
                for pair in 0u8..4 {
                    let Some(store) = a64::stp(Reg::new(2 * pair), Reg::new(2 * pair + 1), Reg::FP, 16 * (1 + i32::from(pair))) else {
                        return false;
                    };
                    if bytes::rd_u32(code, 8 + 4 * usize::from(pair)) != Some(store) {
                        return false;
                    }
                }
                true
            }
        }
    }

    fn reset_sp(self) -> u32 {
        use blaze_code::a64::{self, Reg};
        if self.mask() == 0 {
            a64::mov_sp(Reg::SP, Reg::FP)
        } else {
            0xd100_03bf | ((16 * self.count()) << 10) // sub sp, fp, #saved_bytes
        }
    }

    fn pair_word(bit: u8, pop: bool) -> u32 {
        // stp r,r+1,[sp,#-16]! / ldp r,r+1,[sp],#16 for X or D registers.
        let (base, reg) = if bit < 5 {
            (if pop { 0xa8c1_03e0 } else { 0xa9bf_03e0 }, 19 + 2 * u32::from(bit))
        } else {
            (if pop { 0x6cc1_03e0 } else { 0x6dbf_03e0 }, 8 + 2 * u32::from(bit - 5))
        };
        base | ((reg + 1) << 10) | reg
    }

    fn matches_pairs(self, code: &[u8], at: usize, pop: bool) -> bool {
        let mask = self.mask();
        if mask == 0 { return true; }
        let mut pos = at;
        for bit in 0u8..9 {
            if mask & (1 << bit) != 0 {
                if pop {
                    if pos < 4 { return false; }
                    pos -= 4;
                }
                if bytes::rd_u32(code, pos) != Some(Self::pair_word(bit, pop)) {
                    return false;
                }
                if !pop { pos += 4; }
            }
        }
        true
    }
}

impl Arm64Unwind {
    // FunctionLength is an 18-bit instruction count, including for leaf records.
    const MAX_BYTES: u32 = 0x3_ffff * 4;

    fn plan_leaf(
        arch: PeArch,
        mut range: PeUnwindEntry,
        entries: &mut Vec<PlannedUnwind>,
    ) -> Result<(), PeEmitError> using alloc: Alloc<'_> {
        let end = range.end_offset;
        while arch == PeArch::Aarch64 && end - range.begin_offset > Self::MAX_BYTES {
            range.end_offset = range.begin_offset + Self::MAX_BYTES;
            entries.try_push(PlannedUnwind { range, arm64: Self::EndOnly })
                .map_err(|error| PeEmitError::Alloc(error.why))?;
            range.begin_offset = range.end_offset;
        }
        range.end_offset = end;
        entries.try_push(PlannedUnwind { range, arm64: Self::EndOnly })
            .map_err(|error| PeEmitError::Alloc(error.why))
    }

    fn frame(member: &Member<'_>, may_protect: bool) -> Result<Option<Arm64Saves>, PeEmitError> {
        let start = member.tier.is_none()
            && (member.symbol == crate::start::start_symbol("_start_win_arm64")
                || member.symbol == crate::start::start_symbol("wrapper"));
        Self::record_frame(member.symbol, member.record, member.record.code(), start, may_protect)
    }

    fn record_frame(
        symbol: blaze_code::record::Symbol,
        record: blaze_tier::record::RecordView<'_>,
        code: &[u8],
        start: bool,
        may_protect: bool,
    ) -> Result<Option<Arm64Saves>, PeEmitError> {
        if record.is_x86_64() || code.len() != record.code().len() {
            return Err(PeEmitError::InvalidArm64Frame { symbol });
        }
        // Never discard language actions under an aborting profile, or dispatch
        // a nested panic through the personality itself.
        if !may_protect && crate::layout::record_has_lsda(record) {
            return Err(PeEmitError::UnsupportedArm64LandingPad { symbol });
        }
        let saves = if start {
            Arm64Saves::Pairs(0)
        } else if let Some(frame) = record.unwind_frame() {
            Arm64Saves::Pairs(u16::from(frame.x_pairs) | (u16::from(frame.d_pairs) << 5))
        } else if Arm64Saves::Variadic.prologue(code) {
            // Frame::PLAIN would put the caller's SP at FP + 16 instead of FP + 80.
            // The variadic emitter therefore leaves the portable frame word empty.
            Arm64Saves::Variadic
        } else {
            return Ok(None);
        };
        // A declared frame must not degrade to a leaf. That would make the Windows
        // unwinder return to the current function with the current stack pointer.
        if !Self::canonical(code, saves) {
            return Err(PeEmitError::InvalidArm64Frame { symbol });
        }
        Ok(Some(saves))
    }

    fn canonical(code: &[u8], saves: Arm64Saves) -> bool {
        use blaze_code::a64;

        let fp = 4 + 4 * u32_to_usize(saves.count());
        if code.len() < fp + 8 || code.len() % 4 != 0
            || !saves.prologue(code)
            || bytes::rd_u32(code, fp) != Some(a64::MOV_FP_SP | ((16 * saves.count()) << 10))
        {
            return false;
        }
        // Every FP/LR pop must be immediately followed by a return or tail branch.
        // Do not guess about a partial or noncanonical restore sequence.
        let pop_fp_lr = saves.pop_fp_lr();
        let mut at = fp + 4;
        while at < code.len() {
            let Some(word) = bytes::rd_u32(code, at) else { return false };
            // Ignore the immediate for recognition, then require exactly the entry allocation.
            if (word & !(0x7f << 15)) == (a64::LDP_FP_LR & !(0x7f << 15)) {
                if word != pop_fp_lr || !saves.matches_pairs(code, at, true) {
                    return false;
                }
                at += 4;
                let Some(exit) = bytes::rd_u32(code, at) else { return false };
                if exit != a64::RET && exit & a64::BR.0 != a64::BR.1 && exit & a64::B.0 != a64::B.1 {
                    return false;
                }
            } else if a64::is_ret(word) {
                return false;
            }
            at += 4;
        }
        true
    }

    /// Microsoft ARM64 exception handling, "Large functions". Each fragment has
    /// its own word offsets. Never separate a restore from the rest of its epilogue.
    fn plan_frame(
        code: &[u8],
        saves: Arm64Saves,
        begin: u32,
        mut handler: Option<Arm64Handler<'_>>,
        entries: &mut Vec<PlannedUnwind>,
        scopes: &mut Vec<u32>,
    ) -> Result<(), PeEmitError> using alloc: Alloc<'_> {
        let reset_sp = saves.reset_sp();
        let pop_fp_lr = saves.pop_fp_lr();
        let pair_bytes = u32_to_usize(saves.count()) * 4;
        let mut start = 0;
        while start < code.len() {
            let chained = start != 0;
            let first = u32::try_from(scopes.len()).map_err(|_| PeEmitError::ImageTooLarge)?;
            let mut count = 0u16;
            let mut end = start;
            while end < code.len() {
                let restore = bytes::rd_u32(code, end).ok_or(PeEmitError::UnwindOutOfBounds)? == reset_sp;
                let pop = end + pair_bytes + if restore { 4 } else { 0 };
                let epilogue = bytes::rd_u32(code, pop) == Some(pop_fp_lr);
                let next = if epilogue { pop + 8 } else { end + 4 };
                if next - start > u32_to_usize(Self::MAX_BYTES) || (epilogue && count == u16::MAX) {
                    break;
                }
                if epilogue {
                    // set_fp is unnecessary if SP has already been adjusted. A
                    // continuation skips its leading end_c for every epilogue.
                    let skip = if restore { 0 } else if pair_bytes == 0 { 1 } else { 2 };
                    let index = u32::from(chained) + skip;
                    let offset = u32::try_from((end - start) / 4).map_err(|_| PeEmitError::ImageTooLarge)?;
                    scopes.try_push(offset | (index << 22)).map_err(|error| PeEmitError::Alloc(error.why))?;
                    count += 1;
                }
                end = next;
            }
            let at = |offset| u32::try_from(offset).ok().and_then(|v| begin.checked_add(v))
                .ok_or(PeEmitError::UnwindOutOfBounds);
            let range = PeUnwindEntry { begin_offset: at(start)?, end_offset: at(end)?, prolog_size: 0 };
            if let Some(h) = &mut handler {
                h.write_fragment(range.begin_offset - begin, range.end_offset - begin, scopes)?;
            }
            entries.try_push(PlannedUnwind {
                range, arm64: Self::Frame { first, count, chained, saves, protected: handler.is_some() },
            }).map_err(|error| PeEmitError::Alloc(error.why))?;
            start = end;
        }
        Ok(())
    }

    /// Unpacked .xdata. Epilogues share the prologue codes: set_fp or add_fp,
    /// saved pairs, save_fplr_x, end. end_c marks a fragment with no actual prologue.
    fn write_xdata(self, words: u32, scopes: &[u32], out: &mut Vec<u8>) using alloc: Alloc<'_> {
        const SINGLE: u32 = 1 << 21;
        const ONE_WORD: u32 = 1 << 27;
        let Self::Frame { first, count, chained, saves, protected } = self else {
            bytes::u32(out, words | ONE_WORD | SINGLE);
            out.extend_from_slice(&[0xe4, 0xe3, 0xe3, 0xe3]);
            return;
        };
        let header = words | (u32::from(protected) << 20); // X: language-specific handler
        let start = u32_to_usize(first);
        let exits = &scopes[start..start + usize::from(count)];
        let pairs = saves.count();
        let code_bytes = saves.code_bytes(chained);
        let code_words = (code_bytes + 3) / 4;
        // E=1 omits the scope word only when a single epilogue ends the range.
        let mut packed = false;
        if count == 1 {
            let index = exits[0] >> 22;
            let len = pairs + if index == u32::from(chained) { 3 } else { 2 };
            if (exits[0] & 0x3_ffff) + len == words {
                bytes::u32(out, header | (code_words << 27) | SINGLE | (index << 22));
                packed = true;
            }
        }
        if !packed {
            if count > 31 {
                bytes::u32(out, header);
                bytes::u32(out, (code_words << 16) | u32::from(count));
            } else {
                bytes::u32(out, header | (code_words << 27) | (u32::from(count) << 22));
            }
            for &scope in exits {
                bytes::u32(out, scope);
            }
        }
        if chained {
            out.push(0xe5); // end_c
        }
        if pairs == 0 {
            out.push(0xe1); // set_fp
        } else {
            out.extend_from_slice(&[0xe2, (2 * pairs).to_le_bytes()[0]]); // add_fp, scaled by 8
            for bit in (0u8..9).rev() {
                if saves.mask() & (1 << bit) == 0 { continue; }
                // save_regp_x / save_fregp_x, pre-indexed by -16. Multi-byte
                // unwind instructions are big-endian even on little-endian Windows.
                let op = if bit < 5 { 0xcc01u16 | (u16::from(bit) << 7) }
                    else { 0xda01u16 | (u16::from(bit - 5) << 7) };
                out.extend_from_slice(&op.to_be_bytes());
            }
        }
        // save_fplr_x restores FP/LR then adds (imm + 1) * 8 to SP.
        let fp_lr = match saves { Arm64Saves::Pairs(_) => 0x81, Arm64Saves::Variadic => 0x89 };
        out.extend_from_slice(&[fp_lr, 0xe4]); // save_fplr_x, end
        for _ in code_bytes..code_words * 4 {
            out.push(0xe3); // nop
        }
        if protected {
            let handler = &scopes[start + exits.len()..];
            let rows = u32_to_usize(handler[1]);
            for &word in &handler[..2 + rows * 4] {
                bytes::u32(out, word);
            }
        }
    }
}

/// Build one dynamic ARM64 table followed by its .xdata. Both RVAs use
/// the base of the launcher's run view, never its writable alias. The count
/// includes every fragment. A leaf needs no table. Without a pinned handler
/// a record requiring a landing pad must fail before publication.
pub fn arm64_jit_unwind(
    symbol: blaze_code::record::Symbol,
    record: blaze_tier::record::RecordView<'_>,
    code: &[u8],
    code_rva: u32,
    table_rva: u32,
    out: &mut Vec<u8>,
) -> Result<u32, PeEmitError> using alloc: Alloc<'_> {
    arm64_jit_unwind_with_handler(symbol, record, code, code_rva, table_rva, None, out)
}

/// As [`arm64_jit_unwind`], with an immutable resident Rust SEH handler.
/// Its run-view RVA must remain callable until all these frames retire.
pub fn arm64_jit_unwind_with_handler(
    symbol: blaze_code::record::Symbol,
    record: blaze_tier::record::RecordView<'_>,
    code: &[u8],
    code_rva: u32,
    table_rva: u32,
    handler_rva: Option<u32>,
    out: &mut Vec<u8>,
) -> Result<u32, PeEmitError> using alloc: Alloc<'_> {
    out.clear();
    if (code_rva | table_rva) & 3 != 0 || code.len() % 4 != 0 {
        return Err(PeEmitError::UnwindMisaligned);
    }
    if handler_rva.is_some_and(|rva| rva == 0 || rva & 3 != 0) {
        return Err(PeEmitError::UnwindOutOfBounds);
    }
    let Some(saves) = Arm64Unwind::record_frame(symbol, record, code, false, handler_rva.is_some())? else {
        return Ok(0);
    };
    let handler = if let Some(personality) = handler_rva
        && crate::layout::record_has_lsda(record)
    {
        let unwind = record.unwind().map_err(|_| PeEmitError::InvalidArm64Frame { symbol })?;
        Some(Arm64Handler { personality, function: code_rva, unwind, next: 0 })
    } else {
        None
    };
    arm64_jit_table(code, code_rva, table_rva, saves, handler, handler_rva, out)
}

impl ucrt::Shim {
    /// A hosted wrapper has a canonical frame and no language landing pads.
    /// Check the final code including the JIT's own call sequences.
    pub fn jit_unwind(
        self,
        symbol: blaze_code::record::Symbol,
        code: &[u8],
        code_rva: u32,
        table_rva: u32,
        out: &mut Vec<u8>,
    ) -> Result<u32, PeEmitError> using alloc: Alloc<'_> {
        out.clear();
        if (code_rva | table_rva) & 3 != 0 {
            return Err(PeEmitError::UnwindMisaligned);
        }
        let saves = self.saves();
        if !Arm64Unwind::canonical(code, saves) {
            return Err(PeEmitError::InvalidArm64Frame { symbol });
        }
        arm64_jit_table(code, code_rva, table_rva, saves, None, None, out)
    }
}

fn arm64_jit_table(
    code: &[u8],
    code_rva: u32,
    table_rva: u32,
    saves: Arm64Saves,
    handler: Option<Arm64Handler<'_>>,
    handler_rva: Option<u32>,
    out: &mut Vec<u8>,
) -> Result<u32, PeEmitError> using alloc: Alloc<'_> {
    let mut entries = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
    let mut scopes = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
    let mut xdata = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
    Arm64Unwind::plan_frame(code, saves, 0, handler, &mut entries, &mut scopes)?;
    let count = u32::try_from(entries.len()).map_err(|_| PeEmitError::ImageTooLarge)?;
    let xdata_rva = count.checked_mul(8).and_then(|n| table_rva.checked_add(n))
        .ok_or(PeEmitError::ImageTooLarge)?;
    build_unwind_tables(PeArch::Aarch64, code_rva, xdata_rva, &entries, &scopes, out, &mut xdata)?;
    let table_end = u32::try_from(xdata.len()).ok().and_then(|n| xdata_rva.checked_add(n))
        .ok_or(PeEmitError::ImageTooLarge)?;
    let code_end = u32::try_from(code.len()).ok().and_then(|n| code_rva.checked_add(n))
        .ok_or(PeEmitError::ImageTooLarge)?;
    if table_rva < code_end && code_rva < table_end
        || handler_rva.is_some_and(|at| (code_rva..code_end).contains(&at) || (table_rva..table_end).contains(&at))
    {
        return Err(PeEmitError::UnwindOverlap);
    }
    out.try_extend_from_slice(&xdata).map_err(PeEmitError::Alloc)?;
    Ok(count)
}

/// Windows consumes the personality RVA and passes the following words to it
/// as HandlerData. All addresses are image relative and all lengths are bytes.
/// Keep a cursor across fragments so even very large functions take linear time.
struct Arm64Handler<'a> {
    personality: u32,
    function: u32,
    unwind: blaze_code::unwind::Unwind<'a>,
    next: usize,
}

impl Arm64Handler<'_> {
    fn write_fragment(&mut self, start: u32, end: u32, out: &mut Vec<u32>) -> Result<(), PeEmitError>
    using alloc: Alloc<'_> {
        let rva = |offset| self.function.checked_add(offset).ok_or(PeEmitError::UnwindOutOfBounds);
        out.try_reserve(2).map_err(PeEmitError::Alloc)?;
        out.push(self.personality);
        let count = out.len();
        out.push(0);
        // Keep gaps distinct from explicit Continue rows. A fragment with no
        // rows still needs the handler to detect a panic outside a call site.
        while self.next < self.unwind.rows() {
            let row = self.unwind.row(self.next);
            if row.start >= end { break; }
            let first = row.start.max(start);
            let past = row.start + row.len; // validated by RecordView::unwind
            out.try_reserve(4).map_err(PeEmitError::Alloc)?;
            out.push(rva(first)?);
            out.push(past.min(end) - first);
            out.push(if row.landing == 0 { 0 } else { rva(row.landing)? });
            out.push(row.action.code());
            out[count] += 1;
            if past > end { break; }
            self.next += 1;
        }
        Ok(())
    }
}

/// One 64-bit ASLR base relocation (`IMAGE_REL_BASED_DIR64`) targeting an 8-byte VA slot.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PeBaseReloc {
    pub section: PeSectionKind,
    pub offset: u32,
}

/// Complete borrowed specification of a PE32+ executable or DLL to emit.
#[derive(Clone, Copy)]
pub struct PeSpec<'a> {
    pub arch: PeArch,
    pub kind: PeKind,
    pub subsystem: PeSubsystem,
    /// Preferred image base (`0` selects [`PeKind::default_image_base`]; must be 64 KiB aligned).
    pub image_base: u64,
    /// Byte offset of the entry point inside `.text` (`None` allowed for DLLs without DllMain).
    pub entry_offset: Option<u32>,
    /// Machine code bytes for `.text` (must be non-empty).
    pub text: &'a [u8],
    /// Read-only constant bytes for `.rdata`.
    pub rdata: &'a [u8],
    /// Initialized writable bytes for `.data`.
    pub data: &'a [u8],
    /// Trailing zero-initialized bytes appended virtually to `.data`.
    pub bss_size: u32,
    /// DLL import descriptors emitted into `.idata` (IAT + IDT + ILT + Hint/Name).
    pub imports: &'a [PeImportDll<'a>],
    /// Optional Export Directory Table emitted into `.edata` (for DLLs).
    pub exports: Option<PeExports<'a>>,
    /// Function unwind ranges emitted into `.pdata` + `.xdata`.
    pub unwind: &'a [PeUnwindEntry],
    /// 64-bit ASLR base relocation sites emitted into `.reloc` (`IMAGE_REL_BASED_DIR64`).
    pub relocs: &'a [PeBaseReloc],
}

/// Deterministic layout summary returned by [`emit_pe32plus`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PeEmitSummary {
    pub arch: PeArch,
    pub kind: PeKind,
    pub image_base: u64,
    pub size_of_headers: u32,
    pub size_of_image: u32,
    pub entry_rva: u32,
    pub text_rva: u32,
    pub rdata_rva: u32,
    pub idata_rva: u32,
    pub iat_rva: u32,
    pub iat_size: u32,
    pub edata_rva: u32,
    pub data_rva: u32,
    pub pdata_rva: u32,
    pub xdata_rva: u32,
    pub reloc_rva: u32,
    pub reloc_size: u32,
    pub checksum: u32,
    pub section_count: u16,
}

/// PE planning and allocation failures reported through [`ExportError::PeEmit`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PeEmitError {
    EmptyText,
    UnalignedImageBase,
    EntryOutOfBounds,
    MissingEntryForExecutable,
    EmptyImportDllName,
    ImportDllPath,
    EmptyImportList,
    EmptyImportSymbolName,
    InvalidAsciiString,
    ExportsOnNonDll,
    EmptyExportDllName,
    EmptyExportList,
    InvalidOrdinalBase,
    EmptyExportSymbolName,
    DuplicateExportName,
    ExportTargetOutOfBounds,
    UnwindOutOfBounds,
    UnwindMisaligned,
    UnwindOverlap,
    InvalidArm64Frame { symbol: blaze_code::record::Symbol },
    UnsupportedArm64LandingPad { symbol: blaze_code::record::Symbol },
    UnsupportedArm64PanicUnwind,
    RelocOutOfBounds,
    DuplicateReloc,
    ImageTooLarge,
    Integer { what: &'static str, cause: TryFromIntError },
    Alloc(blaze_own::AllocFailure),
}

/// Errors returned by [`verify_pe32plus`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PeVerifyError {
    Integer { what: &'static str, at: u32, cause: TryFromIntError },
    Bounds { what: &'static str, at: u32 },
    Align { what: &'static str, at: u32 },
    Field { what: &'static str, value: u64 },
    BadChecksum { expected: u32, actual: u32 },
    InvalidImport { what: &'static str, at: u32 },
    InvalidExport { what: &'static str, at: u32 },
    InvalidException { what: &'static str, at: u32 },
    InvalidReloc { what: &'static str, at: u32 },
}

impl core::fmt::Display for PeVerifyError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Integer { what, at, cause } => write!(f, "PE {what} at {at:#x}: {cause}"),
            Self::Field { what, value } => write!(f, "invalid PE {what} value {value:#x}"),
            Self::BadChecksum { expected, actual } => write!(f, "PE checksum {actual:#x}, expected {expected:#x}"),
            Self::Bounds { what, at } => write!(f, "PE {what} out of bounds at {at:#x}"),
            Self::Align { what, at } => write!(f, "misaligned PE {what} at {at:#x}"),
            Self::InvalidImport { what, at } | Self::InvalidExport { what, at }
            | Self::InvalidException { what, at } | Self::InvalidReloc { what, at } =>
                write!(f, "invalid PE {what} at {at:#x}"),
        }
    }
}

impl core::error::Error for PeVerifyError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        if let Self::Integer { cause, .. } = self { Some(cause) } else { None }
    }
}

/// Independently verified structural facts returned by [`verify_pe32plus`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct VerifiedPeFacts {
    pub arch: PeArch,
    pub is_dll: bool,
    pub subsystem: PeSubsystem,
    pub image_base: u64,
    pub entry_rva: u32,
    pub size_of_headers: u32,
    pub size_of_image: u32,
    pub timestamp: u32,
    pub dll_characteristics: u16,
    pub checksum: u32,
    pub section_count: u16,
    pub import_dll_count: u32,
    pub import_symbol_count: u32,
    pub has_delay_imports: bool,
    pub export_count: u32,
    pub unwind_count: u32,
    pub reloc_block_count: u32,
    pub reloc_dir64_count: u32,
}

/// Computes the deterministic IAT slot RVA for `(dll_index, sym_index)` given a [`PeEmitSummary`].
pub fn iat_slot_rva(
    summary: &PeEmitSummary,
    imports: &[PeImportDll<'_>],
    dll_index: usize,
    sym_index: usize,
) -> Option<u32> {
    if summary.iat_rva == 0 || sym_index >= imports.get(dll_index)?.symbols.len() {
        return None;
    }
    let mut slot_index: usize = 0;
    for dll in imports.get(..dll_index)? {
        slot_index = slot_index.checked_add(dll.symbols.len())?.checked_add(1)?;
    }
    slot_index = slot_index.checked_add(sym_index)?;
    let Ok(byte_off) = u32::try_from(slot_index.checked_mul(8)?) else { return None };
    if byte_off.checked_add(8)? > summary.iat_size {
        return None;
    }
    summary.iat_rva.checked_add(summary.iat_size)?;
    summary.iat_rva.checked_add(byte_off)
}

/// Computes the standard Windows PE checksum (16-bit end-around carry sum skipping the 4-byte
/// `CheckSum` field at `checksum_field_offset`, plus `file.len()`).
pub fn compute_pe_checksum(file: &[u8], checksum_field_offset: usize) -> Option<u32> {
    if checksum_field_offset & 1 != 0 || checksum_field_offset.checked_add(4)? > file.len() {
        return None;
    }
    finish_checksum(checksum_words(0, file, 0, checksum_field_offset), file.len())
}

fn checksum_words(mut sum: u64, file: &[u8], start: usize, checksum_field_offset: usize) -> u64 {
    let mut bytes = file.iter().copied().enumerate();
    while let Some((i, lo)) = bytes.next() {
        // An odd trailing byte is the low byte of a zero-padded word.
        let hi = bytes.next().map_or(0, |(_, byte)| byte);
        let word = if start + i == checksum_field_offset || start + i == checksum_field_offset + 2 {
            0
        } else {
            u16::from_le_bytes([lo, hi])
        };
        sum += u64::from(word);
        sum = (sum & 0xFFFF) + (sum >> 16);
    }
    sum
}

fn finish_checksum(sum: u64, len: usize) -> Option<u32> {
    let sum = (sum & 0xFFFF) + (sum >> 16);
    let Ok(len32) = u32::try_from(len) else { return None };
    let Ok(sum32) = u32::try_from(sum) else { return None };
    Some(sum32.wrapping_add(len32))
}

// ---- Deterministic PE32+ Emitter ----

#[derive(Clone, Copy)]
struct PlannedSection {
    name: [u8; 8],
    virtual_size: u32,
    virtual_address: u32,
    size_of_raw_data: u32,
    pointer_to_raw_data: u32,
    characteristics: u32,
}

fn write_data_directories(
    out: &mut Vec<u8>,
    export: (u32, u32),
    import: (u32, u32),
    exception: (u32, u32),
    reloc: (u32, u32),
    debug: (u32, u32),
    tls: (u32, u32),
    iat: (u32, u32),
) using alloc: Alloc<'_> {
    for index in 0..NUM_DATA_DIRECTORIES {
        let (rva, size) = match index {
            DIR_EXPORT => export,
            DIR_IMPORT => import,
            DIR_EXCEPTION => exception,
            DIR_BASERELOC => reloc,
            DIR_DEBUG => debug,
            DIR_TLS => tls,
            DIR_IAT => iat,
            _ => (0, 0),
        };
        bytes::u32(out, rva);
        bytes::u32(out, size);
    }
}

/// Emits a byte-deterministic PE32+ executable or DLL into `out`.
pub fn emit_pe32plus<'a>(
    spec: &PeSpec<'a>,
    out: &mut Vec<u8>,
) -> Result<PeEmitSummary, ExportError> using alloc: Alloc<'_> {
    let mut sink = PeVecImageSink { out, alloc };
    emit_pe32plus_into_sink(spec, &mut sink, &SequentialExportRunner).map_err(ExportError::PeEmit)?
}

struct PeVecImageSink<'a, 'b> {
    out: &'b mut Vec<u8>,
    alloc: Alloc<'a>,
}

impl ImageSink for PeVecImageSink<'_, '_> {
    type Error = PeEmitError;

    fn write_image<R>(
        &mut self,
        len: usize,
        write: impl FnOnce(&mut [u8]) -> Result<R, ExportError>,
    ) -> Result<Result<R, ExportError>, Self::Error> {
        with alloc = self.alloc {
            self.out.clear();
            self.out.try_reserve_exact(len).map_err(PeEmitError::Alloc)?;
        }
        match VecImageSink::new(self.out, self.alloc).write_image(len, write) {
            Ok(image) => Ok(image),
            Err(never) => match never {},
        }
    }
}

/// Emits a byte-deterministic PE32+ image directly into sink-owned storage.
pub fn emit_pe32plus_into_sink<R: ExportRunner, S: ImageSink<Error: Send>>(
    spec: &PeSpec<'_>,
    sink: &mut S,
    runner: &R,
) -> Result<Result<PeEmitSummary, ExportError>, S::Error> using alloc: Alloc<'_> {
    emit_pe32plus_to_output(spec, &mut ContiguousSink(sink), runner)
}

pub fn emit_pe32plus_into_slices<R: ExportRunner, S: SliceOutputSink>(
    spec: &PeSpec<'_>,
    sink: &mut S,
    runner: &R,
) -> Result<Result<PeEmitSummary, ExportError>, S::Error> using alloc: Alloc<'_> {
    emit_pe32plus_to_output(spec, &mut OffsetSink(sink), runner)
}

fn emit_pe32plus_to_output<R: ExportRunner, S: EmitSink>(
    spec: &PeSpec<'_>,
    sink: &mut S,
    runner: &R,
) -> Result<Result<PeEmitSummary, ExportError>, S::Error> using alloc: Alloc<'_> {
    match plan_and_emit_pe32plus(spec, sink, runner) {
        Ok(image) => image,
        Err(error) => Ok(Err(ExportError::PeEmit(error))),
    }
}

fn plan_and_emit_pe32plus<'a, R: ExportRunner, S: EmitSink>(
    spec: &PeSpec<'a>,
    sink: &mut S,
    runner: &R,
) -> Result<Result<Result<PeEmitSummary, ExportError>, S::Error>, PeEmitError> using alloc: Alloc<'_> {
    // 1. Validate inputs up front.
    if spec.text.is_empty() {
        return Err(PeEmitError::EmptyText);
    }
    let text_len = u32::try_from(spec.text.len())
        .map_err(|cause| PeEmitError::Integer { what: ".text size", cause })?;
    let rdata_len = u32::try_from(spec.rdata.len())
        .map_err(|cause| PeEmitError::Integer { what: ".rdata size", cause })?;
    let data_len = u32::try_from(spec.data.len())
        .map_err(|cause| PeEmitError::Integer { what: ".data size", cause })?;

    let image_base = if spec.image_base == 0 {
        spec.kind.default_image_base()
    } else {
        if (spec.image_base & (IMAGE_BASE_ALIGNMENT - 1)) != 0 {
            return Err(PeEmitError::UnalignedImageBase);
        }
        spec.image_base
    };

    if spec.kind == PeKind::Executable && spec.entry_offset.is_none() {
        return Err(PeEmitError::MissingEntryForExecutable);
    }
    if let Some(entry_off) = spec.entry_offset {
        if !spec.arch.valid_entry(entry_off, text_len) {
            return Err(PeEmitError::EntryOutOfBounds);
        }
    }

    for dll in spec.imports {
        validate_import_dll_name(dll.dll_name)?;
        if dll.symbols.is_empty() {
            return Err(PeEmitError::EmptyImportList);
        }
        for sym in dll.symbols {
            if let PeImportSymbol::ByName { name, .. } = *sym {
                validate_ascii_cstr(name, PeEmitError::EmptyImportSymbolName)?;
            }
        }
    }

    if let Some(exports) = spec.exports {
        if spec.kind != PeKind::Dll {
            return Err(PeEmitError::ExportsOnNonDll);
        }
        validate_ascii_cstr(exports.dll_name, PeEmitError::EmptyExportDllName)?;
        if exports.ordinal_base == 0 {
            return Err(PeEmitError::InvalidOrdinalBase);
        }
        if exports.symbols.is_empty() {
            return Err(PeEmitError::EmptyExportList);
        }
        for sym in exports.symbols {
            validate_ascii_cstr(sym.name, PeEmitError::EmptyExportSymbolName)?;
            let sec_len = match sym.section {
                PeSectionKind::Text => text_len,
                PeSectionKind::Rdata => rdata_len,
                PeSectionKind::Data => data_len
                    .checked_add(spec.bss_size)
                    .ok_or(PeEmitError::ImageTooLarge)?,
            };
            if sym.offset >= sec_len {
                return Err(PeEmitError::ExportTargetOutOfBounds);
            }
        }
    }

    // Sort unwind entries deterministically by `begin_offset` and validate.
    let mut sorted_unwind = LinearGuard::new(Vec::<PlannedUnwind>::new(), move |v| v.drop_with(alloc));
    sorted_unwind
        .try_reserve(spec.unwind.len())
        .map_err(PeEmitError::Alloc)?;
    for &u in spec.unwind {
        if u.begin_offset >= u.end_offset || u.end_offset > text_len {
            return Err(PeEmitError::UnwindOutOfBounds);
        }
        if spec.arch == PeArch::X86_64 && u32::from(u.prolog_size) > u.end_offset - u.begin_offset {
            return Err(PeEmitError::UnwindOutOfBounds);
        }
        if spec.arch == PeArch::Aarch64 && (((u.begin_offset & 3) != 0) || ((u.end_offset & 3) != 0)) {
            return Err(PeEmitError::UnwindMisaligned);
        }
        Arm64Unwind::plan_leaf(spec.arch, u, &mut sorted_unwind)?;
    }
    sorted_unwind.sort_unstable_by_key(|row| row.range.begin_offset);
    for (prev, next) in sorted_unwind.iter().zip(sorted_unwind.iter().skip(1)) {
        if next.range.begin_offset < prev.range.end_offset {
            return Err(PeEmitError::UnwindOverlap);
        }
    }

    // Validate base relocation targets within their raw initialized sections.
    for &r in spec.relocs {
        let sec_raw_len = match r.section {
            PeSectionKind::Text => text_len,
            PeSectionKind::Rdata => rdata_len,
            PeSectionKind::Data => data_len,
        };
        let end = r.offset.checked_add(8).ok_or(PeEmitError::RelocOutOfBounds)?;
        if end > sec_raw_len {
            return Err(PeEmitError::RelocOutOfBounds);
        }
    }

    // Sort exports deterministically by ASCII name (required by PE Export Name Pointer Table).
    let mut sorted_exports = LinearGuard::new(Vec::<PeExportSymbol<'a>>::new(), move |v| v.drop_with(alloc));
    if let Some(exports) = spec.exports {
        sorted_exports
            .try_reserve(exports.symbols.len())
            .map_err(PeEmitError::Alloc)?;
        for &sym in exports.symbols {
            sorted_exports.push(sym);
        }
        sorted_exports.sort_unstable_by_key(|symbol| symbol.name.as_bytes());
        for (prev, next) in sorted_exports.iter().zip(sorted_exports.iter().skip(1)) {
            if next.name == prev.name {
                return Err(PeEmitError::DuplicateExportName);
            }
        }
    }

    // 2. Determine which sections exist and header sizing.
    let has_rdata = !spec.rdata.is_empty();
    let has_idata = !spec.imports.is_empty();
    let has_edata = spec.exports.is_some();
    let has_data = !spec.data.is_empty() || spec.bss_size > 0;
    let has_unwind = !sorted_unwind.is_empty();
    let has_reloc = !spec.relocs.is_empty();

    let mut sec_count_usize: usize = 1; // .text
    if has_rdata {
        sec_count_usize += 1;
    }
    if has_idata {
        sec_count_usize += 1;
    }
    if has_edata {
        sec_count_usize += 1;
    }
    if has_data {
        sec_count_usize += 1;
    }
    if has_unwind {
        sec_count_usize += 2; // .pdata + .xdata
    }
    if has_reloc {
        sec_count_usize += 1;
    }
    let section_count = u16::try_from(sec_count_usize)
        .map_err(|cause| PeEmitError::Integer { what: "section count", cause })?;

    let raw_headers_end = DOS_HEADER_AND_STUB_LEN
        + PE_SIG_LEN
        + COFF_HEADER_LEN
        + OPTIONAL_HEADER_LEN
        + sec_count_usize * SECTION_HEADER_LEN;
    let raw_headers_end_u32 = u32::try_from(raw_headers_end)
        .map_err(|cause| PeEmitError::Integer { what: "header size", cause })?;
    let size_of_headers = align_up_u32(raw_headers_end_u32, FILE_ALIGNMENT)?;

    // 3. Assign virtual addresses and build section payloads whose contents depend on RVAs.
    let mut next_rva = align_up_u32(size_of_headers, SECTION_ALIGNMENT)?;
    let mut next_file = size_of_headers;

    let mut sections: [PlannedSection; 8] = [PlannedSection {
        name: [0u8; 8],
        virtual_size: 0,
        virtual_address: 0,
        size_of_raw_data: 0,
        pointer_to_raw_data: 0,
        characteristics: 0,
    }; 8];
    let mut sec_cursor: usize = 0;

    // .text
    let text_rva = next_rva;
    let text_raw_size = align_up_u32(text_len, FILE_ALIGNMENT)?;
    *sections.get_mut(sec_cursor).ok_or(PeEmitError::ImageTooLarge)? = PlannedSection {
        name: *b".text\0\0\0",
        virtual_size: text_len,
        virtual_address: text_rva,
        size_of_raw_data: text_raw_size,
        pointer_to_raw_data: next_file,
        characteristics: IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_EXECUTE | IMAGE_SCN_MEM_READ,
    };
    sec_cursor += 1;
    next_rva = next_rva
        .checked_add(align_up_u32(text_len, SECTION_ALIGNMENT)?)
        .ok_or(PeEmitError::ImageTooLarge)?;
    next_file = next_file
        .checked_add(text_raw_size)
        .ok_or(PeEmitError::ImageTooLarge)?;

    // .rdata
    let rdata_rva = if has_rdata {
        let rva = next_rva;
        let raw_size = align_up_u32(rdata_len, FILE_ALIGNMENT)?;
        *sections.get_mut(sec_cursor).ok_or(PeEmitError::ImageTooLarge)? = PlannedSection {
            name: *b".rdata\0\0",
            virtual_size: rdata_len,
            virtual_address: rva,
            size_of_raw_data: raw_size,
            pointer_to_raw_data: next_file,
            characteristics: IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ,
        };
        sec_cursor += 1;
        next_rva = next_rva
            .checked_add(align_up_u32(rdata_len, SECTION_ALIGNMENT)?)
            .ok_or(PeEmitError::ImageTooLarge)?;
        next_file = next_file
            .checked_add(raw_size)
            .ok_or(PeEmitError::ImageTooLarge)?;
        rva
    } else {
        0
    };

    // .idata (IAT + IDT + ILT + Hint/Name + DLL names)
    let mut idata_bytes = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
    let mut idata_rva: u32 = 0;
    let mut iat_rva: u32 = 0;
    let mut iat_size: u32 = 0;
    let mut idt_rva: u32 = 0;
    let mut idt_size: u32 = 0;
    if has_idata {
        idata_rva = next_rva;
        let built = build_idata(idata_rva, spec.imports, &mut idata_bytes)?;
        iat_rva = built.iat_rva;
        iat_size = built.iat_size;
        idt_rva = built.idt_rva;
        idt_size = built.idt_size;
        let vsize = u32::try_from(idata_bytes.len())
            .map_err(|cause| PeEmitError::Integer { what: ".idata size", cause })?;
        let raw_size = align_up_u32(vsize, FILE_ALIGNMENT)?;
        *sections.get_mut(sec_cursor).ok_or(PeEmitError::ImageTooLarge)? = PlannedSection {
            name: *b".idata\0\0",
            virtual_size: vsize,
            virtual_address: idata_rva,
            size_of_raw_data: raw_size,
            pointer_to_raw_data: next_file,
            characteristics: IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ | IMAGE_SCN_MEM_WRITE,
        };
        sec_cursor += 1;
        next_rva = next_rva
            .checked_add(align_up_u32(vsize, SECTION_ALIGNMENT)?)
            .ok_or(PeEmitError::ImageTooLarge)?;
        next_file = next_file
            .checked_add(raw_size)
            .ok_or(PeEmitError::ImageTooLarge)?;
    }

    // Reserve `.edata` RVA and `.data` RVA (exports may reference `.data`, so compute `.data` RVA first or place `.data` before `.edata`!).
    // Placing `.data` right after `.idata` ensures `.edata` knows `.text`, `.rdata`, and `.data` RVAs immediately!
    let data_rva = if has_data {
        let rva = next_rva;
        let vsize = data_len
            .checked_add(spec.bss_size)
            .ok_or(PeEmitError::ImageTooLarge)?;
        let raw_size = if data_len > 0 {
            align_up_u32(data_len, FILE_ALIGNMENT)?
        } else {
            0
        };
        let raw_ptr = if raw_size > 0 { next_file } else { 0 };
        *sections.get_mut(sec_cursor).ok_or(PeEmitError::ImageTooLarge)? = PlannedSection {
            name: *b".data\0\0\0",
            virtual_size: vsize,
            virtual_address: rva,
            size_of_raw_data: raw_size,
            pointer_to_raw_data: raw_ptr,
            characteristics: IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ | IMAGE_SCN_MEM_WRITE,
        };
        sec_cursor += 1;
        next_rva = next_rva
            .checked_add(align_up_u32(vsize, SECTION_ALIGNMENT)?)
            .ok_or(PeEmitError::ImageTooLarge)?;
        next_file = next_file
            .checked_add(raw_size)
            .ok_or(PeEmitError::ImageTooLarge)?;
        rva
    } else {
        0
    };

    // .edata (Export Directory Table for DLLs)
    let mut edata_bytes = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
    let mut edata_rva: u32 = 0;
    let mut edata_size: u32 = 0;
    if let Some(exports) = spec.exports {
        edata_rva = next_rva;
        build_edata(
            edata_rva,
            exports.dll_name,
            exports.ordinal_base,
            &sorted_exports,
            text_rva,
            rdata_rva,
            data_rva,
            &mut edata_bytes,
        )?;
        edata_size = u32::try_from(edata_bytes.len())
            .map_err(|cause| PeEmitError::Integer { what: ".edata size", cause })?;
        let raw_size = align_up_u32(edata_size, FILE_ALIGNMENT)?;
        *sections.get_mut(sec_cursor).ok_or(PeEmitError::ImageTooLarge)? = PlannedSection {
            name: *b".edata\0\0",
            virtual_size: edata_size,
            virtual_address: edata_rva,
            size_of_raw_data: raw_size,
            pointer_to_raw_data: next_file,
            characteristics: IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ,
        };
        sec_cursor += 1;
        next_rva = next_rva
            .checked_add(align_up_u32(edata_size, SECTION_ALIGNMENT)?)
            .ok_or(PeEmitError::ImageTooLarge)?;
        next_file = next_file
            .checked_add(raw_size)
            .ok_or(PeEmitError::ImageTooLarge)?;
    }

    // .pdata and .xdata (Unwind tables)
    let mut pdata_bytes = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
    let mut xdata_bytes = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
    let mut pdata_rva: u32 = 0;
    let mut pdata_size: u32 = 0;
    let mut xdata_rva: u32 = 0;
    if has_unwind {
        pdata_rva = next_rva;
        let pdata_entry_len: usize = match spec.arch {
            PeArch::X86_64 => 12,
            PeArch::Aarch64 => 8,
        };
        let pdata_len_usize = sorted_unwind
            .len()
            .checked_mul(pdata_entry_len)
            .ok_or(PeEmitError::ImageTooLarge)?;
        pdata_size = u32::try_from(pdata_len_usize)
            .map_err(|cause| PeEmitError::Integer { what: ".pdata size", cause })?;
        let pdata_raw_size = align_up_u32(pdata_size, FILE_ALIGNMENT)?;
        let pdata_file_ptr = next_file;

        next_rva = next_rva
            .checked_add(align_up_u32(pdata_size, SECTION_ALIGNMENT)?)
            .ok_or(PeEmitError::ImageTooLarge)?;
        next_file = next_file
            .checked_add(pdata_raw_size)
            .ok_or(PeEmitError::ImageTooLarge)?;

        xdata_rva = next_rva;
        build_unwind_tables(
            spec.arch,
            text_rva,
            xdata_rva,
            &sorted_unwind,
            &[],
            &mut pdata_bytes,
            &mut xdata_bytes,
        )?;
        let xdata_size = u32::try_from(xdata_bytes.len())
            .map_err(|cause| PeEmitError::Integer { what: ".xdata size", cause })?;
        let xdata_raw_size = align_up_u32(xdata_size, FILE_ALIGNMENT)?;
        let xdata_file_ptr = next_file;

        *sections.get_mut(sec_cursor).ok_or(PeEmitError::ImageTooLarge)? = PlannedSection {
            name: *b".pdata\0\0",
            virtual_size: pdata_size,
            virtual_address: pdata_rva,
            size_of_raw_data: pdata_raw_size,
            pointer_to_raw_data: pdata_file_ptr,
            characteristics: IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ,
        };
        sec_cursor += 1;
        *sections.get_mut(sec_cursor).ok_or(PeEmitError::ImageTooLarge)? = PlannedSection {
            name: *b".xdata\0\0",
            virtual_size: xdata_size,
            virtual_address: xdata_rva,
            size_of_raw_data: xdata_raw_size,
            pointer_to_raw_data: xdata_file_ptr,
            characteristics: IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ,
        };
        sec_cursor += 1;

        next_rva = next_rva
            .checked_add(align_up_u32(xdata_size, SECTION_ALIGNMENT)?)
            .ok_or(PeEmitError::ImageTooLarge)?;
        next_file = next_file
            .checked_add(xdata_raw_size)
            .ok_or(PeEmitError::ImageTooLarge)?;
    }

    // .reloc (Base Relocation Table — `IMAGE_REL_BASED_DIR64`)
    let mut reloc_bytes = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
    let mut reloc_rva: u32 = 0;
    let mut reloc_size: u32 = 0;
    if has_reloc {
        reloc_rva = next_rva;
        build_base_relocs(
            spec.relocs,
            text_rva,
            rdata_rva,
            data_rva,
            &mut reloc_bytes,
        )?;
        reloc_size = u32::try_from(reloc_bytes.len())
            .map_err(|cause| PeEmitError::Integer { what: ".reloc size", cause })?;
        let reloc_raw_size = align_up_u32(reloc_size, FILE_ALIGNMENT)?;
        *sections.get_mut(sec_cursor).ok_or(PeEmitError::ImageTooLarge)? = PlannedSection {
            name: *b".reloc\0\0",
            virtual_size: reloc_size,
            virtual_address: reloc_rva,
            size_of_raw_data: reloc_raw_size,
            pointer_to_raw_data: next_file,
            characteristics: IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ | IMAGE_SCN_MEM_DISCARDABLE,
        };
        sec_cursor += 1;
        next_rva = next_rva
            .checked_add(align_up_u32(reloc_size, SECTION_ALIGNMENT)?)
            .ok_or(PeEmitError::ImageTooLarge)?;
        next_file = next_file
            .checked_add(reloc_raw_size)
            .ok_or(PeEmitError::ImageTooLarge)?;
    }

    let size_of_image = checked_image_size(next_rva)?;
    image_base.checked_add(u64::from(size_of_image)).ok_or(PeEmitError::ImageTooLarge)?;
    let entry_rva = match spec.entry_offset {
        Some(off) => text_rva.checked_add(off).ok_or(PeEmitError::ImageTooLarge)?,
        None => 0,
    };

    // Aggregate sizes for Optional Header.
    let mut size_of_init_data: u32 = 0;
    let sections = sections.get(..sec_cursor).ok_or(PeEmitError::ImageTooLarge)?;
    for sec in sections.iter().skip(1) {
        size_of_init_data = size_of_init_data.checked_add(sec.size_of_raw_data)
            .ok_or(PeEmitError::ImageTooLarge)?;
    }

    // 4. Build the fixed headers and measure the final sink image.
    let total_file_usize = usize::try_from(next_file)
        .map_err(|cause| PeEmitError::Integer { what: "file size", cause })?;
    let mut header = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
    header.try_reserve_exact(raw_headers_end).map_err(PeEmitError::Alloc)?;
    let out = &mut *header;

    // DOS Header + Stub (0x00..0x80)
    out.extend_from_slice(&DOS_STUB);

    // PE\0\0 Signature (0x80..0x84)
    bytes::u32(out, PE_SIGNATURE);

    // COFF File Header (0x84..0x98)
    let mut file_chars = IMAGE_FILE_EXECUTABLE_IMAGE | IMAGE_FILE_LARGE_ADDRESS_AWARE;
    if spec.kind == PeKind::Dll {
        file_chars |= IMAGE_FILE_DLL;
    }
    bytes::u16(out, spec.arch.machine());
    bytes::u16(out, section_count);
    bytes::u32(out, 0); // Deterministic TimeDateStamp = 0
    bytes::u32(out, 0); // PointerToSymbolTable
    bytes::u32(out, 0); // NumberOfSymbols
    bytes::u16(out, u16::try_from(OPTIONAL_HEADER_LEN)
        .map_err(|cause| PeEmitError::Integer { what: "optional header size", cause })?);
    bytes::u16(out, file_chars);

    // PE32+ Optional Header (0x98..0x188)
    let opt_start = out.len();
    bytes::u16(out, PE32_PLUS_MAGIC);
    bytes::u8(out, 14); // MajorLinkerVersion
    bytes::u8(out, 0); // MinorLinkerVersion
    bytes::u32(out, text_raw_size); // SizeOfCode
    bytes::u32(out, size_of_init_data); // SizeOfInitializedData
    bytes::u32(out, spec.bss_size); // SizeOfUninitializedData
    bytes::u32(out, entry_rva); // AddressOfEntryPoint
    bytes::u32(out, text_rva); // BaseOfCode
    bytes::u64(out, image_base); // ImageBase
    bytes::u32(out, SECTION_ALIGNMENT); // SectionAlignment
    bytes::u32(out, FILE_ALIGNMENT); // FileAlignment
    bytes::u16(out, 6); // MajorOperatingSystemVersion
    bytes::u16(out, 0); // MinorOperatingSystemVersion
    bytes::u16(out, 0); // MajorImageVersion
    bytes::u16(out, 0); // MinorImageVersion
    bytes::u16(out, 6); // MajorSubsystemVersion
    bytes::u16(out, 0); // MinorSubsystemVersion
    bytes::u32(out, 0); // Win32VersionValue
    bytes::u32(out, size_of_image); // SizeOfImage
    bytes::u32(out, size_of_headers); // SizeOfHeaders
    let checksum_offset = out.len();
    bytes::u32(out, 0); // CheckSum (patched after full emission)
    bytes::u16(out, spec.subsystem.to_u16()); // Subsystem
    bytes::u16(out, DEFAULT_DLL_CHARACTERISTICS); // DllCharacteristics
    bytes::u64(out, spec.kind.stack_reserve(spec.arch));
    bytes::u64(out, 0x1000); // SizeOfStackCommit (4 KiB)
    bytes::u64(out, 0x0010_0000); // SizeOfHeapReserve (1 MiB)
    bytes::u64(out, 0x1000); // SizeOfHeapCommit (4 KiB)
    bytes::u32(out, 0); // LoaderFlags
    bytes::u32(out, NUM_DATA_DIRECTORIES_U32);

    // 16 Data Directory entries (8 bytes each).
    write_data_directories(
        out,
        (edata_rva, edata_size),
        (idt_rva, idt_size),
        (pdata_rva, pdata_size),
        (reloc_rva, reloc_size),
        (0, 0),
        (0, 0),
        (iat_rva, iat_size),
    );
    // Sanity invariant: opt header is exactly 240 bytes and checksum is at opt_start + 64.
    if out.len() - opt_start != OPTIONAL_HEADER_LEN || checksum_offset - opt_start != CHECKSUM_OPT_OFFSET {
        return Err(PeEmitError::ImageTooLarge);
    }

    // Section Headers (40 bytes each).
    for sec in sections {
        out.extend_from_slice(&sec.name);
        bytes::u32(out, sec.virtual_size);
        bytes::u32(out, sec.virtual_address);
        bytes::u32(out, sec.size_of_raw_data);
        bytes::u32(out, sec.pointer_to_raw_data);
        bytes::u32(out, 0); // PointerToRelocations
        bytes::u32(out, 0); // PointerToLinenumbers
        bytes::u16(out, 0); // NumberOfRelocations
        bytes::u16(out, 0); // NumberOfLinenumbers
        bytes::u32(out, sec.characteristics);
    }
    let headers_len = usize::try_from(size_of_headers)
        .map_err(|cause| PeEmitError::Integer { what: "aligned header size", cause })?;
    if header.len() > headers_len {
        return Err(PeEmitError::ImageTooLarge);
    }

    let payloads = [
        Some(spec.text),
        has_rdata.then_some(spec.rdata),
        has_idata.then_some(idata_bytes.as_slice()),
        has_data.then_some(spec.data),
        has_edata.then_some(edata_bytes.as_slice()),
        has_unwind.then_some(pdata_bytes.as_slice()),
        has_unwind.then_some(xdata_bytes.as_slice()),
        has_reloc.then_some(reloc_bytes.as_slice()),
    ];
    let mut regions: [(usize, &[u8]); 8] = [(0, &[]); 8];
    for (region, (section, payload)) in regions.iter_mut().zip(
        sections.iter().zip(payloads.into_iter().flatten())
    ) {
        let at = usize::try_from(section.pointer_to_raw_data)
            .map_err(|cause| PeEmitError::Integer { what: "section file offset", cause })?;
        let cap = usize::try_from(section.size_of_raw_data)
            .map_err(|cause| PeEmitError::Integer { what: "section raw size", cause })?;
        let end = at.checked_add(payload.len()).ok_or(PeEmitError::ImageTooLarge)?;
        if payload.len() > cap || end > total_file_usize {
            return Err(PeEmitError::ImageTooLarge);
        }
        *region = (at, payload);
    }

    Ok(sink.emit(total_file_usize, |out| {
        out.copy(0, &header, runner)?;
        for (at, payload) in regions {
            out.copy(usize_to_u64(at), payload, runner)?;
        }

        let mut sum = 0;
        let mut scratch = [0u8; 16 << 10];
        for start in (0..total_file_usize).step_by(scratch.len()) {
            let count = scratch.len().min(total_file_usize - start);
            let block = scratch.get_mut(..count)
                .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
            out.read(usize_to_u64(start), block)?;
            sum = checksum_words(sum, block, start, checksum_offset);
        }
        let checksum = finish_checksum(sum, total_file_usize).ok_or(ExportError::TooLarge {
            what: "PE32+ checksum", len: u64::from(next_file),
        })?;
        out.copy(usize_to_u64(checksum_offset), &checksum.to_le_bytes(), runner)?;

        Ok::<_, EmitError<S::Error>>(PeEmitSummary {
            arch: spec.arch,
            kind: spec.kind,
            image_base,
            size_of_headers,
            size_of_image,
            entry_rva,
            text_rva,
            rdata_rva,
            idata_rva,
            iat_rva,
            iat_size,
            edata_rva,
            data_rva,
            pdata_rva,
            xdata_rva,
            reloc_rva,
            reloc_size,
            checksum,
            section_count,
        })
    }))
}

struct BuiltIdata {
    iat_rva: u32,
    iat_size: u32,
    idt_rva: u32,
    idt_size: u32,
}

fn build_idata(
    idata_rva: u32,
    imports: &[PeImportDll<'_>],
    out: &mut Vec<u8>,
) -> Result<BuiltIdata, PeEmitError> using alloc: Alloc<'_> {
    // Count total IAT/ILT 64-bit slots (sum of (symbols.len() + 1) across all DLLs).
    let mut total_slots: usize = 0;
    for dll in imports {
        total_slots = total_slots
            .checked_add(dll.symbols.len())
            .and_then(|v| v.checked_add(1))
            .ok_or(PeEmitError::ImageTooLarge)?;
    }
    let iat_bytes = total_slots
        .checked_mul(8)
        .ok_or(PeEmitError::ImageTooLarge)?;
    let idt_bytes = imports
        .len()
        .checked_add(1)
        .and_then(|v| v.checked_mul(IMPORT_DESCRIPTOR_LEN))
        .ok_or(PeEmitError::ImageTooLarge)?;

    let iat_off: usize = 0;
    let idt_off: usize = iat_bytes;
    let ilt_off: usize = align_up_usize(idt_off.checked_add(idt_bytes).ok_or(PeEmitError::ImageTooLarge)?, 8)?;
    let strings_start: usize = ilt_off.checked_add(iat_bytes).ok_or(PeEmitError::ImageTooLarge)?;
    // Multiple descriptors can borrow the same symbol slice. Check the expanded
    // tables fit the RVA space before reserving any per-slot storage.
    let tables_size = u32::try_from(strings_start)
        .map_err(|cause| PeEmitError::Integer { what: "import tables size", cause })?;
    idata_rva.checked_add(tables_size).ok_or(PeEmitError::ImageTooLarge)?;

    // Repeated references can expand to many copies of a single name. Measure
    // the entire string area before allocating, including hints and padding.
    let mut tail_len = 0usize;
    for dll in imports {
        for sym in dll.symbols {
            if let PeImportSymbol::ByName { name, .. } = *sym {
                let entry = name.len().checked_add(3).ok_or(PeEmitError::ImageTooLarge)?;
                tail_len = tail_len.checked_add(align_up_usize(entry, 2)?)
                    .ok_or(PeEmitError::ImageTooLarge)?;
            }
        }
        tail_len = tail_len.checked_add(dll.dll_name.len())
            .and_then(|v| v.checked_add(1)).ok_or(PeEmitError::ImageTooLarge)?;
    }
    let total_len = strings_start.checked_add(tail_len).ok_or(PeEmitError::ImageTooLarge)?;
    let total_size = u32::try_from(total_len)
        .map_err(|cause| PeEmitError::Integer { what: "import section size", cause })?;
    idata_rva.checked_add(total_size).ok_or(PeEmitError::ImageTooLarge)?;

    // Pre-build Hint/Name table and DLL name strings to know exact RVAs.
    let mut tail = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
    tail.try_reserve_exact(tail_len).map_err(PeEmitError::Alloc)?;
    let mut slot_values = LinearGuard::new(Vec::<u64>::new(), move |v| v.drop_with(alloc));
    slot_values
        .try_reserve(total_slots)
        .map_err(PeEmitError::Alloc)?;
    let mut dll_name_rvas = LinearGuard::new(Vec::<u32>::new(), move |v| v.drop_with(alloc));
    dll_name_rvas
        .try_reserve(imports.len())
        .map_err(PeEmitError::Alloc)?;

    for dll in imports {
        for sym in dll.symbols {
            match *sym {
                PeImportSymbol::ByOrdinal { ordinal } => {
                    slot_values.push(ORDINAL_IMPORT_FLAG_64 | u64::from(ordinal));
                }
                PeImportSymbol::ByName { hint, name } => {
                    // Hint/Name entries must be 2-byte aligned.
                    if (tail.len() & 1) != 0 {
                        tail.push(0);
                    }
                    let hn_off = strings_start
                        .checked_add(tail.len())
                        .ok_or(PeEmitError::ImageTooLarge)?;
                    let hn_off_u32 = u32::try_from(hn_off)
                        .map_err(|cause| PeEmitError::Integer { what: "hint/name offset", cause })?;
                    let hn_rva = idata_rva
                        .checked_add(hn_off_u32)
                        .ok_or(PeEmitError::ImageTooLarge)?;
                    slot_values.push(u64::from(hn_rva));
                    bytes::u16(&mut tail, hint);
                    tail.extend_from_slice(name.as_bytes());
                    tail.push(0);
                    if (tail.len() & 1) != 0 {
                        tail.push(0);
                    }
                }
            }
        }
        slot_values.push(0); // Null terminator for this DLL's IAT/ILT
    }

    for dll in imports {
        let name_off = strings_start
            .checked_add(tail.len())
            .ok_or(PeEmitError::ImageTooLarge)?;
        let name_off_u32 = u32::try_from(name_off)
            .map_err(|cause| PeEmitError::Integer { what: "DLL name offset", cause })?;
        let name_rva = idata_rva
            .checked_add(name_off_u32)
            .ok_or(PeEmitError::ImageTooLarge)?;
        dll_name_rvas.push(name_rva);
        tail.extend_from_slice(dll.dll_name.as_bytes());
        tail.push(0);
    }

    out.try_reserve_exact(total_len).map_err(PeEmitError::Alloc)?;

    // 1. IAT
    for &val in slot_values.iter() {
        bytes::u64(out, val);
    }

    // 2. IDT (one 20-byte descriptor per DLL + 20-byte null terminator)
    let mut cur_slot: usize = 0;
    for (dll, &name_rva) in imports.iter().zip(dll_name_rvas.iter()) {
        let slot_byte_off = cur_slot
            .checked_mul(8)
            .ok_or(PeEmitError::ImageTooLarge)?;
        let dll_ilt_off = u32::try_from(
            ilt_off
                .checked_add(slot_byte_off)
                .ok_or(PeEmitError::ImageTooLarge)?,
        )
        .map_err(|cause| PeEmitError::Integer { what: "import lookup table offset", cause })?;
        let dll_iat_off = u32::try_from(
            iat_off
                .checked_add(slot_byte_off)
                .ok_or(PeEmitError::ImageTooLarge)?,
        )
        .map_err(|cause| PeEmitError::Integer { what: "import address table offset", cause })?;
        let original_first_thunk = idata_rva
            .checked_add(dll_ilt_off)
            .ok_or(PeEmitError::ImageTooLarge)?;
        let first_thunk = idata_rva
            .checked_add(dll_iat_off)
            .ok_or(PeEmitError::ImageTooLarge)?;

        bytes::u32(out, original_first_thunk);
        bytes::u32(out, 0); // TimeDateStamp
        bytes::u32(out, 0); // ForwarderChain
        bytes::u32(out, name_rva);
        bytes::u32(out, first_thunk);

        cur_slot += dll.symbols.len() + 1;
    }
    // Null terminator descriptor
    for _ in 0..5 {
        bytes::u32(out, 0);
    }

    // Pad between IDT and ILT to 8-byte alignment
    while out.len() < ilt_off {
        out.push(0);
    }

    // 3. ILT (exact mirror of IAT)
    for &val in slot_values.iter() {
        bytes::u64(out, val);
    }

    // 4. Hint/Name + DLL Name strings
    out.extend_from_slice(&tail);

    let iat_size = u32::try_from(iat_bytes)
        .map_err(|cause| PeEmitError::Integer { what: "import address table size", cause })?;
    let idt_off_u32 = u32::try_from(idt_off)
        .map_err(|cause| PeEmitError::Integer { what: "import descriptor table offset", cause })?;
    let idt_size = u32::try_from(idt_bytes)
        .map_err(|cause| PeEmitError::Integer { what: "import descriptor table size", cause })?;
    let idt_rva = idata_rva
        .checked_add(idt_off_u32)
        .ok_or(PeEmitError::ImageTooLarge)?;

    Ok(BuiltIdata {
        iat_rva: idata_rva,
        iat_size,
        idt_rva,
        idt_size,
    })
}

fn build_edata(
    edata_rva: u32,
    dll_name: &str,
    ordinal_base: u32,
    sorted_exports: &[PeExportSymbol<'_>],
    text_rva: u32,
    rdata_rva: u32,
    data_rva: u32,
    out: &mut Vec<u8>,
) -> Result<(), PeEmitError> using alloc: Alloc<'_> {
    let count = sorted_exports.len();
    let ordinal_count = u16::try_from(count)
        .map_err(|cause| PeEmitError::Integer { what: "export ordinal count", cause })?;
    let count_u32 = u32::from(ordinal_count);
    if count_u32 != 0 && ordinal_base.checked_add(count_u32 - 1).is_none() {
        return Err(PeEmitError::InvalidOrdinalBase);
    }

    let eat_off: usize = EXPORT_DIRECTORY_LEN;
    let eat_bytes = count.checked_mul(4).ok_or(PeEmitError::ImageTooLarge)?;
    let name_ptrs_off = eat_off.checked_add(eat_bytes).ok_or(PeEmitError::ImageTooLarge)?;
    let name_ptrs_bytes = eat_bytes;
    let ordinals_off = name_ptrs_off
        .checked_add(name_ptrs_bytes)
        .ok_or(PeEmitError::ImageTooLarge)?;
    let ordinals_bytes = count.checked_mul(2).ok_or(PeEmitError::ImageTooLarge)?;
    let strings_off = ordinals_off
        .checked_add(ordinals_bytes)
        .ok_or(PeEmitError::ImageTooLarge)?;

    let dll_name_rva = edata_rva
        .checked_add(u32::try_from(strings_off)
            .map_err(|cause| PeEmitError::Integer { what: "export strings offset", cause })?)
        .ok_or(PeEmitError::ImageTooLarge)?;
    let eat_rva = edata_rva
        .checked_add(u32::try_from(eat_off)
            .map_err(|cause| PeEmitError::Integer { what: "export address table offset", cause })?)
        .ok_or(PeEmitError::ImageTooLarge)?;
    let name_ptrs_rva = edata_rva
        .checked_add(u32::try_from(name_ptrs_off)
            .map_err(|cause| PeEmitError::Integer { what: "export name table offset", cause })?)
        .ok_or(PeEmitError::ImageTooLarge)?;
    let ordinals_rva = edata_rva
        .checked_add(u32::try_from(ordinals_off)
            .map_err(|cause| PeEmitError::Integer { what: "export ordinal table offset", cause })?)
        .ok_or(PeEmitError::ImageTooLarge)?;

    out.try_reserve_exact(strings_off).map_err(PeEmitError::Alloc)?;

    // IMAGE_EXPORT_DIRECTORY (40 bytes)
    bytes::u32(out, 0); // Characteristics
    bytes::u32(out, 0); // TimeDateStamp (deterministic)
    bytes::u16(out, 0); // MajorVersion
    bytes::u16(out, 0); // MinorVersion
    bytes::u32(out, dll_name_rva); // Name
    bytes::u32(out, ordinal_base); // Base
    bytes::u32(out, count_u32); // NumberOfFunctions
    bytes::u32(out, count_u32); // NumberOfNames
    bytes::u32(out, eat_rva); // AddressOfFunctions
    bytes::u32(out, name_ptrs_rva); // AddressOfNames
    bytes::u32(out, ordinals_rva); // AddressOfNameOrdinals

    // Export Address Table (EAT)
    for sym in sorted_exports {
        let base_rva = match sym.section {
            PeSectionKind::Text => text_rva,
            PeSectionKind::Rdata => rdata_rva,
            PeSectionKind::Data => data_rva,
        };
        let target_rva = base_rva
            .checked_add(sym.offset)
            .ok_or(PeEmitError::ImageTooLarge)?;
        bytes::u32(out, target_rva);
    }

    // Export Name Pointer Table
    let mut cur_str_off = strings_off
        .checked_add(dll_name.len())
        .and_then(|v| v.checked_add(1))
        .ok_or(PeEmitError::ImageTooLarge)?;
    for sym in sorted_exports {
        let rva = edata_rva
            .checked_add(u32::try_from(cur_str_off)
                .map_err(|cause| PeEmitError::Integer { what: "export name offset", cause })?)
            .ok_or(PeEmitError::ImageTooLarge)?;
        bytes::u32(out, rva);
        cur_str_off = cur_str_off
            .checked_add(sym.name.len())
            .and_then(|v| v.checked_add(1))
            .ok_or(PeEmitError::ImageTooLarge)?;
    }

    // Export Ordinal Table (0-based indices into EAT)
    for ord in 0..ordinal_count {
        bytes::u16(out, ord);
    }

    let total_size = u32::try_from(cur_str_off)
        .map_err(|cause| PeEmitError::Integer { what: "export section size", cause })?;
    edata_rva.checked_add(total_size).ok_or(PeEmitError::ImageTooLarge)?;
    let tail_len = cur_str_off.checked_sub(strings_off).ok_or(PeEmitError::ImageTooLarge)?;
    out.try_reserve_exact(tail_len).map_err(PeEmitError::Alloc)?;

    // DLL name + Export symbol names
    out.extend_from_slice(dll_name.as_bytes());
    out.push(0);
    for sym in sorted_exports {
        out.extend_from_slice(sym.name.as_bytes());
        out.push(0);
    }

    Ok(())
}

fn build_unwind_tables(
    arch: PeArch,
    text_rva: u32,
    xdata_rva: u32,
    sorted_unwind: &[PlannedUnwind],
    scopes: &[u32],
    pdata_out: &mut Vec<u8>,
    xdata_out: &mut Vec<u8>,
) -> Result<(), PeEmitError> using alloc: Alloc<'_> {
    let (pdata_stride, xdata_stride) = match arch {
        PeArch::X86_64 => (12, 4),
        PeArch::Aarch64 => (8, 8),
    };
    let pdata_len = sorted_unwind.len().checked_mul(pdata_stride).ok_or(PeEmitError::ImageTooLarge)?;
    let xdata_len = sorted_unwind.len().checked_mul(xdata_stride).ok_or(PeEmitError::ImageTooLarge)?;
    let xdata_size = u32::try_from(xdata_len)
        .map_err(|cause| PeEmitError::Integer { what: ".xdata size", cause })?;
    xdata_rva.checked_add(xdata_size).ok_or(PeEmitError::ImageTooLarge)?;
    pdata_out.try_reserve_exact(pdata_len).map_err(PeEmitError::Alloc)?;
    // ARM64's eight bytes cover one header and one code word. Reserve all
    // scope and handler words, even if a final epilogue packs into the header.
    let mut capacity = xdata_len;
    if arch == PeArch::Aarch64 {
        let mut extra_words = scopes.len();
        for row in sorted_unwind {
            if let Arm64Unwind::Frame { count, chained, saves, .. } = row.arm64 {
                let extra = (saves.code_bytes(chained) - 1) / 4 + u32::from(count > 31);
                extra_words = extra_words.checked_add(u32_to_usize(extra)).ok_or(PeEmitError::ImageTooLarge)?;
            }
        }
        capacity = extra_words.checked_mul(4).and_then(|n| n.checked_add(capacity))
            .ok_or(PeEmitError::ImageTooLarge)?;
    }
    xdata_out.try_reserve_exact(capacity).map_err(PeEmitError::Alloc)?;
    for &PlannedUnwind { range: u, arm64 } in sorted_unwind {
        let begin_rva = text_rva
            .checked_add(u.begin_offset)
            .ok_or(PeEmitError::ImageTooLarge)?;
        let end_rva = text_rva
            .checked_add(u.end_offset)
            .ok_or(PeEmitError::ImageTooLarge)?;
        let stub_off = u32::try_from(xdata_out.len())
            .map_err(|cause| PeEmitError::Integer { what: "unwind stub offset", cause })?;
        let stub_rva = xdata_rva
            .checked_add(stub_off)
            .ok_or(PeEmitError::ImageTooLarge)?;

        match arch {
            PeArch::X86_64 => {
                // 4-byte UNWIND_INFO stub: Version=1, Flags=0, SizeOfProlog, CountOfCodes=0, FrameReg=0.
                bytes::u8(xdata_out, 0x01);
                bytes::u8(xdata_out, u.prolog_size);
                bytes::u8(xdata_out, 0x00);
                bytes::u8(xdata_out, 0x00);

                // 12-byte RUNTIME_FUNCTION entry.
                bytes::u32(pdata_out, begin_rva);
                bytes::u32(pdata_out, end_rva);
                bytes::u32(pdata_out, stub_rva);
            }
            PeArch::Aarch64 => {
                // FunctionLength occupies 18 bits in units of four bytes.
                let func_words = (u.end_offset - u.begin_offset) >> 2;
                if func_words > Arm64Unwind::MAX_BYTES / 4 {
                    return Err(PeEmitError::UnwindOutOfBounds);
                }
                arm64.write_xdata(func_words, scopes, xdata_out);

                // 8-byte ARM64 RUNTIME_FUNCTION entry (UnwindData bits [1:0] == 0b00 => .xdata RVA).
                bytes::u32(pdata_out, begin_rva);
                bytes::u32(pdata_out, stub_rva);
            }
        }
    }
    let written = u32::try_from(xdata_out.len())
        .map_err(|cause| PeEmitError::Integer { what: ".xdata size", cause })?;
    xdata_rva.checked_add(written).ok_or(PeEmitError::ImageTooLarge)?;
    Ok(())
}

fn build_base_relocs(
    relocs: &[PeBaseReloc],
    text_rva: u32,
    rdata_rva: u32,
    data_rva: u32,
    out: &mut Vec<u8>,
) -> Result<(), PeEmitError> using alloc: Alloc<'_> {
    let mut rvas = LinearGuard::new(Vec::<u32>::new(), move |v| v.drop_with(alloc));
    rvas.try_reserve(relocs.len()).map_err(PeEmitError::Alloc)?;
    for &r in relocs {
        let base_rva = match r.section {
            PeSectionKind::Text => text_rva,
            PeSectionKind::Rdata => rdata_rva,
            PeSectionKind::Data => data_rva,
        };
        let rva = base_rva
            .checked_add(r.offset)
            .ok_or(PeEmitError::ImageTooLarge)?;
        rvas.push(rva);
    }
    rvas.sort_unstable();
    for (&prev, &next) in rvas.iter().zip(rvas.iter().skip(1)) {
        if next - prev < 8 {
            return Err(PeEmitError::DuplicateReloc);
        }
    }

    let mut remaining = rvas.as_slice();
    while let Some(&first) = remaining.first() {
        let page_rva = first & !(SECTION_ALIGNMENT - 1);
        let count = remaining.iter()
            .take_while(|&&rva| (rva & !(SECTION_ALIGNMENT - 1)) == page_rva)
            .count();
        let pad_entry = count & 1;
        let entries_total = count + pad_entry;
        let block_len = entries_total.checked_mul(2)
            .and_then(|n| n.checked_add(8))
            .ok_or(PeEmitError::ImageTooLarge)?;
        let block_size = u32::try_from(block_len)
            .map_err(|cause| PeEmitError::Integer { what: "relocation block size", cause })?;
        out.try_reserve(block_len).map_err(PeEmitError::Alloc)?;
        bytes::u32(out, page_rva);
        bytes::u32(out, block_size);
        for &rva in remaining.get(..count).ok_or(PeEmitError::ImageTooLarge)? {
            let page_off = u16::try_from(rva & (SECTION_ALIGNMENT - 1))
                .map_err(|cause| PeEmitError::Integer { what: "relocation page offset", cause })?;
            let entry: u16 = (IMAGE_REL_BASED_DIR64 << 12) | page_off;
            bytes::u16(out, entry);
        }
        if pad_entry == 1 {
            bytes::u16(out, IMAGE_REL_BASED_ABSOLUTE << 12);
        }
        remaining = remaining.get(count..).ok_or(PeEmitError::ImageTooLarge)?;
    }

    Ok(())
}

// ---- Independent Pure `#![no_std]` PE32+ Structural Validator ----

#[derive(Clone, Copy)]
struct VerifiedSection {
    virtual_size: u32,
    virtual_address: u32,
    size_of_raw_data: u32,
    pointer_to_raw_data: u32,
    characteristics: u32,
}

impl VerifiedSection {
    const EMPTY: Self = Self {
        virtual_size: 0,
        virtual_address: 0,
        size_of_raw_data: 0,
        pointer_to_raw_data: 0,
        characteristics: 0,
    };

    fn virtual_span(&self) -> Option<u32> {
        let raw_max = if self.virtual_size >= self.size_of_raw_data {
            self.virtual_size
        } else {
            self.size_of_raw_data
        };
        align_up_u32_opt(raw_max, SECTION_ALIGNMENT)
    }
}

/// Independently validates a PE32+ executable or DLL image without allocating.
pub fn verify_pe32plus(file: &[u8]) -> Result<VerifiedPeFacts, PeVerifyError> {
    verify_pe32plus_with_imports(file, &mut |_, _| {})
}

/// As [`verify_pe32plus`], visiting each ordinary import's ASCII DLL and symbol
/// (None for ordinals). Discard observations on error. Delay imports are only
/// reported by [`VerifiedPeFacts::has_delay_imports`], never visited.
pub fn verify_pe32plus_with_imports(
    file: &[u8],
    visit: &mut dyn FnMut(&[u8], Option<&[u8]>),
) -> Result<VerifiedPeFacts, PeVerifyError> {
    let file_len_u32 = u32::try_from(file.len())
        .map_err(|cause| PeVerifyError::Integer { what: "file", at: 0, cause })?;

    // 1. DOS Header
    let dos_magic = read_u16(file, 0, "dos.e_magic")?;
    if dos_magic != DOS_MAGIC {
        return Err(PeVerifyError::Field { what: "dos.e_magic", value: u64::from(dos_magic) });
    }
    let e_lfanew = read_u32(file, 0x3C, "dos.e_lfanew")?;
    if e_lfanew < 0x40 {
        return Err(PeVerifyError::Field { what: "dos.e_lfanew", value: u64::from(e_lfanew) });
    }
    if (e_lfanew & 3) != 0 {
        return Err(PeVerifyError::Align { what: "dos.e_lfanew", at: e_lfanew });
    }

    // 2. PE\0\0 Signature
    let sig = read_u32(file, e_lfanew, "pe.signature")?;
    if sig != PE_SIGNATURE {
        return Err(PeVerifyError::Field { what: "pe.signature", value: u64::from(sig) });
    }

    // 3. COFF File Header
    let coff_off = add_u32(e_lfanew, 4, "coff_header")?;
    let raw_machine = read_u16(file, coff_off, "coff.machine")?;
    let arch = PeArch::from_machine(raw_machine).ok_or(PeVerifyError::Field {
        what: "coff.machine",
        value: u64::from(raw_machine),
    })?;
    let section_count = read_u16(file, add_u32(coff_off, 2, "coff.sections")?, "coff.sections")?;
    if section_count == 0 || usize::from(section_count) > MAX_VERIFY_SECTIONS {
        return Err(PeVerifyError::Field {
            what: "coff.number_of_sections",
            value: u64::from(section_count),
        });
    }
    let timestamp = read_u32(file, add_u32(coff_off, 4, "coff.timestamp")?, "coff.timestamp")?;
    let opt_hdr_size = read_u16(file, add_u32(coff_off, 16, "coff.opt_size")?, "coff.opt_size")?;
    if usize::from(opt_hdr_size) != OPTIONAL_HEADER_LEN {
        return Err(PeVerifyError::Field {
            what: "coff.size_of_optional_header",
            value: u64::from(opt_hdr_size),
        });
    }
    let file_chars = read_u16(file, add_u32(coff_off, 18, "coff.characteristics")?, "coff.characteristics")?;
    if (file_chars & IMAGE_FILE_EXECUTABLE_IMAGE) == 0 {
        return Err(PeVerifyError::Field {
            what: "coff.characteristics_missing_executable",
            value: u64::from(file_chars),
        });
    }
    let is_dll = (file_chars & IMAGE_FILE_DLL) != 0;

    // 4. PE32+ Optional Header
    let opt_off = add_u32(coff_off, 20, "opt_header")?;
    let opt_magic = read_u16(file, opt_off, "opt.magic")?;
    if opt_magic != PE32_PLUS_MAGIC {
        return Err(PeVerifyError::Field { what: "opt.magic", value: u64::from(opt_magic) });
    }
    let entry_rva = read_u32(file, add_u32(opt_off, 16, "opt.entry")?, "opt.entry")?;
    let image_base = read_u64(file, add_u32(opt_off, 24, "opt.image_base")?, "opt.image_base")?;
    if image_base == 0 || (image_base & (IMAGE_BASE_ALIGNMENT - 1)) != 0 {
        return Err(PeVerifyError::Field { what: "opt.image_base", value: image_base });
    }
    let sec_align = read_u32(file, add_u32(opt_off, 32, "opt.sec_align")?, "opt.sec_align")?;
    if sec_align != SECTION_ALIGNMENT {
        return Err(PeVerifyError::Align { what: "opt.section_alignment", at: sec_align });
    }
    let file_align = read_u32(file, add_u32(opt_off, 36, "opt.file_align")?, "opt.file_align")?;
    if file_align != FILE_ALIGNMENT {
        return Err(PeVerifyError::Align { what: "opt.file_alignment", at: file_align });
    }
    let size_of_image = read_u32(file, add_u32(opt_off, 56, "opt.size_of_image")?, "opt.size_of_image")?;
    if image_base.checked_add(u64::from(size_of_image)).is_none() {
        return Err(PeVerifyError::Field { what: "image_address_overflow", value: image_base });
    }
    if size_of_image > MAX_IMAGE_SIZE {
        return Err(PeVerifyError::Field { what: "opt.size_of_image", value: u64::from(size_of_image) });
    }
    if (size_of_image & (SECTION_ALIGNMENT - 1)) != 0 || size_of_image == 0 {
        return Err(PeVerifyError::Align { what: "opt.size_of_image", at: size_of_image });
    }
    let size_of_headers = read_u32(file, add_u32(opt_off, 60, "opt.size_of_headers")?, "opt.size_of_headers")?;
    if (size_of_headers & (FILE_ALIGNMENT - 1)) != 0 || size_of_headers == 0 {
        return Err(PeVerifyError::Align { what: "opt.size_of_headers", at: size_of_headers });
    }
    let stored_checksum = read_u32(file, add_u32(opt_off, 64, "opt.checksum")?, "opt.checksum")?;
    let raw_subsystem = read_u16(file, add_u32(opt_off, 68, "opt.subsystem")?, "opt.subsystem")?;
    let subsystem = PeSubsystem::from_u16(raw_subsystem).ok_or(PeVerifyError::Field {
        what: "opt.subsystem",
        value: u64::from(raw_subsystem),
    })?;
    let dll_characteristics = read_u16(file, add_u32(opt_off, 70, "opt.dll_chars")?, "opt.dll_chars")?;
    let num_rva_sizes = read_u32(file, add_u32(opt_off, 108, "opt.num_rva_sizes")?, "opt.num_rva_sizes")?;
    if num_rva_sizes != NUM_DATA_DIRECTORIES_U32 {
        return Err(PeVerifyError::Field {
            what: "opt.number_of_rva_and_sizes",
            value: u64::from(num_rva_sizes),
        });
    }

    let mut dirs: [(u32, u32); NUM_DATA_DIRECTORIES] = [(0, 0); NUM_DATA_DIRECTORIES];
    for (idx, slot) in dirs.iter_mut().enumerate() {
        let dir_off = add_u32(
            opt_off,
            u32::try_from(112 + idx * 8)
                .map_err(|cause| PeVerifyError::Integer { what: "data_dir", at: opt_off, cause })?,
            "data_dir",
        )?;
        let rva = read_u32(file, dir_off, "data_dir.rva")?;
        let size = read_u32(file, add_u32(dir_off, 4, "data_dir.size")?, "data_dir.size")?;
        *slot = (rva, size);
    }

    // 5. Section Headers
    let sec_table_off = add_u32(opt_off, u32::from(opt_hdr_size), "section_headers")?;
    let sec_table_bytes = u32::from(section_count)
        .checked_mul(SECTION_HEADER_LEN_U32)
        .ok_or(PeVerifyError::Bounds { what: "section_headers", at: sec_table_off })?;
    let sec_table_end = add_u32(sec_table_off, sec_table_bytes, "section_headers")?;
    if size_of_headers < sec_table_end {
        return Err(PeVerifyError::Field {
            what: "opt.size_of_headers_smaller_than_headers",
            value: u64::from(size_of_headers),
        });
    }
    if size_of_headers > file_len_u32 {
        return Err(PeVerifyError::Bounds { what: "opt.size_of_headers", at: size_of_headers });
    }

    let mut sections = [VerifiedSection::EMPTY; MAX_VERIFY_SECTIONS];
    let sec_n = usize::from(section_count);
    let mut expected_va = align_up_u32_opt(size_of_headers, SECTION_ALIGNMENT)
        .ok_or(PeVerifyError::Align { what: "first_section_va", at: size_of_headers })?;
    let mut prev_raw_end = size_of_headers;

    for (i, sec_slot) in sections.iter_mut().take(sec_n).enumerate() {
        let sh_off = add_u32(
            sec_table_off,
            u32::try_from(i * SECTION_HEADER_LEN)
                .map_err(|cause| PeVerifyError::Integer { what: "section_header", at: sec_table_off, cause })?,
            "section_header",
        )?;
        let virtual_size = read_u32(file, add_u32(sh_off, 8, "sh.vsize")?, "sh.vsize")?;
        let virtual_address = read_u32(file, add_u32(sh_off, 12, "sh.va")?, "sh.va")?;
        let size_of_raw_data = read_u32(file, add_u32(sh_off, 16, "sh.raw_size")?, "sh.raw_size")?;
        let pointer_to_raw_data = read_u32(file, add_u32(sh_off, 20, "sh.raw_ptr")?, "sh.raw_ptr")?;
        let characteristics = read_u32(file, add_u32(sh_off, 36, "sh.chars")?, "sh.chars")?;

        if (virtual_address & (SECTION_ALIGNMENT - 1)) != 0 || virtual_address != expected_va {
            return Err(PeVerifyError::Align { what: "section.virtual_address", at: virtual_address });
        }
        if (size_of_raw_data & (FILE_ALIGNMENT - 1)) != 0 {
            return Err(PeVerifyError::Align { what: "section.size_of_raw_data", at: size_of_raw_data });
        }
        if size_of_raw_data > 0 {
            if (pointer_to_raw_data & (FILE_ALIGNMENT - 1)) != 0 {
                return Err(PeVerifyError::Align {
                    what: "section.pointer_to_raw_data",
                    at: pointer_to_raw_data,
                });
            }
            if pointer_to_raw_data < prev_raw_end {
                return Err(PeVerifyError::Bounds {
                    what: "section.raw_overlap",
                    at: pointer_to_raw_data,
                });
            }
            let raw_end = add_u32(pointer_to_raw_data, size_of_raw_data, "section.raw_data")?;
            if raw_end > file_len_u32 {
                return Err(PeVerifyError::Bounds { what: "section.raw_data", at: pointer_to_raw_data });
            }
            prev_raw_end = raw_end;
        } else if pointer_to_raw_data != 0 {
            return Err(PeVerifyError::Field {
                what: "section.nonzero_raw_ptr_with_zero_raw_size",
                value: u64::from(pointer_to_raw_data),
            });
        }

        let sec = VerifiedSection {
            virtual_size,
            virtual_address,
            size_of_raw_data,
            pointer_to_raw_data,
            characteristics,
        };
        let span = sec
            .virtual_span()
            .ok_or(PeVerifyError::Bounds { what: "section.virtual_span", at: virtual_address })?;
        if span == 0 {
            return Err(PeVerifyError::Field { what: "section.empty_span", value: u64::from(virtual_address) });
        }
        expected_va = add_u32(virtual_address, span, "section.next_va")?;
        *sec_slot = sec;
    }

    if expected_va != size_of_image {
        return Err(PeVerifyError::Field {
            what: "opt.size_of_image_mismatch",
            value: u64::from(size_of_image),
        });
    }

    let secs = sections.get(..sec_n)
        .ok_or(PeVerifyError::Bounds { what: "section_headers", at: sec_table_off })?;

    // Verify entry point falls inside an executable section (required for EXE; optional for DLL).
    if entry_rva != 0 {
        let entry_sec = find_section_for_rva_range(secs, entry_rva, 1).ok_or(PeVerifyError::Bounds {
            what: "opt.entry_rva",
            at: entry_rva,
        })?;
        if !arch.valid_entry(
            entry_rva - entry_sec.virtual_address,
            entry_sec.virtual_size.min(entry_sec.size_of_raw_data),
        ) {
            return Err(PeVerifyError::Bounds { what: "opt.entry_rva", at: entry_rva });
        }
        if (entry_sec.characteristics & IMAGE_SCN_MEM_EXECUTE) == 0 {
            return Err(PeVerifyError::Field {
                what: "opt.entry_in_non_executable_section",
                value: u64::from(entry_rva),
            });
        }
    } else if !is_dll {
        return Err(PeVerifyError::Field { what: "exe.missing_entry_rva", value: 0 });
    }

    // 6. Verify all non-zero Data Directories map within raw section bounds.
    for (rva, size) in dirs {
        if rva == 0 && size == 0 {
            continue;
        }
        if rva == 0 || size == 0 {
            return Err(PeVerifyError::Field { what: "data_dir.half_zero", value: u64::from(rva) });
        }
        let _ = rva_range_to_file_offset(secs, rva, size).ok_or(PeVerifyError::Bounds {
            what: "data_dir.range",
            at: rva,
        })?;
    }

    let directory = |index: usize| dirs.get(index).copied()
        .ok_or(PeVerifyError::Bounds { what: "data_dir", at: opt_off });

    // The records exporter emits one CodeView entry. Raw PE inputs can omit the section.
    if read_u64(file, sec_table_off, "section.name")? == u64::from_le_bytes(*b".buildid") {
        let section = secs.first().copied()
            .ok_or(PeVerifyError::Bounds { what: "section_headers", at: sec_table_off })?;
        verify_build_id(file, section, directory(DIR_DEBUG)?)?;
    }

    // 7. Validate unwind tables before examining the locations the loader updates.
    let (unwind_count, arm64) = verify_exceptions(file, secs, arch, directory(DIR_EXCEPTION)?)?;

    // 8. Verify Import Directory + ILT + IAT integrity.
    let (import_dll_count, import_symbol_count) =
        verify_imports(file, secs, directory(DIR_IMPORT)?, directory(DIR_IAT)?, &arm64, visit)?;

    // 9. Verify Export Directory integrity.
    let export_count = verify_exports(file, secs, directory(DIR_EXPORT)?, size_of_image)?;

    // 10. Verify Base Relocation Table parity.
    let (reloc_block_count, reloc_dir64_count) =
        verify_relocs(file, secs, directory(DIR_BASERELOC)?, size_of_image, &arm64)?;
    verify_tls(file, secs, directory(DIR_TLS)?, image_base)?;

    // 11. Verify PE32+ Checksum.
    let checksum_off = usize::try_from(add_u32(opt_off, 64, "opt.checksum")?)
        .map_err(|cause| PeVerifyError::Integer { what: "opt.checksum", at: opt_off, cause })?;
    let expected_checksum = compute_pe_checksum(file, checksum_off)
        .ok_or(PeVerifyError::Bounds { what: "checksum", at: opt_off })?;
    if stored_checksum != expected_checksum {
        return Err(PeVerifyError::BadChecksum {
            expected: expected_checksum,
            actual: stored_checksum,
        });
    }

    Ok(VerifiedPeFacts {
        arch,
        is_dll,
        subsystem,
        image_base,
        entry_rva,
        size_of_headers,
        size_of_image,
        timestamp,
        dll_characteristics,
        checksum: stored_checksum,
        section_count,
        import_dll_count,
        import_symbol_count,
        has_delay_imports: directory(DIR_DELAY_IMPORT)?.1 != 0,
        export_count,
        unwind_count,
        reloc_block_count,
        reloc_dir64_count,
    })
}

// Check that reading the on-disk prefix and following the mapped RVAs yield the same GUID.
fn verify_build_id(file: &[u8], section: VerifiedSection, dir: (u32, u32)) -> Result<(), PeVerifyError> {
    let raw = section.pointer_to_raw_data;
    let end = add_u32(raw, BUILD_ID_SIZE, "debug.range")?;
    if dir != (section.virtual_address, DEBUG_DIRECTORY_SIZE)
        || section.characteristics != (IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ)
        || section.virtual_size != BUILD_ID_SIZE
        || section.size_of_raw_data < BUILD_ID_SIZE
        || end > 64 << 10
    {
        return Err(PeVerifyError::Bounds { what: "debug.directory", at: dir.0 });
    }
    let data = file.get(u32_to_usize(raw)..u32_to_usize(end))
        .ok_or(PeVerifyError::Bounds { what: "debug.directory", at: dir.0 })?;
    if bytes::rd_u32(data, 12) != Some(IMAGE_DEBUG_TYPE_CODEVIEW)
        || bytes::rd_u32(data, 16) != Some(RSDS_SIZE)
        || bytes::rd_u32(data, 20) != Some(add_u32(section.virtual_address, DEBUG_DIRECTORY_SIZE, "debug.rva")?)
        || bytes::rd_u32(data, 24) != Some(add_u32(raw, DEBUG_DIRECTORY_SIZE, "debug.offset")?)
        || bytes::rd_u32(data, 28) != Some(u32::from_le_bytes(*b"RSDS"))
        || bytes::rd_u32(data, 48) != Some(1)
        || data.get(52).copied() != Some(0)
    {
        return Err(PeVerifyError::Bounds { what: "debug.codeview", at: dir.0 });
    }
    Ok(())
}

// The directory is located by RVA, but its pointers are absolute virtual addresses.
fn tls_rva(va: u64, base: u64, what: &'static str) -> Result<u32, PeVerifyError> {
    let delta = va.checked_sub(base).ok_or(PeVerifyError::Field { what, value: va })?;
    u32::try_from(delta).map_err(|_| PeVerifyError::Field { what, value: va })
}

fn verify_tls(
    file: &[u8],
    secs: &[VerifiedSection],
    dir: (u32, u32),
    image_base: u64,
) -> Result<(), PeVerifyError> {
    let (rva, size) = dir;
    if size == 0 {
        return Ok(());
    }
    if size < 40 {
        return Err(PeVerifyError::Bounds { what: "tls.directory", at: rva });
    }
    let at = rva_range_to_file_offset(secs, rva, size)
        .ok_or(PeVerifyError::Bounds { what: "tls.directory", at: rva })?;
    let start = read_u64(file, at, "tls.start")?;
    let end = read_u64(file, at + 8, "tls.end")?;
    if start != 0 || end != 0 {
        let first = tls_rva(start, image_base, "tls.start")?;
        let past = tls_rva(end, image_base, "tls.end")?;
        if past < first || (past > first && rva_range_to_file_offset(secs, first, past - first).is_none()) {
            return Err(PeVerifyError::Bounds { what: "tls.template", at: first });
        }
    }
    let index = tls_rva(read_u64(file, at + 16, "tls.index")?, image_base, "tls.index")?;
    let section = find_section_for_rva_range(secs, index, 4)
        .ok_or(PeVerifyError::Bounds { what: "tls.index", at: index })?;
    if section.characteristics & IMAGE_SCN_MEM_WRITE == 0 {
        return Err(PeVerifyError::Field { what: "tls.read_only_index", value: u64::from(index) });
    }
    let callbacks = read_u64(file, at + 24, "tls.callbacks")?;
    if callbacks != 0 {
        let list = tls_rva(callbacks, image_base, "tls.callbacks")?;
        if find_section_for_rva_range(secs, list, 8).is_none() {
            return Err(PeVerifyError::Bounds { what: "tls.callbacks", at: list });
        }
    }
    Ok(())
}

fn verify_imports(
    file: &[u8],
    secs: &[VerifiedSection],
    import_dir: (u32, u32),
    iat_dir: (u32, u32),
    arm64: &Arm64Tables,
    visit: &mut dyn FnMut(&[u8], Option<&[u8]>),
) -> Result<(u32, u32), PeVerifyError> {
    let (idt_rva, idt_size) = import_dir;
    if idt_rva == 0 {
        return Ok((0, 0));
    }
    if idt_size < IMPORT_DESCRIPTOR_LEN_U32 || (idt_size % IMPORT_DESCRIPTOR_LEN_U32) != 0 {
        return Err(PeVerifyError::InvalidImport { what: "idt_size_not_multiple_of_20", at: idt_rva });
    }
    let idt_file = rva_range_to_file_offset(secs, idt_rva, idt_size)
        .ok_or(PeVerifyError::InvalidImport { what: "idt_out_of_bounds", at: idt_rva })?;

    let (iat_dir_rva, iat_dir_size) = iat_dir;
    let iat_dir_end = iat_dir_rva
        .checked_add(iat_dir_size)
        .ok_or(PeVerifyError::InvalidImport { what: "iat_dir_overflow", at: iat_dir_rva })?;

    let max_descs = idt_size / 20;
    // Canonical output stores each thunk and name separately. Bound the aggregate
    // work even when forged descriptors repeatedly reference the same bytes.
    let mut thunk_budget = file.len() / 8;
    let mut name_budget = file.len();
    let mut dll_count: u32 = 0;
    let mut sym_count: u32 = 0;
    let mut saw_terminator = false;

    for i in 0..max_descs {
        let off = idt_file + i * 20;
        let ilt_rva = read_u32(file, off, "idt.original_first_thunk")?;
        let ts = read_u32(file, off + 4, "idt.timestamp")?;
        let fwd = read_u32(file, off + 8, "idt.forwarder")?;
        let name_rva = read_u32(file, off + 12, "idt.name")?;
        let iat_rva = read_u32(file, off + 16, "idt.first_thunk")?;

        if ilt_rva == 0 && ts == 0 && fwd == 0 && name_rva == 0 && iat_rva == 0 {
            saw_terminator = true;
            break;
        }
        if ilt_rva == 0 || iat_rva == 0 || name_rva == 0 {
            return Err(PeVerifyError::InvalidImport { what: "missing_idt_rva", at: idt_rva + i * 20 });
        }
        if (ilt_rva & 7) != 0 || (iat_rva & 7) != 0 {
            return Err(PeVerifyError::InvalidImport { what: "unaligned_ilt_or_iat", at: iat_rva });
        }
        // Validate DLL name string
        let dll_name = read_ascii_cstr_at_rva(file, secs, name_rva, &mut name_budget)
            .ok_or(PeVerifyError::InvalidImport { what: "invalid_dll_name", at: name_rva })?;
        if dll_name.is_empty() {
            return Err(PeVerifyError::InvalidImport { what: "empty_dll_name", at: name_rva });
        }

        // Walk ILT and IAT in lockstep
        let mut slot: u32 = 0;
        loop {
            thunk_budget = thunk_budget.checked_sub(1)
                .ok_or(PeVerifyError::InvalidImport { what: "excess_thunk_references", at: iat_rva })?;
            let byte_off = slot
                .checked_mul(8)
                .ok_or(PeVerifyError::InvalidImport { what: "thunk_overflow", at: iat_rva })?;
            let cur_ilt_rva = ilt_rva
                .checked_add(byte_off)
                .ok_or(PeVerifyError::InvalidImport { what: "ilt_overflow", at: ilt_rva })?;
            let cur_iat_rva = iat_rva
                .checked_add(byte_off)
                .ok_or(PeVerifyError::InvalidImport { what: "iat_overflow", at: iat_rva })?;

            let ilt_file = rva_range_to_file_offset(secs, cur_ilt_rva, 8)
                .ok_or(PeVerifyError::InvalidImport { what: "ilt_entry_bounds", at: cur_ilt_rva })?;
            let iat_file = rva_range_to_file_offset(secs, cur_iat_rva, 8)
                .ok_or(PeVerifyError::InvalidImport { what: "iat_entry_bounds", at: cur_iat_rva })?;
            if arm64.overlaps(cur_iat_rva, cur_iat_rva + 8) {
                return Err(PeVerifyError::InvalidImport { what: "iat_overwrites_arm64_unwind", at: cur_iat_rva });
            }

            // Verify IAT slot lies within data directory 12 when present
            if iat_dir_size > 0 && (cur_iat_rva < iat_dir_rva || cur_iat_rva + 8 > iat_dir_end) {
                return Err(PeVerifyError::InvalidImport { what: "iat_outside_iat_dir", at: cur_iat_rva });
            }

            let ilt_val = read_u64(file, ilt_file, "ilt.entry")?;
            let iat_val = read_u64(file, iat_file, "iat.entry")?;
            if ilt_val != iat_val {
                return Err(PeVerifyError::InvalidImport { what: "ilt_iat_mismatch", at: cur_iat_rva });
            }
            if ilt_val == 0 {
                break;
            }
            if (ilt_val & ORDINAL_IMPORT_FLAG_64) != 0 {
                let low = ilt_val & !ORDINAL_IMPORT_FLAG_64;
                if low > u64::from(u16::MAX) {
                    return Err(PeVerifyError::InvalidImport { what: "ordinal_out_of_u16_range", at: cur_ilt_rva });
                }
                visit(dll_name, None);
            } else {
                let hn_rva = u32::try_from(ilt_val)
                    .map_err(|cause| PeVerifyError::Integer { what: "hint_name_rva_exceeds_u32", at: cur_ilt_rva, cause })?;
                let _ = rva_range_to_file_offset(secs, hn_rva, 2)
                    .ok_or(PeVerifyError::InvalidImport { what: "hint_bounds", at: hn_rva })?;
                let sym_name_rva = hn_rva
                    .checked_add(2)
                    .ok_or(PeVerifyError::InvalidImport { what: "hint_name_overflow", at: hn_rva })?;
                let sym_name = read_ascii_cstr_at_rva(file, secs, sym_name_rva, &mut name_budget)
                    .ok_or(PeVerifyError::InvalidImport { what: "invalid_import_name", at: sym_name_rva })?;
                if sym_name.is_empty() {
                    return Err(PeVerifyError::InvalidImport { what: "empty_import_name", at: sym_name_rva });
                }
                visit(dll_name, Some(sym_name));
            }
            slot = slot
                .checked_add(1)
                .ok_or(PeVerifyError::InvalidImport { what: "too_many_imports", at: iat_rva })?;
            sym_count = sym_count
                .checked_add(1)
                .ok_or(PeVerifyError::InvalidImport { what: "too_many_imports", at: iat_rva })?;
        }

        if slot == 0 {
            return Err(PeVerifyError::InvalidImport { what: "empty_import_dll_thunks", at: iat_rva });
        }
        dll_count += 1;
    }

    if !saw_terminator {
        return Err(PeVerifyError::InvalidImport { what: "missing_null_import_descriptor", at: idt_rva });
    }
    Ok((dll_count, sym_count))
}

fn verify_exports(
    file: &[u8],
    secs: &[VerifiedSection],
    export_dir: (u32, u32),
    size_of_image: u32,
) -> Result<u32, PeVerifyError> {
    let (ed_rva, ed_size) = export_dir;
    if ed_rva == 0 {
        return Ok(0);
    }
    if ed_size < EXPORT_DIRECTORY_LEN_U32 {
        return Err(PeVerifyError::InvalidExport { what: "export_dir_too_small", at: ed_rva });
    }
    let ed_file = rva_range_to_file_offset(secs, ed_rva, ed_size)
        .ok_or(PeVerifyError::InvalidExport { what: "export_dir_bounds", at: ed_rva })?;

    let dll_name_rva = read_u32(file, ed_file + 12, "export.name")?;
    let mut name_budget = file.len();
    let dll_name = read_ascii_cstr_at_rva(file, secs, dll_name_rva, &mut name_budget)
        .ok_or(PeVerifyError::InvalidExport { what: "export_dll_name", at: dll_name_rva })?;
    if dll_name.is_empty() {
        return Err(PeVerifyError::InvalidExport { what: "empty_export_dll_name", at: dll_name_rva });
    }
    let ordinal_base = read_u32(file, ed_file + 16, "export.base")?;
    if ordinal_base == 0 {
        return Err(PeVerifyError::InvalidExport { what: "zero_ordinal_base", at: ed_rva });
    }
    let num_funcs = read_u32(file, ed_file + 20, "export.num_funcs")?;
    if num_funcs != 0 && ordinal_base.checked_add(num_funcs - 1).is_none() {
        return Err(PeVerifyError::InvalidExport { what: "ordinal_overflow", at: ed_rva });
    }
    let num_names = read_u32(file, ed_file + 24, "export.num_names")?;
    let eat_rva = read_u32(file, ed_file + 28, "export.eat")?;
    let names_rva = read_u32(file, ed_file + 32, "export.names")?;
    let ords_rva = read_u32(file, ed_file + 36, "export.ordinals")?;

    let eat_bytes = num_funcs
        .checked_mul(4)
        .ok_or(PeVerifyError::InvalidExport { what: "eat_overflow", at: eat_rva })?;
    let eat_file = rva_range_to_file_offset(secs, eat_rva, eat_bytes)
        .ok_or(PeVerifyError::InvalidExport { what: "eat_bounds", at: eat_rva })?;
    for i in 0..num_funcs {
        let fn_rva = read_u32(file, eat_file + i * 4, "export.fn_rva")?;
        if fn_rva >= size_of_image {
            return Err(PeVerifyError::InvalidExport { what: "eat_rva_out_of_image", at: fn_rva });
        }
    }

    if num_names > 0 {
        let names_bytes = num_names
            .checked_mul(4)
            .ok_or(PeVerifyError::InvalidExport { what: "names_overflow", at: names_rva })?;
        let ords_bytes = num_names
            .checked_mul(2)
            .ok_or(PeVerifyError::InvalidExport { what: "ords_overflow", at: ords_rva })?;
        let names_file = rva_range_to_file_offset(secs, names_rva, names_bytes)
            .ok_or(PeVerifyError::InvalidExport { what: "names_bounds", at: names_rva })?;
        let ords_file = rva_range_to_file_offset(secs, ords_rva, ords_bytes)
            .ok_or(PeVerifyError::InvalidExport { what: "ords_bounds", at: ords_rva })?;

        let mut prev_name: Option<&[u8]> = None;
        for i in 0..num_names {
            let str_rva = read_u32(file, names_file + i * 4, "export.name_ptr")?;
            let name = read_ascii_cstr_at_rva(file, secs, str_rva, &mut name_budget)
                .ok_or(PeVerifyError::InvalidExport { what: "export_name_cstr", at: str_rva })?;
            if name.is_empty() {
                return Err(PeVerifyError::InvalidExport { what: "empty_export_name", at: str_rva });
            }
            if let Some(prev) = prev_name {
                if name <= prev {
                    return Err(PeVerifyError::InvalidExport { what: "export_names_not_sorted", at: str_rva });
                }
            }
            prev_name = Some(name);

            let ord = read_u16(file, ords_file + i * 2, "export.ordinal")?;
            if u32::from(ord) >= num_funcs {
                return Err(PeVerifyError::InvalidExport { what: "export_ordinal_out_of_range", at: ords_rva + i * 2 });
            }
        }
    }

    Ok(num_funcs)
}

// File alignment can extend the raw section past its declared contents. An
// unwind record, or the code it describes, must fit in both extents.
fn arm64_region<'a>(file: &'a [u8], secs: &[VerifiedSection], rva: u32, flags: u32) -> Option<&'a [u8]> {
    let sec = find_section_for_rva_range(secs, rva, 1)?;
    // Windows may discard sections after load. The unwinder needs the code and
    // immutable metadata, including Rust handler data, for the image's lifetime.
    if sec.characteristics & flags != flags
        || sec.characteristics & (IMAGE_SCN_MEM_WRITE | IMAGE_SCN_MEM_DISCARDABLE) != 0
    {
        return None;
    }
    let start = sec.pointer_to_raw_data.checked_add(rva - sec.virtual_address)?;
    let end = sec.pointer_to_raw_data.checked_add(sec.virtual_size.min(sec.size_of_raw_data))?;
    file.get(u32_to_usize(start)..u32_to_usize(end))
}

struct Arm64Xdata<'a> {
    words: u32,
    recipe: &'a [u8],
    chained: bool,
    prologue: u32,
    handler: u32,
    rows: &'a [u8],
    size: usize,
}

impl Arm64Xdata<'_> {
    fn plain(words: u32, size: usize) -> Self {
        Self { words, recipe: &[], chained: false, prologue: 0, handler: 0, rows: &[], size }
    }
}

// Decode the frame recipes emitted by Arm64Unwind::write_xdata independently.
// Return the unpadded recipe for checking end_c fragments.
fn verify_arm64_xdata<'a>(data: &'a [u8], previous: &[u8]) -> Option<Arm64Xdata<'a>> {
    let header = bytes::rd_u32(data.get(..8)?, 0)?;
    let words = header & 0x3_ffff;
    let protected = header & (1 << 20) != 0;
    if words == 0 || header & (3 << 18) != 0 { // version 0
        return None;
    }
    let single = header & (1 << 21) != 0;
    let mut count = (header >> 22) & 31;
    let mut code_words = header >> 27;
    let mut at = 4;
    if count == 0 && code_words == 0 {
        let ext = bytes::rd_u32(data, 4)?;
        count = ext & 0xffff;
        code_words = (ext >> 16) & 0xff;
        if ext >> 24 != 0 || single || count <= 31 {
            return None;
        }
        at = 8;
    }
    // With E=1, count is the byte index of the terminal epilogue.
    let code_at = at + if single { 0 } else { u32_to_usize(count) * 4 };
    let mut size = code_at + u32_to_usize(code_words) * 4;
    let codes = data.get(code_at..size)?;
    if codes == [0xe4, 0xe3, 0xe3, 0xe3] {
        return (single && count == 0 && !protected).then_some(Arm64Xdata::plain(words, size));
    }

    let chained = codes.first() == Some(&0xe5);
    let frame = &codes[usize::from(chained)..];
    let (fp_bytes, pair_bytes) = match *frame.first()? {
        0xe1 => (1, 0), // set_fp
        0xe2 => (2, usize::from(*frame.get(1)?)), // add_fp, two units of 8 per saved pair
        _ => return None,
    };
    if fp_bytes == 2 && (pair_bytes == 0 || pair_bytes > 18 || pair_bytes % 2 != 0) {
        return None;
    }
    // Each save_*p_x opcode restores a pair and adjusts SP by 16. The
    // register pairs appear once each, in reverse order of the pushes.
    let mut last = u16::MAX;
    let pop = fp_bytes + pair_bytes;
    for pair in frame.get(fp_bytes..pop)?.chunks_exact(2) {
        let op = u16::from_be_bytes([pair[0], pair[1]]);
        if op >= last || op & 0x7f != 1 || !matches!(op, 0xcc01..=0xce01 | 0xda01..=0xdb81) {
            return None;
        }
        last = op;
    }
    let recipe = frame.get(..pop + 2)?;
    let fp_lr = recipe[pop] == 0x81 || (pair_bytes == 0 && recipe[pop] == 0x89);
    if !fp_lr || recipe[pop + 1] != 0xe4 {
        return None;
    }
    let padding = &frame[recipe.len()..];
    if padding.len() > 3 || padding.iter().any(|&byte| byte != 0xe3) || (chained && previous != recipe) {
        return None;
    }

    // Only the FP reset can be skipped. Scope offsets count instructions,
    // while start indices count bytes and must never split a two-byte code.
    let restores = 2 + u32::try_from(pair_bytes / 2).ok()?;
    let mut end = if chained { 0 } else { restores };
    let first = u32::from(chained);
    let after_fp = first + u32::try_from(fp_bytes).ok()?;
    let epilogue_len = |index: u32| {
        if index == first {
            Some(restores + 1)
        } else if index == after_fp {
            Some(restores)
        } else {
            None
        }
    };
    if single {
        end += epilogue_len(count)?;
    } else {
        for scope in data[at..code_at].chunks_exact(4) {
            let value = bytes::rd_u32(scope, 0)?;
            let start = value & 0x3_ffff;
            if value & (15 << 18) != 0 || start < end {
                return None;
            }
            end = start + epilogue_len(value >> 22)?;
        }
    }
    if end > words { return None; }
    let mut handler = 0;
    let mut rows: &[u8] = &[];
    if protected {
        let table = data.get(size..size + 8)?;
        handler = bytes::rd_u32(table, 0)?;
        if handler == 0 || handler % 4 != 0 { return None; }
        // Every nonoverlapping call-site row covers at least one instruction.
        let row_count = bytes::rd_u32(table, 4)?;
        if row_count > words { return None; }
        let len = u32_to_usize(row_count) * 16;
        size += 8;
        rows = data.get(size..size.checked_add(len)?)?;
        size += len;
    }
    Some(Arm64Xdata { words, recipe, chained, prologue: restores * 4, handler, rows, size })
}

// A landing pad may be in a later fragment. Defer checking its upper bound
// until the entire function is known. Every fragment must agree on X and
// every protected function in the image must use the same Rust personality.
#[derive(Default)]
struct Arm64Actions {
    personality: u32,
    protected: bool,
    body: u32,
    last_pad: u32,
}

impl Arm64Actions {
    fn complete(&self, end: u32) -> bool {
        !self.protected || (self.last_pad != 0 && self.last_pad < end)
    }

    fn observe(&mut self, data: &Arm64Xdata<'_>, begin: u32, end: u32, previous_end: u32) -> Option<()> {
        let protected = data.handler != 0;
        if data.chained {
            if protected != self.protected { return None; }
        } else {
            if !self.complete(previous_end) { return None; }
            self.protected = protected;
            self.body = begin.checked_add(data.prologue)?;
            self.last_pad = 0;
        }
        if !protected { return Some(()); }
        if self.personality != 0 && self.personality != data.handler { return None; }
        self.personality = data.handler;
        let mut next = begin.max(self.body);
        for row in data.rows.chunks_exact(16) {
            let start = bytes::rd_u32(row, 0)?;
            let len = bytes::rd_u32(row, 4)?;
            let pad = bytes::rd_u32(row, 8)?;
            let action = bytes::rd_u32(row, 12)?;
            if start < next || len == 0 || (start | len | pad) & 3 != 0 || action > 3
                || (action == 0) != (pad == 0) || (pad != 0 && pad < self.body)
            {
                return None;
            }
            next = start.checked_add(len)?;
            if next > end { return None; }
            self.last_pad = self.last_pad.max(pad);
        }
        Some(())
    }
}

// Half-open RVA ranges. The loader patches import addresses and DIR64
// relocations before applying final section permissions, even for read-only
// sections. No such write may change the validated .pdata or .xdata.
#[derive(Default)]
struct Arm64Tables {
    pdata: (u32, u32),
    xdata: (u32, u32),
}

impl Arm64Tables {
    fn overlaps(&self, start: u32, end: u32) -> bool {
        (start < self.pdata.1 && self.pdata.0 < end)
            || (start < self.xdata.1 && self.xdata.0 < end)
    }
}

fn verify_exceptions(
    file: &[u8],
    secs: &[VerifiedSection],
    arch: PeArch,
    exc_dir: (u32, u32),
) -> Result<(u32, Arm64Tables), PeVerifyError> {
    let mut tables = Arm64Tables::default();
    let (exc_rva, exc_size) = exc_dir;
    if exc_rva == 0 {
        return Ok((0, tables));
    }
    let stride: u32 = match arch {
        PeArch::X86_64 => 12,
        PeArch::Aarch64 => 8,
    };
    if (exc_size % stride) != 0 {
        return Err(PeVerifyError::InvalidException { what: "pdata_size_not_multiple_of_entry", at: exc_rva });
    }
    let exc_file = rva_range_to_file_offset(secs, exc_rva, exc_size)
        .ok_or(PeVerifyError::InvalidException { what: "pdata_bounds", at: exc_rva })?;
    let count = exc_size / stride;
    let mut prev_end = 0;
    let mut actions = Arm64Actions::default();
    let mut recipe: &[u8] = &[];
    let mut xdata_limit = 0;
    if arch == PeArch::Aarch64 {
        if exc_rva % 4 != 0 || arm64_region(file, secs, exc_rva, IMAGE_SCN_MEM_READ)
            .is_none_or(|data| data.len() < u32_to_usize(exc_size))
        {
            return Err(PeVerifyError::InvalidException { what: "arm64_pdata_bounds", at: exc_rva });
        }
        let end = exc_rva.checked_add(exc_size).ok_or(PeVerifyError::InvalidException { what: "arm64_pdata_bounds", at: exc_rva })?;
        tables.pdata = (exc_rva, end);
    }

    for i in 0..count {
        let off = exc_file + i * stride;
        let begin = read_u32(file, off, "pdata.begin")?;
        if begin < prev_end {
            return Err(PeVerifyError::InvalidException { what: "pdata_overlap_or_unsorted", at: begin });
        }

        let len = match arch {
            PeArch::X86_64 => {
                let end = read_u32(file, off + 4, "pdata.end")?;
                let unwind_rva = read_u32(file, off + 8, "pdata.unwind")?;
                if begin >= end {
                    return Err(PeVerifyError::InvalidException { what: "pdata_begin_ge_end", at: begin });
                }
                let _ = rva_range_to_file_offset(secs, unwind_rva, 4)
                    .ok_or(PeVerifyError::InvalidException { what: "xdata_rva_bounds", at: unwind_rva })?;
                end - begin
            }
            PeArch::Aarch64 => {
                let unwind_data = read_u32(file, off + 4, "pdata.unwind_data")?;
                let entry = match unwind_data & 3 {
                    0 => {
                        let data = arm64_region(file, secs, unwind_data, IMAGE_SCN_MEM_READ)
                            .ok_or(PeVerifyError::InvalidException { what: "arm64_xdata_rva_bounds", at: unwind_data })?;
                        let previous = if begin == prev_end { recipe } else { &[] };
                        let entry = verify_arm64_xdata(data, previous)
                            .ok_or(PeVerifyError::InvalidException { what: "arm64_xdata_encoding", at: unwind_data })?;
                        // Track consecutive .xdata records across intervening packed
                        // functions. Those have no .xdata and consume no bytes.
                        let bounds = PeVerifyError::InvalidException { what: "arm64_xdata_size", at: unwind_data };
                        let after = |len| u32::try_from(len).ok().and_then(|n| unwind_data.checked_add(n))
                            .ok_or(bounds);
                        let end = after(entry.size)?;
                        if tables.xdata.0 == 0 {
                            xdata_limit = after(data.len())?;
                            tables.xdata.0 = unwind_data;
                        } else if unwind_data != tables.xdata.1 {
                            return Err(bounds);
                        }
                        if end > xdata_limit || tables.overlaps(unwind_data, end) {
                            return Err(bounds);
                        }
                        tables.xdata.1 = end;
                        entry
                    }
                    // Packed records have an 11-bit instruction count and no .xdata.
                    1 | 2 => Arm64Xdata::plain((unwind_data >> 2) & 0x7ff, 0),
                    _ => return Err(PeVerifyError::InvalidException { what: "arm64_pdata_flag", at: begin }),
                };
                let len = entry.words * 4;
                if begin % 4 != 0 || len == 0
                    || arm64_region(file, secs, begin, IMAGE_SCN_MEM_EXECUTE)
                        .is_none_or(|code| code.len() < u32_to_usize(len))
                {
                    return Err(PeVerifyError::InvalidException { what: "arm64_function_bounds", at: begin });
                }
                let end = begin.checked_add(len)
                    .ok_or(PeVerifyError::InvalidException { what: "arm64_function_end", at: begin })?;
                actions.observe(&entry, begin, end, prev_end)
                    .ok_or(PeVerifyError::InvalidException { what: "arm64_actions", at: begin })?;
                recipe = entry.recipe;
                len
            }
        };
        let code = find_section_for_rva_range(secs, begin, len)
            .ok_or(PeVerifyError::InvalidException { what: "pdata_code_range", at: begin })?;
        if len == 0 || code.characteristics & IMAGE_SCN_MEM_EXECUTE == 0
            || begin - code.virtual_address + len > code.virtual_size.min(code.size_of_raw_data)
        {
            return Err(PeVerifyError::InvalidException { what: "pdata_code_bounds", at: begin });
        }
        prev_end = begin + len;
    }
    if tables.xdata.1 != xdata_limit {
        return Err(PeVerifyError::InvalidException { what: "arm64_xdata_tail", at: tables.xdata.1 });
    }
    if !actions.complete(prev_end) {
        return Err(PeVerifyError::InvalidException { what: "arm64_landing_pad", at: actions.last_pad });
    }
    if actions.personality != 0 {
        // Require an actual executable function start, never a continuation,
        // an interior PC, a protected frame or an address in section padding.
        let mut found = false;
        for i in 0..count {
            let off = exc_file + i * stride;
            if read_u32(file, off, "pdata.begin")? == actions.personality {
                let rva = read_u32(file, off + 4, "pdata.unwind_data")?;
                found = rva & 3 == 0 && arm64_region(file, secs, rva, IMAGE_SCN_MEM_READ)
                    .and_then(|data| verify_arm64_xdata(data, &[]))
                    .is_some_and(|entry| entry.handler == 0);
                break;
            }
        }
        if !found {
            return Err(PeVerifyError::InvalidException { what: "arm64_personality", at: actions.personality });
        }
    }
    Ok((count, tables))
}

fn verify_relocs(
    file: &[u8],
    secs: &[VerifiedSection],
    reloc_dir: (u32, u32),
    size_of_image: u32,
    arm64: &Arm64Tables,
) -> Result<(u32, u32), PeVerifyError> {
    let (reloc_rva, reloc_size) = reloc_dir;
    if reloc_rva == 0 {
        return Ok((0, 0));
    }
    let base_file = rva_range_to_file_offset(secs, reloc_rva, reloc_size)
        .ok_or(PeVerifyError::InvalidReloc { what: "reloc_dir_bounds", at: reloc_rva })?;

    let mut pos: u32 = 0;
    let mut block_count: u32 = 0;
    let mut dir64_count: u32 = 0;
    let mut prev_page: Option<u32> = None;
    let mut spill = 0u8;

    while pos < reloc_size {
        if reloc_size - pos < 8 {
            return Err(PeVerifyError::InvalidReloc { what: "truncated_reloc_block_header", at: reloc_rva + pos });
        }
        let block_file = base_file + pos;
        let page_rva = read_u32(file, block_file, "reloc.page_rva")?;
        let block_size = read_u32(file, block_file + 4, "reloc.block_size")?;

        if (page_rva & (SECTION_ALIGNMENT - 1)) != 0 || page_rva >= size_of_image {
            return Err(PeVerifyError::InvalidReloc { what: "invalid_reloc_page_rva", at: page_rva });
        }
        if let Some(prev) = prev_page {
            if page_rva <= prev {
                return Err(PeVerifyError::InvalidReloc { what: "reloc_pages_not_monotonic", at: page_rva });
            }
            if page_rva - prev > SECTION_ALIGNMENT {
                spill = 0;
            }
        }
        prev_page = Some(page_rva);

        if block_size < 8 || (block_size & 3) != 0 || block_size > reloc_size - pos {
            return Err(PeVerifyError::InvalidReloc { what: "invalid_reloc_block_size", at: reloc_rva + pos });
        }

        let entry_count = (block_size - 8) / 2;
        // One bit per byte, plus a spill byte for unaligned slots crossing a page.
        let mut used = [0u8; 513];
        *used.get_mut(0).ok_or(PeVerifyError::InvalidReloc {
            what: "reloc_bitmap", at: page_rva,
        })? = spill;
        for e in 0..entry_count {
            let raw = read_u16(file, block_file + 8 + e * 2, "reloc.entry")?;
            let kind = raw >> 12;
            let page_off = u32::from(raw & 0x0FFF);
            match kind {
                IMAGE_REL_BASED_ABSOLUTE => {
                    if page_off != 0 {
                        return Err(PeVerifyError::InvalidReloc {
                            what: "nonzero_offset_in_absolute_pad_reloc",
                            at: page_rva + page_off,
                        });
                    }
                }
                IMAGE_REL_BASED_DIR64 => {
                    let target_rva = page_rva
                        .checked_add(page_off)
                        .ok_or(PeVerifyError::InvalidReloc { what: "reloc_target_overflow", at: page_rva })?;
                    let _ = rva_range_to_file_offset(secs, target_rva, 8)
                        .ok_or(PeVerifyError::InvalidReloc { what: "reloc_dir64_target_out_of_bounds", at: target_rva })?;
                    let index = usize::from((raw & 0x0fff) / 8);
                    let [lo, hi] = (0xffu16 << (page_off & 7)).to_le_bytes();
                    let Some([low, high]) = used.get_mut(index..index + 2) else {
                        return Err(PeVerifyError::InvalidReloc { what: "reloc_bitmap", at: target_rva });
                    };
                    if *low & lo != 0 || *high & hi != 0 {
                        return Err(PeVerifyError::InvalidReloc { what: "overlapping_dir64", at: target_rva });
                    }
                    *low |= lo;
                    *high |= hi;
                    if arm64.overlaps(target_rva, target_rva + 8) {
                        return Err(PeVerifyError::InvalidReloc { what: "reloc_overwrites_arm64_unwind", at: target_rva });
                    }
                    dir64_count += 1;
                }
                _ => {
                    return Err(PeVerifyError::InvalidReloc {
                        what: "unsupported_reloc_entry_type",
                        at: page_rva + page_off,
                    });
                }
            }
        }

        spill = *used.last().ok_or(PeVerifyError::InvalidReloc {
            what: "reloc_bitmap", at: page_rva,
        })?;
        pos += block_size;
        block_count += 1;
    }

    Ok((block_count, dir64_count))
}

// ---- `Laid` -> PE32+ Exporter Bridge (Executables & DLLs) ----

const PE_IDENTITY_DOMAIN: &str = "blaze-export pe identity 1";

/// The first 4 KiB page contains the headers. Keep the CodeView identity in the next
/// page, before potentially large code, so a 64 KiB file prefix always suffices.
pub fn plan_for() -> Plan {
    Plan {
        page: u64::from(SECTION_ALIGNMENT),
        text_at: 2 * u64::from(SECTION_ALIGNMENT),
        const_head: 0,
    }
}

/// Bare SDK import-library names whose system calls the PE writer routes directly.
/// A library request is program-wide. It cannot bind an extern block's symbols to
/// a particular DLL, and it must never supply a filename or search path to the loader.
pub fn is_windows_system_library(name: &str) -> bool {
    [
        "advapi32", "bcrypt", "crypt32", "kernel32", "mswsock", "ntdll", "ole32",
        "shell32", "synchronization", "user32", "userenv", "ws2_32",
    ].iter().any(|lib| lib.eq_ignore_ascii_case(name))
}

/// Classifies an unmangled Windows external symbol into `(dll_name, import_name)`.
///
/// Supports explicit `"dll!symbol"` syntax; otherwise maps standard Win32/NT/Winsock/BCrypt/UCRT
/// API families deterministically to their canonical Windows system DLL (`kernel32.dll` default).
/// This only selects names. Loaders must independently validate explicit DLLs and exports.
pub fn classify_windows_import(raw: &str) -> (&str, &str) {
    if let Some(pair) = raw.split_once('!') {
        return pair;
    }
    match raw {
        "atexit" => ("ucrtbase.dll", "_crt_atexit"),
        "hypotf" => ("ucrtbase.dll", "_hypotf"),
        _ => (default_windows_dll(raw), raw),
    }
}

fn validated_windows_import<'a>(imp: crate::layout::Import<'a>) -> Result<(&'a str, &'a str), ExportError> {
    // The PE import directory has no optional lookup. A weak-only symbol
    // would otherwise become a mandatory load-time dependency.
    if imp.weak {
        return Err(ExportError::UnsupportedPlatform);
    }
    let (dll, sym) = classify_windows_import(imp.name);
    validate_import_dll_name(dll).map_err(ExportError::PeEmit)?;
    validate_ascii_cstr(sym, PeEmitError::EmptyImportSymbolName).map_err(ExportError::PeEmit)?;
    Ok((dll, sym))
}

fn default_windows_dll(raw: &str) -> &'static str {
    if raw.starts_with("Nt") || raw.starts_with("Zw") || raw.starts_with("Rtl") || raw.starts_with("Ldr") {
        return "ntdll.dll";
    }
    if raw.starts_with("BCrypt") {
        return "bcrypt.dll";
    }
    if raw == "ProcessPrng" {
        return "bcryptprimitives.dll";
    }
    // Exact names precede the broader registry and CryptoAPI families below.
    // In particular, RegisterClass* belongs to user32 and Crypt* can live in
    // either crypt32 or advapi32.
    if matches!(
        raw,
        "GetSystemMetrics" | "GetSystemMetricsForDpi" | "GetDesktopWindow" | "GetForegroundWindow"
            | "MessageBoxA" | "MessageBoxW" | "RegisterClassA" | "RegisterClassW"
            | "RegisterClassExA" | "RegisterClassExW" | "RegisterWindowMessageA" | "RegisterWindowMessageW"
            | "CreateWindowExA" | "CreateWindowExW" | "DestroyWindow" | "ShowWindow" | "UpdateWindow"
            | "DefWindowProcA" | "DefWindowProcW" | "GetMessageA" | "GetMessageW" | "TranslateMessage"
            | "DispatchMessageA" | "DispatchMessageW" | "PostQuitMessage"
    ) {
        return "user32.dll";
    }
    if matches!(raw, "CommandLineToArgvW" | "ShellExecuteA" | "ShellExecuteW" | "SHGetKnownFolderPath") {
        return "shell32.dll";
    }
    if matches!(raw, "CoInitialize" | "CoInitializeEx" | "CoUninitialize" | "CoCreateInstance"
        | "CoTaskMemAlloc" | "CoTaskMemFree" | "CoTaskMemRealloc" | "CoCreateGuid")
    {
        return "ole32.dll";
    }
    if matches!(raw, "CertOpenStore" | "CertCloseStore" | "CertEnumCertificatesInStore"
        | "CertFreeCertificateContext" | "CertVerifyTimeValidity" | "CryptStringToBinaryA"
        | "CryptStringToBinaryW" | "CryptBinaryToStringA" | "CryptBinaryToStringW"
        | "CryptProtectData" | "CryptUnprotectData")
    {
        return "crypt32.dll";
    }
    if matches!(raw, "AcceptEx" | "GetAcceptExSockaddrs" | "TransmitFile") {
        return "mswsock.dll";
    }
    if raw.starts_with("WSA")
        || matches!(
            raw,
            "socket"
                | "bind"
                | "listen"
                | "accept"
                | "connect"
                | "send"
                | "recv"
                | "sendto"
                | "recvfrom"
                | "shutdown"
                | "closesocket"
                | "setsockopt"
                | "getsockopt"
                | "getsockname"
                | "getpeername"
                | "GetHostNameW"
                | "gethostname"
                | "getnameinfo"
                | "htons"
                | "htonl"
                | "ntohs"
                | "ntohl"
                | "inet_pton"
                | "inet_ntop"
                | "getaddrinfo"
                | "freeaddrinfo"
                | "ioctlsocket"
                | "select"
        )
    {
        return "ws2_32.dll";
    }
    if matches!(raw, "WaitOnAddress" | "WakeByAddressSingle" | "WakeByAddressAll") {
        // Synchronization.lib is the import library. The loader needs the API set
        // named by std's windows_sys and blaze-sys's raw-dylib declarations.
        return "api-ms-win-core-synch-l1-2-0.dll";
    }
    if matches!(raw, "GetUserProfileDirectoryA" | "GetUserProfileDirectoryW"
        | "CreateEnvironmentBlock" | "DestroyEnvironmentBlock")
    {
        return "userenv.dll";
    }
    // RegisterWait* and Register*Notification are not registry functions.
    if (raw.starts_with("Reg") && !raw.starts_with("Register"))
        || raw.starts_with("Crypt")
        || matches!(raw, "OpenProcessToken" | "GetTokenInformation" | "LookupAccountSidA" | "LookupAccountSidW"
            | "AddAccessAllowedAce" | "AddMandatoryAce" | "CopySid" | "CreateWellKnownSid" | "InitializeAcl"
            | "InitializeSecurityDescriptor" | "SetSecurityDescriptorDacl" | "SetSecurityDescriptorSacl"
            | "EqualSid" | "GetAce" | "IsWellKnownSid" | "GetSecurityInfo")
    {
        return "advapi32.dll";
    }
    if matches!(
        raw,
        "malloc"
            | "calloc"
            | "realloc"
            | "free"
            | "_aligned_malloc"
            | "_aligned_free"
            | "memcpy"
            | "memmove"
            | "memset"
            | "memcmp"
            | "memchr"
            | "strlen"
            | "strcmp"
            | "strncmp"
            | "abort"
            | "exit"
            | "_exit"
            | "puts"
            | "putchar"
            | "__acrt_iob_func"
            | "__stdio_common_vfprintf"
            | "__stdio_common_vsprintf"
            | "printf"
            | "fprintf"
            | "snprintf"
            | "vsnprintf"
            | "fopen"
            | "fclose"
            | "fread"
            | "fwrite"
            | "fflush"
            | "getenv"
            | "strtol"
            | "strtoul"
            | "strtod"
            | "qsort"
            | "bsearch"
            | "sin"
            | "cos"
            | "tan"
            | "asin"
            | "acos"
            | "atan"
            | "atan2"
            | "sinh"
            | "cosh"
            | "tanh"
            | "exp"
            | "exp2"
            | "log"
            | "log2"
            | "log10"
            | "pow"
            | "sqrt"
            | "cbrt"
            | "hypot"
            | "_hypot"
            | "acosh"
            | "asinh"
            | "atanh"
            | "expm1"
            | "log1p"
            | "tgamma"
            | "erf"
            | "erfc"
            | "floor"
            | "ceil"
            | "round"
            | "trunc"
            | "fmod"
            | "ldexp"
            | "frexp"
            | "sinf"
            | "cosf"
            | "tanf"
            | "asinf"
            | "acosf"
            | "atanf"
            | "atan2f"
            | "sinhf"
            | "coshf"
            | "tanhf"
            | "expf"
            | "exp2f"
            | "logf"
            | "log2f"
            | "log10f"
            | "powf"
            | "sqrtf"
            | "cbrtf"
            | "_hypotf"
            | "acoshf"
            | "asinhf"
            | "atanhf"
            | "expm1f"
            | "log1pf"
            | "tgammaf"
            | "erff"
            | "erfcf"
            | "floorf"
            | "ceilf"
            | "roundf"
            | "truncf"
            | "fmodf"
            | "ldexpf"
            | "frexpf"
            | "fma"
            | "fmaf"
            | "__C_specific_handler"
            | "_CxxThrowException"
    ) {
        return "ucrtbase.dll";
    }
    "kernel32.dll"
}

/// Emits a laid-out program as a deterministic PE32+ executable directly into `sink`.
pub(crate) fn write_laid_par_into_sink<R: ExportRunner, S: EmitSink>(
    arch: PeArch,
    personality: Option<blaze_code::record::Symbol>,
    laid: &Laid<'_, '_>,
    members: &[Member<'_>],
    text_plan: &TextEmitPlan<'_>,
    seed: &[u8; 32],
    sink: &mut S,
    runner: &R,
    times: &mut ExportLinkTimes,
) -> Result<Result<(u32, [u8; 16]), ExportError>, S::Error> using alloc: Alloc<'_> {
    match write_laid_image_par_into_sink(
        arch,
        PeKind::Executable,
        personality,
        laid,
        members,
        text_plan,
        None,
        &[],
        seed,
        sink,
        runner,
        times,
    ) {
        Ok(res) => res,
        Err(err) => Ok(Err(err)),
    }
}

/// Emits a laid-out program as a deterministic PE32+ DLL (`.dll`) into `out`.
pub(crate) fn write_dylib_laid_par<R: ExportRunner>(
    arch: PeArch,
    laid: &Laid<'_, '_>,
    members: &[Member<'_>],
    text_plan: &TextEmitPlan<'_>,
    dll_name: &str,
    exports: &[(&str, u64)],
    seed: &[u8; 32],
    out: &mut Vec<u8>,
    runner: &R,
    times: &mut ExportLinkTimes,
) -> Result<(u32, [u8; 16]), ExportError> using alloc: Alloc<'_> {
    let mut sink = ContiguousSink(VecImageSink::new(out, alloc));
    match write_laid_image_par_into_sink(
        arch,
        PeKind::Dll,
        None,
        laid,
        members,
        text_plan,
        Some(dll_name),
        exports,
        seed,
        &mut sink,
        runner,
        times,
    ) {
        Ok(Ok(res)) => res,
        Ok(Err(never)) => match never {},
        Err(err) => Err(err),
    }
}

fn write_laid_image_par_into_sink<R: ExportRunner, S: EmitSink>(
    arch: PeArch,
    kind: PeKind,
    personality: Option<blaze_code::record::Symbol>,
    laid: &Laid<'_, '_>,
    members: &[Member<'_>],
    text_plan: &TextEmitPlan<'_>,
    dll_name: Option<&str>,
    exports: &[(&str, u64)],
    seed: &[u8; 32],
    sink: &mut S,
    runner: &R,
    times: &mut ExportLinkTimes,
) -> Result<Result<Result<(u32, [u8; 16]), ExportError>, S::Error>, ExportError> using alloc: Alloc<'_> {
    let t_write = runner.now_ns();
    let image_base = kind.default_image_base();

    let text_len_usize = text_plan.total_text_len();
    if text_len_usize == 0 {
        return Err(ExportError::PeEmit(PeEmitError::EmptyText));
    }
    let text_len = u32::try_from(text_len_usize)
        .map_err(|cause| ExportError::PeEmit(PeEmitError::Integer { what: ".text size", cause }))?;
    let rdata_len = u32::try_from(laid.konst.len())
        .map_err(|cause| ExportError::PeEmit(PeEmitError::Integer { what: ".rdata size", cause }))?;
    let data_len = u32::try_from(laid.data.len())
        .map_err(|cause| ExportError::PeEmit(PeEmitError::Integer { what: ".data size", cause }))?;
    let data_vsize_u64 = if laid.zero_len > 0 {
        laid.zero_at
            .checked_sub(laid.data_at)
            .and_then(|pad| pad.checked_add(laid.zero_len))
            .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?
    } else {
        u64::from(data_len)
    };
    let text_end = laid.text_at.checked_add(laid.text_len_bytes())
        .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
    let const_end = laid.const_at.checked_add(u64::from(rdata_len))
        .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
    let data_end = laid.data_at.checked_add(u64::from(data_len))
        .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
    let virtual_data_end = laid.data_at.checked_add(data_vsize_u64)
        .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
    let data_vsize = u32::try_from(data_vsize_u64)
        .map_err(|cause| ExportError::PeEmit(PeEmitError::Integer { what: ".data virtual size", cause }))?;
    let bss_size = data_vsize
        .checked_sub(data_len)
        .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;

    let entry_offset = match kind {
        PeKind::Executable => {
            let off_u64 = laid
                .entry
                .checked_sub(laid.text_at)
                .ok_or(ExportError::PeEmit(PeEmitError::EntryOutOfBounds))?;
            let off = u32::try_from(off_u64)
                .map_err(|cause| ExportError::PeEmit(PeEmitError::Integer { what: "entry offset", cause }))?;
            if !arch.valid_entry(off, text_len) {
                return Err(ExportError::PeEmit(PeEmitError::EntryOutOfBounds));
            }
            Some(off)
        }
        PeKind::Dll => None,
    };

    // Group external imports deterministically by `(dll_name, sym_name)` and compute each
    // import's flat IAT slot index inside `.idata`.
    let mut grouped_imports = LinearGuard::new(
        Vec::<(&str, &str, usize)>::try_with_capacity(laid.imports.len())
            .map_err(|cause| ExportError::PeEmit(PeEmitError::Alloc(cause)))?,
        move |v| v.drop_with(alloc),
    );
    for (k, imp) in laid.imports.iter().enumerate() {
        let (dll, sym) = validated_windows_import(*imp)?;
        if text_plan.arm64_runtime.address(k).is_some() {
            continue;
        }
        grouped_imports.push((dll, sym, k));
    }
    grouped_imports.sort_unstable_by(|a, b| {
        a.0.as_bytes()
            .cmp(b.0.as_bytes())
            .then_with(|| a.1.as_bytes().cmp(b.1.as_bytes()))
            .then_with(|| a.2.cmp(&b.2))
    });

    let mut flat_syms = LinearGuard::new(
        Vec::<PeImportSymbol<'_>>::try_with_capacity(grouped_imports.len())
            .map_err(|cause| ExportError::PeEmit(PeEmitError::Alloc(cause)))?,
        move |v| v.drop_with(alloc),
    );
    let mut dll_ranges = LinearGuard::new(
        Vec::<(&str, usize, usize)>::try_with_capacity(grouped_imports.len())
            .map_err(|cause| ExportError::PeEmit(PeEmitError::Alloc(cause)))?,
        move |v| v.drop_with(alloc),
    );
    let mut import_slot_idx = LinearGuard::new(
        Vec::<usize>::try_from_elem(0usize, laid.imports.len())
            .map_err(|cause| ExportError::PeEmit(PeEmitError::Alloc(cause)))?,
        move |v| v.drop_with(alloc),
    );
    let mut cur_slot: usize = 0;
    let mut g_i: usize = 0;
    while let Some(&(dll, _, _)) = grouped_imports.get(g_i) {
        let sym_start = flat_syms.len();
        let mut prev_sym: Option<(&str, usize)> = None;
        while let Some(&(name, sym, imp_idx)) = grouped_imports.get(g_i) {
            if name != dll {
                break;
            }
            let assigned_slot = match prev_sym {
                Some((prev_name, prev_slot)) if prev_name == sym => prev_slot,
                Some(_) | None => {
                    let s = cur_slot;
                    flat_syms.push(PeImportSymbol::ByName { hint: 0, name: sym });
                    cur_slot = cur_slot
                        .checked_add(1)
                        .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
                    prev_sym = Some((sym, s));
                    s
                }
            };
            *import_slot_idx.get_mut(imp_idx)
                .ok_or(ExportError::PeEmit(PeEmitError::RelocOutOfBounds))? = assigned_slot;
            g_i += 1;
        }
        let sym_end = flat_syms.len();
        dll_ranges.push((dll, sym_start, sym_end));
        // Account for the 8-byte null terminator after each DLL's IAT thunk list.
        cur_slot = cur_slot
            .checked_add(1)
            .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
    }
    let handler_rva = if let Some(symbol) = personality {
        // PE layout addresses are already RVAs. Require a real placed body,
        // never a thunk, imported function or an empty symbol at end of text.
        let p = laid.placed.iter().find(|p| p.symbol == symbol && p.tier.is_some() && p.len >= 4 && !p.folded)
            .ok_or(ExportError::PersonalityNotPlaced { personality: symbol })?;
        Some(u32::try_from(p.at).map_err(|_| ExportError::PeEmit(PeEmitError::ImageTooLarge))?)
    } else {
        None
    };
    // Build sorted `.pdata`/`.xdata` unwind entries for every non-folded placed function.
    let mut unwind_entries = LinearGuard::new(
        Vec::<PlannedUnwind>::try_with_capacity(laid.placed.len())
            .map_err(|cause| ExportError::PeEmit(PeEmitError::Alloc(cause)))?,
        move |v| v.drop_with(alloc),
    );
    let mut arm64_scopes = LinearGuard::new(Vec::<u32>::new(), move |v| v.drop_with(alloc));
    let runtime = &text_plan.arm64_runtime;
    for (i, &(k, start)) in runtime.entries.iter().enumerate() {
        let end = runtime.entries.get(i + 1)
            .map_or(laid.text_at + usize_to_u64(text_len_usize), |&(_, at)| at);
        let offset = |rva: u64| u32::try_from(rva - laid.text_at)
            .map_err(|_| ExportError::PeEmit(PeEmitError::ImageTooLarge));
        let range = PeUnwindEntry { begin_offset: offset(start)?, end_offset: offset(end)?, prolog_size: 0 };
        if let Some(shim) = ucrt::Shim::named(laid.imports[k].name) {
            let base = text_len_usize - runtime.code.len();
            let code = &runtime.code[u32_to_usize(range.begin_offset) - base..u32_to_usize(range.end_offset) - base];
            let saves = shim.saves();
            if !Arm64Unwind::canonical(code, saves) {
                return Err(ExportError::PeEmit(PeEmitError::InvalidArm64Frame { symbol: laid.imports[k].symbol }));
            }
            Arm64Unwind::plan_frame(code, saves, range.begin_offset, None, &mut unwind_entries, &mut arm64_scopes)
                .map_err(ExportError::PeEmit)?;
        } else {
            Arm64Unwind::plan_leaf(arch, range, &mut unwind_entries).map_err(ExportError::PeEmit)?;
        }
    }
    for (i, p) in laid.placed.iter().enumerate() {
        if p.folded || p.len == 0 {
            continue;
        }
        let begin_u64 = p
            .at
            .checked_sub(laid.text_at)
            .ok_or(ExportError::PeEmit(PeEmitError::UnwindOutOfBounds))?;
        let end_u64 = begin_u64
            .checked_add(p.len)
            .ok_or(ExportError::PeEmit(PeEmitError::UnwindOutOfBounds))?;
        let begin_offset = u32::try_from(begin_u64)
            .map_err(|cause| ExportError::PeEmit(PeEmitError::Integer { what: "unwind start offset", cause }))?;
        let end_offset = u32::try_from(end_u64)
            .map_err(|cause| ExportError::PeEmit(PeEmitError::Integer { what: "unwind end offset", cause }))?;
        if end_offset > text_len {
            return Err(ExportError::PeEmit(PeEmitError::UnwindOutOfBounds));
        }
        if arch == PeArch::Aarch64 {
            if ((begin_offset & 3) != 0) || ((end_offset & 3) != 0) {
                return Err(ExportError::PeEmit(PeEmitError::UnwindMisaligned));
            }
            let member = laid.placed_member.get(i)
                .and_then(|&idx| members.get(u32_to_usize(idx)))
                .ok_or(ExportError::EhNoRecord { symbol: p.symbol })?;
            let may_protect = handler_rva.is_some() && Some(p.symbol) != personality;
            if let Some(saves) = Arm64Unwind::frame(member, may_protect).map_err(ExportError::PeEmit)? {
                let code = member.record.code();
                if code.len() != u32_to_usize(end_offset - begin_offset) {
                    return Err(ExportError::PeEmit(PeEmitError::UnwindOutOfBounds));
                }
                let handler = if let Some(personality) = handler_rva
                    && crate::layout::record_has_lsda(member.record)
                {
                    let unwind = member.record.unwind()
                        .map_err(|_| ExportError::PeEmit(PeEmitError::InvalidArm64Frame { symbol: p.symbol }))?;
                    let function = u32::try_from(p.at).map_err(|_| ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
                    Some(Arm64Handler { personality, function, unwind, next: 0 })
                } else {
                    None
                };
                Arm64Unwind::plan_frame(code, saves, begin_offset, handler, &mut unwind_entries, &mut arm64_scopes)
                    .map_err(ExportError::PeEmit)?;
                continue;
            }
        }
        let range = PeUnwindEntry { begin_offset, end_offset, prolog_size: 0 };
        Arm64Unwind::plan_leaf(arch, range, &mut unwind_entries).map_err(ExportError::PeEmit)?;
    }
    // Input order follows the program, not necessarily the final code layout.
    // A self-hosted build can have hundreds of thousands of these records.
    unwind_entries.sort_unstable_by_key(|row| row.range.begin_offset);
    for (prev, next) in unwind_entries.iter().zip(unwind_entries.iter().skip(1)) {
        if next.range.begin_offset < prev.range.end_offset {
            return Err(ExportError::PeEmit(PeEmitError::UnwindOverlap));
        }
    }

    // Mutable copies of `.rdata` and `.data` so we can write rebased 64-bit VAs and record
    // `IMAGE_REL_BASED_DIR64` base relocations for ASLR.
    let has_rdata = !laid.konst.is_empty();
    let has_data = data_len > 0 || bss_size > 0;
    let has_idata = !dll_ranges.is_empty();
    let has_edata = kind == PeKind::Dll && !exports.is_empty();
    let has_unwind = !unwind_entries.is_empty();

    let mut rdata_buf = LinearGuard::new(
        Vec::<u8>::try_from_slice(laid.konst.as_slice())
            .map_err(|cause| ExportError::PeEmit(PeEmitError::Alloc(cause)))?,
        move |v| v.drop_with(alloc),
    );
    let mut data_buf = LinearGuard::new(
        Vec::<u8>::try_from_slice(laid.data.as_slice())
            .map_err(|cause| ExportError::PeEmit(PeEmitError::Alloc(cause)))?,
        move |v| v.drop_with(alloc),
    );
    let mut relocs = LinearGuard::new(
        Vec::<PeBaseReloc>::try_with_capacity(laid.fixups.len())
            .map_err(|cause| ExportError::PeEmit(PeEmitError::Alloc(cause)))?,
        move |v| v.drop_with(alloc),
    );

    let got_end = usize_to_u64(laid.imports.len()).checked_mul(8)
        .and_then(|size| laid.got_at.checked_add(size))
        .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
    for fix in laid.fixups.iter() {
        if matches!(fix.to, FixTo::Bind { .. }) && fix.at >= laid.got_at && fix.at < got_end {
            // Code accesses imports directly via `.idata`'s IAT slots; leave the unused GOT slot 0.
            continue;
        }
        let target_rva = match fix.to {
            FixTo::Rebase { target } => target,
            FixTo::Bind { import } => {
                let imp_idx = usize::try_from(import)
                    .map_err(|cause| ExportError::PeEmit(PeEmitError::Integer { what: "relocation import index", cause }))?;
                text_plan
                    .import_stub_at(imp_idx)
                    .ok_or(ExportError::PeEmit(PeEmitError::RelocOutOfBounds))?
            }
        };
        let va = image_base
            .checked_add(target_rva)
            .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
        if has_rdata && fix.at >= laid.const_at && fix.at < const_end {
            let rel_u64 = fix.at - laid.const_at;
            let rel_usize = usize::try_from(rel_u64)
                .map_err(|cause| ExportError::PeEmit(PeEmitError::Integer { what: ".rdata relocation index", cause }))?;
            bytes::put64(&mut rdata_buf, rel_usize, va)
                .ok_or(ExportError::PeEmit(PeEmitError::RelocOutOfBounds))?;
            let offset = u32::try_from(rel_u64)
                .map_err(|cause| ExportError::PeEmit(PeEmitError::Integer { what: ".rdata relocation offset", cause }))?;
            relocs.push(PeBaseReloc { section: PeSectionKind::Rdata, offset });
        } else if has_data && fix.at >= laid.data_at && fix.at < data_end {
            let rel_u64 = fix.at - laid.data_at;
            let rel_usize = usize::try_from(rel_u64)
                .map_err(|cause| ExportError::PeEmit(PeEmitError::Integer { what: ".data relocation index", cause }))?;
            bytes::put64(&mut data_buf, rel_usize, va)
                .ok_or(ExportError::PeEmit(PeEmitError::RelocOutOfBounds))?;
            let offset = u32::try_from(rel_u64)
                .map_err(|cause| ExportError::PeEmit(PeEmitError::Integer { what: ".data relocation offset", cause }))?;
            relocs.push(PeBaseReloc { section: PeSectionKind::Data, offset });
        } else {
            return Err(ExportError::PeEmit(PeEmitError::RelocOutOfBounds));
        }
    }
    let has_reloc = !relocs.is_empty();

    // Prepare sorted DLL exports (`.edata`) if emitting a DLL with exports.
    let mut sorted_exports = LinearGuard::new(
        Vec::<PeExportSymbol<'_>>::try_with_capacity(exports.len())
            .map_err(|cause| ExportError::PeEmit(PeEmitError::Alloc(cause)))?,
        move |v| v.drop_with(alloc),
    );
    if has_edata {
        let name = dll_name.ok_or(ExportError::PeEmit(PeEmitError::EmptyExportDllName))?;
        validate_ascii_cstr(name, PeEmitError::EmptyExportDllName).map_err(ExportError::PeEmit)?;
        for &(sym_name, at) in exports {
            validate_ascii_cstr(sym_name, PeEmitError::EmptyExportSymbolName).map_err(ExportError::PeEmit)?;
            let (section, rel_u64) = if at >= laid.text_at && at < text_end {
                (PeSectionKind::Text, at - laid.text_at)
            } else if has_rdata && at >= laid.const_at && at < const_end {
                (PeSectionKind::Rdata, at - laid.const_at)
            } else if has_data && at >= laid.data_at && at < virtual_data_end {
                (PeSectionKind::Data, at - laid.data_at)
            } else {
                return Err(ExportError::PeEmit(PeEmitError::ExportTargetOutOfBounds));
            };
            let offset = u32::try_from(rel_u64)
                .map_err(|cause| ExportError::PeEmit(PeEmitError::Integer { what: "export target offset", cause }))?;
            sorted_exports.push(PeExportSymbol { name: sym_name, section, offset });
        }
        sorted_exports.sort_unstable_by_key(|symbol| symbol.name.as_bytes());
        for (prev, next) in sorted_exports.iter().zip(sorted_exports.iter().skip(1)) {
            if next.name == prev.name {
                return Err(ExportError::PeEmit(PeEmitError::DuplicateExportName));
            }
        }
    }

    // Count sections and size headers: `.buildid`, then `.text`, `.rdata`, `.data` at `Laid` RVAs,
    // followed by `.idata`, `.edata`, `.pdata`, `.xdata`, `.reloc`.
    let mut sec_count_usize: usize = 2; // .buildid + .text
    if has_rdata {
        sec_count_usize += 1;
    }
    if has_data {
        sec_count_usize += 1;
    }
    if has_idata {
        sec_count_usize += 1;
    }
    if has_edata {
        sec_count_usize += 1;
    }
    if has_unwind {
        sec_count_usize += 2; // .pdata + .xdata
    }
    if has_reloc {
        sec_count_usize += 1;
    }
    let section_count = u16::try_from(sec_count_usize)
        .map_err(|cause| ExportError::PeEmit(PeEmitError::Integer { what: "section count", cause }))?;

    let raw_headers_end = DOS_HEADER_AND_STUB_LEN
        + PE_SIG_LEN
        + COFF_HEADER_LEN
        + OPTIONAL_HEADER_LEN
        + sec_count_usize * SECTION_HEADER_LEN;
    let raw_headers_end_u32 = u32::try_from(raw_headers_end)
        .map_err(|cause| ExportError::PeEmit(PeEmitError::Integer { what: "header size", cause }))?;
    let size_of_headers = align_up_u32(raw_headers_end_u32, FILE_ALIGNMENT).map_err(ExportError::PeEmit)?;

    let mut next_rva = align_up_u32(size_of_headers, SECTION_ALIGNMENT).map_err(ExportError::PeEmit)?;
    let mut next_file = size_of_headers;

    let mut sections: [PlannedSection; 9] = [PlannedSection {
        name: [0u8; 8],
        virtual_size: 0,
        virtual_address: 0,
        size_of_raw_data: 0,
        pointer_to_raw_data: 0,
        characteristics: 0,
    }; 9];
    let mut sec_cursor: usize = 0;

    // The loader follows AddressOfRawData (RVA), the on-disk reader PointerToRawData
    // (file offset). Both point just past the single IMAGE_DEBUG_DIRECTORY entry.
    let debug_rva = next_rva;
    let debug_file = next_file;
    let mut build_id = [0u8; 28 + 25]; // IMAGE_DEBUG_DIRECTORY followed by RSDS
    for (at, word) in [
        (12usize, IMAGE_DEBUG_TYPE_CODEVIEW),
        (16, RSDS_SIZE),
        (20, debug_rva + DEBUG_DIRECTORY_SIZE),
        (24, debug_file + DEBUG_DIRECTORY_SIZE),
        (28, u32::from_le_bytes(*b"RSDS")),
        (48, 1), // Age
    ] {
        bytes::put32(&mut build_id, at, word).ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
    }
    *sections.get_mut(sec_cursor).ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))? = PlannedSection {
        name: *b".buildid",
        virtual_size: BUILD_ID_SIZE,
        virtual_address: debug_rva,
        size_of_raw_data: FILE_ALIGNMENT,
        pointer_to_raw_data: debug_file,
        characteristics: IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ,
    };
    sec_cursor += 1;
    next_rva += SECTION_ALIGNMENT;
    next_file += FILE_ALIGNMENT;

    // 1. `.text` (must match the precomputed code addresses).
    if u64::from(next_rva) != laid.text_at {
        return Err(ExportError::Remeasured {
            what: "PE32+ .text RVA",
            measured: laid.text_at,
            written: u64::from(next_rva),
        });
    }
    let text_rva = next_rva;
    let text_raw_size = align_up_u32(text_len, FILE_ALIGNMENT).map_err(ExportError::PeEmit)?;
    *sections.get_mut(sec_cursor).ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))? = PlannedSection {
        name: *b".text\0\0\0",
        virtual_size: text_len,
        virtual_address: text_rva,
        size_of_raw_data: text_raw_size,
        pointer_to_raw_data: next_file,
        characteristics: IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_EXECUTE | IMAGE_SCN_MEM_READ,
    };
    sec_cursor += 1;
    next_rva = next_rva
        .checked_add(align_up_u32(text_len, SECTION_ALIGNMENT).map_err(ExportError::PeEmit)?)
        .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
    next_file = next_file
        .checked_add(text_raw_size)
        .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;

    // 2. `.rdata` (must match `laid.const_at`)
    let rdata_rva = if has_rdata {
        if u64::from(next_rva) != laid.const_at {
            return Err(ExportError::Remeasured {
                what: "PE32+ .rdata RVA",
                measured: laid.const_at,
                written: u64::from(next_rva),
            });
        }
        let rva = next_rva;
        let raw_size = align_up_u32(rdata_len, FILE_ALIGNMENT).map_err(ExportError::PeEmit)?;
        *sections.get_mut(sec_cursor).ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))? = PlannedSection {
            name: *b".rdata\0\0",
            virtual_size: rdata_len,
            virtual_address: rva,
            size_of_raw_data: raw_size,
            pointer_to_raw_data: next_file,
            characteristics: IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ,
        };
        sec_cursor += 1;
        next_rva = next_rva
            .checked_add(align_up_u32(rdata_len, SECTION_ALIGNMENT).map_err(ExportError::PeEmit)?)
            .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
        next_file = next_file
            .checked_add(raw_size)
            .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
        rva
    } else {
        0
    };

    // 3. `.data` (must match `laid.data_at`, immediately after `.rdata`)
    let data_rva = if has_data {
        if u64::from(next_rva) != laid.data_at {
            return Err(ExportError::Remeasured {
                what: "PE32+ .data RVA",
                measured: laid.data_at,
                written: u64::from(next_rva),
            });
        }
        let rva = next_rva;
        let raw_size = if data_len > 0 {
            align_up_u32(data_len, FILE_ALIGNMENT).map_err(ExportError::PeEmit)?
        } else {
            0
        };
        let raw_ptr = if raw_size > 0 { next_file } else { 0 };
        *sections.get_mut(sec_cursor).ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))? = PlannedSection {
            name: *b".data\0\0\0",
            virtual_size: data_vsize,
            virtual_address: rva,
            size_of_raw_data: raw_size,
            pointer_to_raw_data: raw_ptr,
            characteristics: IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ | IMAGE_SCN_MEM_WRITE,
        };
        sec_cursor += 1;
        next_rva = next_rva
            .checked_add(align_up_u32(data_vsize, SECTION_ALIGNMENT).map_err(ExportError::PeEmit)?)
            .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
        next_file = next_file
            .checked_add(raw_size)
            .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
        rva
    } else {
        0
    };

    // 4. `.idata` (IAT + IDT + ILT + Hint/Name + DLL names)
    let mut idata_bytes = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
    let mut iat_rva: u32 = 0;
    let mut iat_size: u32 = 0;
    let mut idt_rva: u32 = 0;
    let mut idt_size: u32 = 0;
    let mut got_overrides = LinearGuard::new(Vec::<u64>::new(), move |v| v.drop_with(alloc));
    if has_idata {
        let idata_rva = next_rva;
        let mut pe_import_dlls = LinearGuard::new(
            Vec::<PeImportDll<'_>>::try_with_capacity(dll_ranges.len())
                .map_err(|cause| ExportError::PeEmit(PeEmitError::Alloc(cause)))?,
            move |v| v.drop_with(alloc),
        );
        let flat_syms_slice = flat_syms.as_slice();
        for &(dll, s_start, s_end) in dll_ranges.iter() {
            pe_import_dlls.push(PeImportDll {
                dll_name: dll,
                symbols: flat_syms_slice.get(s_start..s_end)
                    .ok_or(ExportError::PeEmit(PeEmitError::EmptyImportList))?,
            });
        }
        let built = build_idata(idata_rva, &pe_import_dlls, &mut idata_bytes).map_err(ExportError::PeEmit)?;
        iat_rva = built.iat_rva;
        iat_size = built.iat_size;
        idt_rva = built.idt_rva;
        idt_size = built.idt_size;
        got_overrides
            .try_reserve(laid.imports.len())
            .map_err(|cause| ExportError::PeEmit(PeEmitError::Alloc(cause)))?;
        for (k, &slot_idx) in import_slot_idx.iter().enumerate() {
            let (base, index) = if text_plan.arm64_runtime.address(k).is_some() {
                (laid.got_at, k)
            } else {
                (u64::from(iat_rva), slot_idx)
            };
            let byte_off = usize_to_u64(index).checked_mul(8)
                .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
            let slot_rva = base
                .checked_add(byte_off)
                .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
            got_overrides.push(slot_rva);
        }
        let vsize = u32::try_from(idata_bytes.len())
            .map_err(|cause| ExportError::PeEmit(PeEmitError::Integer { what: ".idata size", cause }))?;
        let raw_size = align_up_u32(vsize, FILE_ALIGNMENT).map_err(ExportError::PeEmit)?;
        *sections.get_mut(sec_cursor).ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))? = PlannedSection {
            name: *b".idata\0\0",
            virtual_size: vsize,
            virtual_address: idata_rva,
            size_of_raw_data: raw_size,
            pointer_to_raw_data: next_file,
            characteristics: IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ | IMAGE_SCN_MEM_WRITE,
        };
        sec_cursor += 1;
        next_rva = next_rva
            .checked_add(align_up_u32(vsize, SECTION_ALIGNMENT).map_err(ExportError::PeEmit)?)
            .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
        next_file = next_file
            .checked_add(raw_size)
            .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
    }

    // 5. `.edata` (DLL Export Directory Table)
    let mut edata_bytes = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
    let mut edata_rva: u32 = 0;
    let mut edata_size: u32 = 0;
    if has_edata {
        edata_rva = next_rva;
        let name = dll_name.ok_or(ExportError::PeEmit(PeEmitError::EmptyExportDllName))?;
        build_edata(
            edata_rva,
            name,
            1,
            &sorted_exports,
            text_rva,
            rdata_rva,
            data_rva,
            &mut edata_bytes,
        )
        .map_err(ExportError::PeEmit)?;
        edata_size = u32::try_from(edata_bytes.len())
            .map_err(|cause| ExportError::PeEmit(PeEmitError::Integer { what: ".edata size", cause }))?;
        let raw_size = align_up_u32(edata_size, FILE_ALIGNMENT).map_err(ExportError::PeEmit)?;
        *sections.get_mut(sec_cursor).ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))? = PlannedSection {
            name: *b".edata\0\0",
            virtual_size: edata_size,
            virtual_address: edata_rva,
            size_of_raw_data: raw_size,
            pointer_to_raw_data: next_file,
            characteristics: IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ,
        };
        sec_cursor += 1;
        next_rva = next_rva
            .checked_add(align_up_u32(edata_size, SECTION_ALIGNMENT).map_err(ExportError::PeEmit)?)
            .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
        next_file = next_file
            .checked_add(raw_size)
            .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
    }

    // 6. `.pdata` + `.xdata` (Windows SEH unwind tables)
    let mut pdata_bytes = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
    let mut xdata_bytes = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
    let mut pdata_rva: u32 = 0;
    let mut pdata_size: u32 = 0;
    if has_unwind {
        pdata_rva = next_rva;
        let pdata_entry_len: usize = match arch {
            PeArch::X86_64 => 12,
            PeArch::Aarch64 => 8,
        };
        let pdata_len_usize = unwind_entries
            .len()
            .checked_mul(pdata_entry_len)
            .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
        pdata_size = u32::try_from(pdata_len_usize)
            .map_err(|cause| ExportError::PeEmit(PeEmitError::Integer { what: ".pdata size", cause }))?;
        let pdata_raw_size = align_up_u32(pdata_size, FILE_ALIGNMENT).map_err(ExportError::PeEmit)?;
        let pdata_file_ptr = next_file;

        next_rva = next_rva
            .checked_add(align_up_u32(pdata_size, SECTION_ALIGNMENT).map_err(ExportError::PeEmit)?)
            .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
        next_file = next_file
            .checked_add(pdata_raw_size)
            .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;

        let xdata_rva = next_rva;
        build_unwind_tables(
            arch,
            text_rva,
            xdata_rva,
            &unwind_entries,
            &arm64_scopes,
            &mut pdata_bytes,
            &mut xdata_bytes,
        )
        .map_err(ExportError::PeEmit)?;
        let xdata_size = u32::try_from(xdata_bytes.len())
            .map_err(|cause| ExportError::PeEmit(PeEmitError::Integer { what: ".xdata size", cause }))?;
        let xdata_raw_size = align_up_u32(xdata_size, FILE_ALIGNMENT).map_err(ExportError::PeEmit)?;
        let xdata_file_ptr = next_file;

        *sections.get_mut(sec_cursor).ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))? = PlannedSection {
            name: *b".pdata\0\0",
            virtual_size: pdata_size,
            virtual_address: pdata_rva,
            size_of_raw_data: pdata_raw_size,
            pointer_to_raw_data: pdata_file_ptr,
            characteristics: IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ,
        };
        sec_cursor += 1;
        *sections.get_mut(sec_cursor).ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))? = PlannedSection {
            name: *b".xdata\0\0",
            virtual_size: xdata_size,
            virtual_address: xdata_rva,
            size_of_raw_data: xdata_raw_size,
            pointer_to_raw_data: xdata_file_ptr,
            characteristics: IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ,
        };
        sec_cursor += 1;

        next_rva = next_rva
            .checked_add(align_up_u32(xdata_size, SECTION_ALIGNMENT).map_err(ExportError::PeEmit)?)
            .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
        next_file = next_file
            .checked_add(xdata_raw_size)
            .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
    }

    // 7. `.reloc` (`IMAGE_REL_BASED_DIR64` base relocations for ASLR)
    let mut reloc_bytes = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
    let mut reloc_rva: u32 = 0;
    let mut reloc_size: u32 = 0;
    if has_reloc {
        reloc_rva = next_rva;
        build_base_relocs(&relocs, text_rva, rdata_rva, data_rva, &mut reloc_bytes).map_err(ExportError::PeEmit)?;
        reloc_size = u32::try_from(reloc_bytes.len())
            .map_err(|cause| ExportError::PeEmit(PeEmitError::Integer { what: ".reloc size", cause }))?;
        let reloc_raw_size = align_up_u32(reloc_size, FILE_ALIGNMENT).map_err(ExportError::PeEmit)?;
        *sections.get_mut(sec_cursor).ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))? = PlannedSection {
            name: *b".reloc\0\0",
            virtual_size: reloc_size,
            virtual_address: reloc_rva,
            size_of_raw_data: reloc_raw_size,
            pointer_to_raw_data: next_file,
            characteristics: IMAGE_SCN_CNT_INITIALIZED_DATA | IMAGE_SCN_MEM_READ | IMAGE_SCN_MEM_DISCARDABLE,
        };
        sec_cursor += 1;
        next_rva = next_rva
            .checked_add(align_up_u32(reloc_size, SECTION_ALIGNMENT).map_err(ExportError::PeEmit)?)
            .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
        next_file = next_file
            .checked_add(reloc_raw_size)
            .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
    }

    let size_of_image = checked_image_size(next_rva).map_err(ExportError::PeEmit)?;
    // Emit `.text` in parallel now that every `.idata` IAT slot RVA is known.
    let mut text_buf = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
    text_buf.try_resize(text_len_usize, 0)
        .map_err(|cause| ExportError::PeEmit(PeEmitError::Alloc(cause)))?;
    let t_reloc_emit = runner.now_ns();
    let overrides_slice = has_idata.then_some(got_overrides.as_slice());
    text_plan.emit_into_par_with_got(
        members,
        &laid.imports,
        overrides_slice,
        text_buf.as_mut_slice(),
        runner,
    )?;
    runtime.bind_calls(text_buf.as_mut_slice(), laid.text_at, &laid.imports, &got_overrides)?;
    let direct_reloc_ns = runner.now_ns().saturating_sub(t_reloc_emit);
    times.reloc_ns = times.reloc_ns.saturating_add(direct_reloc_ns);
    times.aot_parallel_mmap_atoms = usize_to_u64(text_plan.unique_atom_count());

    let entry_rva = match entry_offset {
        Some(off) => text_rva
            .checked_add(off)
            .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?,
        None => 0,
    };

    let mut size_of_init_data: u32 = 0;
    let sections = sections.get(..sec_cursor).ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
    for sec in sections {
        if sec.characteristics & IMAGE_SCN_CNT_INITIALIZED_DATA != 0 {
            size_of_init_data = size_of_init_data.checked_add(sec.size_of_raw_data)
                .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
        }
    }

    let total_file_usize = usize::try_from(next_file)
        .map_err(|cause| ExportError::PeEmit(PeEmitError::Integer { what: "file size", cause }))?;
    let mut header = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
    header.try_reserve_exact(raw_headers_end)
        .map_err(|cause| ExportError::PeEmit(PeEmitError::Alloc(cause)))?;
    let out = &mut *header;

    out.extend_from_slice(&DOS_STUB);
    bytes::u32(out, PE_SIGNATURE);

    let mut file_chars = IMAGE_FILE_EXECUTABLE_IMAGE | IMAGE_FILE_LARGE_ADDRESS_AWARE;
    if kind == PeKind::Dll {
        file_chars |= IMAGE_FILE_DLL;
    }
    bytes::u16(out, arch.machine());
    bytes::u16(out, section_count);
    bytes::u32(out, 0); // Deterministic TimeDateStamp = 0
    bytes::u32(out, 0); // PointerToSymbolTable
    bytes::u32(out, 0); // NumberOfSymbols
    bytes::u16(
        out,
        u16::try_from(OPTIONAL_HEADER_LEN)
            .map_err(|cause| ExportError::PeEmit(PeEmitError::Integer { what: "optional header size", cause }))?,
    );
    bytes::u16(out, file_chars);

    let opt_start = out.len();
    bytes::u16(out, PE32_PLUS_MAGIC);
    bytes::u8(out, 14);
    bytes::u8(out, 0);
    bytes::u32(out, text_raw_size);
    bytes::u32(out, size_of_init_data);
    bytes::u32(out, bss_size);
    bytes::u32(out, entry_rva);
    bytes::u32(out, text_rva);
    bytes::u64(out, image_base);
    bytes::u32(out, SECTION_ALIGNMENT);
    bytes::u32(out, FILE_ALIGNMENT);
    bytes::u16(out, 6);
    bytes::u16(out, 0);
    bytes::u16(out, 0);
    bytes::u16(out, 0);
    bytes::u16(out, 6);
    bytes::u16(out, 0);
    bytes::u32(out, 0);
    bytes::u32(out, size_of_image);
    bytes::u32(out, size_of_headers);
    let checksum_offset = out.len();
    bytes::u32(out, 0); // CheckSum patched after full image emission
    bytes::u16(out, PeSubsystem::WindowsCui.to_u16());
    bytes::u16(out, DEFAULT_DLL_CHARACTERISTICS);
    bytes::u64(out, kind.stack_reserve(arch));
    bytes::u64(out, 0x1000);
    bytes::u64(out, 0x0010_0000);
    bytes::u64(out, 0x1000);
    bytes::u32(out, 0);
    bytes::u32(out, NUM_DATA_DIRECTORIES_U32);

    let tls = if let Some(rva) = text_plan.windows_tls_directory_rva() {
        (u32::try_from(rva).map_err(|_| ExportError::PeEmit(PeEmitError::ImageTooLarge))?, 40)
    } else {
        (0, 0)
    };
    write_data_directories(
        out,
        (edata_rva, edata_size),
        (idt_rva, idt_size),
        (pdata_rva, pdata_size),
        (reloc_rva, reloc_size),
        (debug_rva, DEBUG_DIRECTORY_SIZE),
        tls,
        (iat_rva, iat_size),
    );
    if out.len() - opt_start != OPTIONAL_HEADER_LEN || checksum_offset - opt_start != CHECKSUM_OPT_OFFSET {
        return Err(ExportError::PeEmit(PeEmitError::ImageTooLarge));
    }

    for sec in sections {
        out.extend_from_slice(&sec.name);
        bytes::u32(out, sec.virtual_size);
        bytes::u32(out, sec.virtual_address);
        bytes::u32(out, sec.size_of_raw_data);
        bytes::u32(out, sec.pointer_to_raw_data);
        bytes::u32(out, 0);
        bytes::u32(out, 0);
        bytes::u16(out, 0);
        bytes::u16(out, 0);
        bytes::u32(out, sec.characteristics);
    }
    let headers_len = usize::try_from(size_of_headers)
        .map_err(|cause| ExportError::PeEmit(PeEmitError::Integer { what: "aligned header size", cause }))?;
    if header.len() > headers_len {
        return Err(ExportError::PeEmit(PeEmitError::ImageTooLarge));
    }

    // Payloads in exact section order. Hash with zero GUID and checksum to avoid self-reference.
    let payloads = [
        Some(build_id.as_slice()),
        Some(text_buf.as_slice()),
        has_rdata.then_some(rdata_buf.as_slice()),
        has_data.then_some(data_buf.as_slice()),
        has_idata.then_some(idata_bytes.as_slice()),
        has_edata.then_some(edata_bytes.as_slice()),
        has_unwind.then_some(pdata_bytes.as_slice()),
        has_unwind.then_some(xdata_bytes.as_slice()),
        has_reloc.then_some(reloc_bytes.as_slice()),
    ];
    let mut regions: [(usize, &[u8]); 9] = [(0, &[]); 9];
    for (region, (section, payload)) in regions
        .iter_mut()
        .zip(sections.iter().zip(payloads.into_iter().flatten()))
    {
        let at = usize::try_from(section.pointer_to_raw_data)
            .map_err(|cause| ExportError::PeEmit(PeEmitError::Integer { what: "section file offset", cause }))?;
        let cap = usize::try_from(section.size_of_raw_data)
            .map_err(|cause| ExportError::PeEmit(PeEmitError::Integer { what: "section raw size", cause }))?;
        let end = at
            .checked_add(payload.len())
            .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
        if payload.len() > cap || end > total_file_usize {
            return Err(ExportError::PeEmit(PeEmitError::ImageTooLarge));
        }
        *region = (at, payload);
    }

    // Deterministic 16-byte image identity over seed + headers + all emitted section payloads.
    let mut id_hasher = Hasher::new(PE_IDENTITY_DOMAIN);
    id_hasher.update(seed);
    id_hasher.update(header.as_slice());
    for (_, payload) in regions {
        if !payload.is_empty() {
            id_hasher.update(payload);
        }
    }
    let full_id = id_hasher.finish().0;
    let mut identity = [0; 16];
    identity.copy_from_slice(full_id.get(..16).ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?);

    let unwind_count = u32::try_from(unwind_entries.len())
        .map_err(|cause| ExportError::PeEmit(PeEmitError::Integer { what: "unwind entry count", cause }))?;

    let emitted = sink.emit(total_file_usize, |out| {
        times.aot_io_backend = out.backend();
        out.copy(0, &header, runner)?;
        for (at, payload) in regions {
            if !payload.is_empty() {
                out.copy(usize_to_u64(at), payload, runner)?;
            }
        }
        out.copy(u64::from(debug_file) + 32, &identity, runner)?;
        let mut sum = 0;
        let mut scratch = [0u8; 16 << 10];
        for start in (0..total_file_usize).step_by(scratch.len()) {
            let count = scratch.len().min(total_file_usize - start);
            let block = scratch.get_mut(..count)
                .ok_or(ExportError::PeEmit(PeEmitError::ImageTooLarge))?;
            out.read(usize_to_u64(start), block)?;
            sum = checksum_words(sum, block, start, checksum_offset);
        }
        let checksum = finish_checksum(sum, total_file_usize).ok_or(ExportError::TooLarge {
            what: "PE32+ checksum",
            len: u64::from(next_file),
        })?;
        out.copy(usize_to_u64(checksum_offset), &checksum.to_le_bytes(), runner)?;
        times.aot_full_relink_count = 1;
        Ok::<_, EmitError<S::Error>>((unwind_count, identity))
    });
    times.write_ns = runner.now_ns().saturating_sub(t_write).saturating_sub(direct_reloc_ns);
    Ok(emitted)
}

// ---- Pure Internal Helpers (0 `as` casts, 0 `core::fmt`) ----

// A qualified link_name can also reach the writer without a raw-dylib
// declaration. Apply the same basename restriction to the final loader name.
fn validate_import_dll_name(dll: &str) -> Result<(), PeEmitError> {
    validate_ascii_cstr(dll, PeEmitError::EmptyImportDllName)?;
    if matches!(dll, "." | "..") || dll.bytes().any(|b| matches!(b, b'\\' | b'/' | b':' | b'!')) {
        return Err(PeEmitError::ImportDllPath);
    }
    Ok(())
}

fn validate_ascii_cstr(s: &str, empty_err: PeEmitError) -> Result<(), PeEmitError> {
    if s.is_empty() {
        return Err(empty_err);
    }
    for &b in s.as_bytes() {
        if b == 0 || !b.is_ascii() {
            return Err(PeEmitError::InvalidAsciiString);
        }
    }
    Ok(())
}

fn checked_image_size(end_rva: u32) -> Result<u32, PeEmitError> {
    if end_rva > MAX_IMAGE_SIZE {
        return Err(PeEmitError::ImageTooLarge);
    }
    Ok(end_rva)
}

fn align_up_u32(val: u32, align: u32) -> Result<u32, PeEmitError> {
    align_up_u32_opt(val, align).ok_or(PeEmitError::ImageTooLarge)
}

fn align_up_u32_opt(val: u32, align: u32) -> Option<u32> {
    if !align.is_power_of_two() {
        return None;
    }
    let mask = align - 1;
    val.checked_add(mask).map(|v| v & !mask)
}

fn align_up_usize(val: usize, align: usize) -> Result<usize, PeEmitError> {
    if !align.is_power_of_two() {
        return Err(PeEmitError::ImageTooLarge);
    }
    let mask = align - 1;
    val.checked_add(mask)
        .map(|v| v & !mask)
        .ok_or(PeEmitError::ImageTooLarge)
}

fn add_u32(a: u32, b: u32, what: &'static str) -> Result<u32, PeVerifyError> {
    a.checked_add(b).ok_or(PeVerifyError::Bounds { what, at: a })
}

fn read_u16(file: &[u8], at: u32, what: &'static str) -> Result<u16, PeVerifyError> {
    let off = usize::try_from(at).map_err(|cause| PeVerifyError::Integer { what, at, cause })?;
    bytes::rd_u16(file, off).ok_or(PeVerifyError::Bounds { what, at })
}

fn read_u32(file: &[u8], at: u32, what: &'static str) -> Result<u32, PeVerifyError> {
    let off = usize::try_from(at).map_err(|cause| PeVerifyError::Integer { what, at, cause })?;
    bytes::rd_u32(file, off).ok_or(PeVerifyError::Bounds { what, at })
}

fn read_u64(file: &[u8], at: u32, what: &'static str) -> Result<u64, PeVerifyError> {
    let off = usize::try_from(at).map_err(|cause| PeVerifyError::Integer { what, at, cause })?;
    bytes::rd_u64(file, off).ok_or(PeVerifyError::Bounds { what, at })
}

fn find_section_for_rva_range(secs: &[VerifiedSection], rva: u32, len: u32) -> Option<VerifiedSection> {
    let end = rva.checked_add(len)?;
    for &sec in secs {
        let sec_span = sec.virtual_span()?;
        let sec_end = sec.virtual_address.checked_add(sec_span)?;
        if rva >= sec.virtual_address && end <= sec_end {
            return Some(sec);
        }
    }
    None
}

fn rva_range_to_file_offset(secs: &[VerifiedSection], rva: u32, len: u32) -> Option<u32> {
    let sec = find_section_for_rva_range(secs, rva, len)?;
    let rel = rva.checked_sub(sec.virtual_address)?;
    let rel_end = rel.checked_add(len)?;
    if rel_end > sec.size_of_raw_data.min(sec.virtual_size) {
        return None;
    }
    sec.pointer_to_raw_data.checked_add(rel)
}

fn read_ascii_cstr_at_rva<'a>(
    file: &'a [u8], secs: &[VerifiedSection], rva: u32, budget: &mut usize,
) -> Option<&'a [u8]> {
    let sec = find_section_for_rva_range(secs, rva, 1)?;
    let rel = rva.checked_sub(sec.virtual_address)?;
    let initialized = sec.size_of_raw_data.min(sec.virtual_size);
    if rel >= initialized {
        return None;
    }
    let Ok(start) = usize::try_from(sec.pointer_to_raw_data.checked_add(rel)?) else { return None };
    let Ok(limit) = usize::try_from(sec.pointer_to_raw_data.checked_add(initialized)?) else {
        return None;
    };
    let slice = file.get(start..limit)?;
    let nul = slice.iter().take(*budget).position(|&b| b == 0)?;
    *budget -= nul + 1;
    let s = slice.get(..nul)?;
    for &b in s {
        if !b.is_ascii() {
            return None;
        }
    }
    Some(s)
}

#[cfg(test)]
mod tests {
    use blaze_own::Erased;
    use blaze_own::testing::{Counting, TestHeap};

    use super::{
        CHECKSUM_OPT_OFFSET, COFF_HEADER_LEN, DEFAULT_DLL_CHARACTERISTICS, DEFAULT_DLL_IMAGE_BASE,
        DEFAULT_EXE_IMAGE_BASE, DOS_HEADER_AND_STUB_LEN, DropWith, ExportError, FILE_ALIGNMENT,
        IMAGE_SCN_MEM_READ, LinearGuard, OPTIONAL_HEADER_LEN, PE_SIG_LEN, PeArch, PeBaseReloc,
        PeExportSymbol, PeExports, PeImportDll, PeImportSymbol, PeKind, PeSectionKind, PeSpec,
        PeSubsystem, PeUnwindEntry, PeVerifyError, SECTION_ALIGNMENT, SECTION_HEADER_LEN, Vec,
        VerifiedSection, align_up_u32_opt, align_up_usize, bytes, classify_windows_import,
        compute_pe_checksum, emit_pe32plus, iat_slot_rva, rva_range_to_file_offset, verify_pe32plus,
    };

    #[track_caller]
    fn ok<T, E: core::fmt::Debug>(r: Result<T, E>, operation: &'static str) -> T {
        match r {
            Ok(v) => v,
            Err(error) => panic!("{operation} failed: {error:?}"),
        }
    }

    #[test]
    fn entry_and_directory_ranges_exclude_file_padding() {
        assert!(PeArch::Aarch64.valid_entry(4, 8));
        assert!(!PeArch::Aarch64.valid_entry(1, 8));
        assert!(!PeArch::Aarch64.valid_entry(4, 7));
        assert!(PeArch::X86_64.valid_entry(6, 7));
        let sections = [VerifiedSection {
            virtual_address: SECTION_ALIGNMENT,
            virtual_size: 7,
            size_of_raw_data: FILE_ALIGNMENT,
            pointer_to_raw_data: FILE_ALIGNMENT,
            characteristics: IMAGE_SCN_MEM_READ,
        }];
        assert_eq!(rva_range_to_file_offset(&sections, SECTION_ALIGNMENT, 7), Some(FILE_ALIGNMENT));
        assert_eq!(rva_range_to_file_offset(&sections, SECTION_ALIGNMENT, 8), None);
    }

    #[test]
    fn pe_alignment_rejects_invalid_masks_and_overflow() {
        assert_eq!(align_up_u32_opt(7, 0), None);
        assert_eq!(align_up_u32_opt(7, 3), None);
        assert_eq!(align_up_u32_opt(u32::MAX, 2), None);
        assert_eq!(align_up_u32_opt(7, 4), Some(8));
        assert!(align_up_usize(7, 0).is_err());
        assert!(align_up_usize(7, 3).is_err());
        assert!(align_up_usize(usize::MAX, 2).is_err());
    }

    #[test]
    fn pe_imports_require_strong_symbols_and_nonempty_explicit_names() {
        let import = crate::layout::Import {
            symbol: blaze_code::record::Symbol([0; 32]), name: "a.dll!f", weak: false,
        };
        let Ok(parts) = validated_windows_import(import) else {
            panic!("failed to classify a.dll!f");
        };
        assert_eq!(parts, ("a.dll", "f"));
        assert!(matches!(validated_windows_import(crate::layout::Import { weak: true, ..import }),
            Err(ExportError::UnsupportedPlatform)));
        for name in ["", "!f", "a.dll!", "../a.dll!f"] {
            assert!(validated_windows_import(crate::layout::Import { name, ..import }).is_err());
        }
    }

    #[test]
    fn mapped_image_size_includes_the_last_aligned_section() {
        assert_eq!(checked_image_size(0x8000_0000), Ok(0x8000_0000));
        assert_eq!(checked_image_size(0x8000_0000 + SECTION_ALIGNMENT), Err(PeEmitError::ImageTooLarge));
    }

    #[test]
    fn windows_system_imports_resolve_without_an_import_archive() {
        for (library, symbol, dll) in [
            ("KeRnEl32", "GetLastError", "kernel32.dll"),
            ("user32", "GetSystemMetrics", "user32.dll"),
            ("user32", "RegisterClassExW", "user32.dll"),
            ("shell32", "CommandLineToArgvW", "shell32.dll"),
            ("ole32", "CoTaskMemFree", "ole32.dll"),
            ("advapi32", "OpenProcessToken", "advapi32.dll"),
            ("crypt32", "CryptStringToBinaryW", "crypt32.dll"),
            ("bcrypt", "BCryptGenRandom", "bcrypt.dll"),
            ("mswsock", "AcceptEx", "mswsock.dll"),
            ("ws2_32", "htons", "ws2_32.dll"),
            ("ntdll", "RtlUnwindEx", "ntdll.dll"),
            ("synchronization", "WaitOnAddress", "api-ms-win-core-synch-l1-2-0.dll"),
            ("userenv", "CreateEnvironmentBlock", "userenv.dll"),
        ] {
            assert!(is_windows_system_library(library));
            assert_eq!(classify_windows_import(symbol), (dll, symbol));
        }
        for other in ["", "custom", "user32.lib", "user32.dll", "../user32", r"C:\sdk\kernel32", "msvcrt", "libcmt"] {
            assert!(!is_windows_system_library(other));
        }
        assert_eq!(classify_windows_import("user32.dll!GetSystemMetrics"), ("user32.dll", "GetSystemMetrics"));
        assert_eq!(classify_windows_import("other.dll!GetSystemMetrics"), ("other.dll", "GetSystemMetrics"));
        for qualified in ["../user32.dll!GetSystemMetrics", r"C:\sdk\user32.dll!GetSystemMetrics"] {
            let (dll, _) = classify_windows_import(qualified);
            assert_eq!(validate_import_dll_name(dll), Err(PeEmitError::ImportDllPath));
        }
    }

    #[test]
    fn windows_runtime_imports_use_the_loader_names() {
        assert_eq!(classify_windows_import("hypotf"), ("ucrtbase.dll", "_hypotf"));
        for name in ["_hypot", "_hypotf", "expm1f", "log1p", "asinhf", "acosh", "tgamma", "erff", "erfcf"] {
            assert_eq!(classify_windows_import(name), ("ucrtbase.dll", name));
        }
        assert_eq!(classify_windows_import("ProcessPrng"), ("bcryptprimitives.dll", "ProcessPrng"));
        assert_eq!(classify_windows_import("RegisterWaitForSingleObject"), ("kernel32.dll", "RegisterWaitForSingleObject"));
        assert_eq!(classify_windows_import("RegOpenKeyExW"), ("advapi32.dll", "RegOpenKeyExW"));
        assert_eq!(classify_windows_import("GetHostNameW"), ("ws2_32.dll", "GetHostNameW"));
        assert_eq!(classify_windows_import("atexit"), ("ucrtbase.dll", "_crt_atexit"));
        assert_eq!(classify_windows_import("other.dll!atexit"), ("other.dll", "atexit"));
        for name in ["WaitOnAddress", "WakeByAddressSingle", "WakeByAddressAll"] {
            assert_eq!(classify_windows_import(name), ("api-ms-win-core-synch-l1-2-0.dll", name));
        }
    }

    const K32_SYMS: [PeImportSymbol<'static>; 2] = [
        PeImportSymbol::ByName { hint: 0, name: "ExitProcess" },
        PeImportSymbol::ByName { hint: 1, name: "WriteFile" },
    ];
    const NTDLL_SYMS: [PeImportSymbol<'static>; 2] = [
        PeImportSymbol::ByName { hint: 0, name: "NtTerminateProcess" },
        PeImportSymbol::ByOrdinal { ordinal: 42 },
    ];

    fn sample_imports() -> [PeImportDll<'static>; 2] {
        [
            PeImportDll { dll_name: "kernel32.dll", symbols: &K32_SYMS },
            PeImportDll { dll_name: "ntdll.dll", symbols: &NTDLL_SYMS },
        ]
    }

    #[test]
    fn pe32plus_x86_64_exe_roundtrip_and_determinism() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            // Minimal x86_64 code (sub rsp, 0x28; xor ecx, ecx; ret; padding)
            let text: [u8; 16] = [
                0x48, 0x83, 0xEC, 0x28, 0x31, 0xC9, 0x48, 0x83,
                0xC4, 0x28, 0xC3, 0x90, 0x90, 0x90, 0x90, 0x90,
            ];
            // .rdata holding a 64-bit pointer subject to ASLR base relocation at offset 0
            let mut rdata = [0u8; 16];
            rdata[0..8].copy_from_slice(&(DEFAULT_EXE_IMAGE_BASE + 0x1000).to_le_bytes());
            // .data holding a 64-bit pointer subject to ASLR base relocation at offset 8
            let mut data = [0u8; 24];
            data[8..16].copy_from_slice(&(DEFAULT_EXE_IMAGE_BASE + 0x2000).to_le_bytes());

            let imports = sample_imports();
            let unwind = [PeUnwindEntry { begin_offset: 0, end_offset: 11, prolog_size: 4 }];
            let relocs = [
                PeBaseReloc { section: PeSectionKind::Data, offset: 8 },
                PeBaseReloc { section: PeSectionKind::Rdata, offset: 0 },
            ];

            let spec = PeSpec {
                arch: PeArch::X86_64,
                kind: PeKind::Executable,
                subsystem: PeSubsystem::WindowsCui,
                image_base: 0,
                entry_offset: Some(0),
                text: &text,
                rdata: &rdata,
                data: &data,
                bss_size: 64,
                imports: &imports,
                exports: None,
                unwind: &unwind,
                relocs: &relocs,
            };

            let mut pe1 = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
            let mut pe2 = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
            let sum1 = ok(emit_pe32plus(&spec, &mut pe1), "emit x86_64 exe #1");
            let sum2 = ok(emit_pe32plus(&spec, &mut pe2), "emit x86_64 exe #2");

            // Byte-determinism across runs
            assert!(sum1 == sum2);
            assert!(pe1.as_slice() == pe2.as_slice());

            // Structural verification
            let facts = ok(verify_pe32plus(&pe1), "verify x86_64 exe");
            assert!(facts.arch == PeArch::X86_64);
            assert!(!facts.is_dll);
            assert!(facts.subsystem == PeSubsystem::WindowsCui);
            assert!(facts.image_base == DEFAULT_EXE_IMAGE_BASE);
            assert!(facts.timestamp == 0);
            assert!(facts.dll_characteristics == DEFAULT_DLL_CHARACTERISTICS);
            assert!(facts.checksum == sum1.checksum);
            assert!(facts.import_dll_count == 2);
            assert!(facts.import_symbol_count == 4);
            assert!(facts.export_count == 0);
            assert!(facts.unwind_count == 1);
            assert!(facts.reloc_block_count == 2); // .rdata and .data live on distinct 4 KiB pages
            assert!(facts.reloc_dir64_count == 2);

            // IAT slot helper matches layout: kernel32 has 2 syms + null => ntdll starts at slot 3
            assert!(iat_slot_rva(&sum1, &imports, 0, 0) == Some(sum1.iat_rva));
            assert!(iat_slot_rva(&sum1, &imports, 0, 1) == Some(sum1.iat_rva + 8));
            assert!(iat_slot_rva(&sum1, &imports, 1, 0) == Some(sum1.iat_rva + 24));
            assert!(iat_slot_rva(&sum1, &imports, 1, 1) == Some(sum1.iat_rva + 32));
        }
        counting.assert_empty();
    }

    #[test]
    fn pe32plus_aarch64_exe_and_dll_with_exports_and_relocs() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            // Two 4-byte aligned ARM64 functions (mov w0, #0; ret | mov w0, #42; ret)
            let mut text = [0u8; 16];
            text[0..4].copy_from_slice(&0x5280_0000u32.to_le_bytes());
            text[4..8].copy_from_slice(&0xD65F_03C0u32.to_le_bytes());
            text[8..12].copy_from_slice(&0x5280_0540u32.to_le_bytes());
            text[12..16].copy_from_slice(&0xD65F_03C0u32.to_le_bytes());

            let mut rdata = [0u8; 16];
            rdata[0..8].copy_from_slice(&(DEFAULT_DLL_IMAGE_BASE + 0x1000).to_le_bytes());
            rdata[8..16].copy_from_slice(&(DEFAULT_DLL_IMAGE_BASE + 0x1008).to_le_bytes());

            let imports = sample_imports();
            // Intentionally unsorted exports to verify deterministic ASCII sorting
            let export_syms = [
                PeExportSymbol { name: "zeta_fn", section: PeSectionKind::Text, offset: 8 },
                PeExportSymbol { name: "alpha_fn", section: PeSectionKind::Text, offset: 0 },
                PeExportSymbol { name: "mid_data", section: PeSectionKind::Rdata, offset: 0 },
            ];
            let exports = PeExports {
                dll_name: "blaze_demo.dll",
                ordinal_base: 1,
                symbols: &export_syms,
            };
            let unwind = [
                PeUnwindEntry { begin_offset: 8, end_offset: 16, prolog_size: 0 },
                PeUnwindEntry { begin_offset: 0, end_offset: 8, prolog_size: 0 },
            ];
            let relocs = [
                PeBaseReloc { section: PeSectionKind::Rdata, offset: 8 },
                PeBaseReloc { section: PeSectionKind::Rdata, offset: 0 },
            ];

            let dll_spec = PeSpec {
                arch: PeArch::Aarch64,
                kind: PeKind::Dll,
                subsystem: PeSubsystem::WindowsCui,
                image_base: 0,
                entry_offset: Some(0),
                text: &text,
                rdata: &rdata,
                data: &[],
                bss_size: 0,
                imports: &imports,
                exports: Some(exports),
                unwind: &unwind,
                relocs: &relocs,
            };

            let mut dll1 = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
            let mut dll2 = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
            let sum1 = ok(emit_pe32plus(&dll_spec, &mut dll1), "emit aarch64 dll #1");
            let sum2 = ok(emit_pe32plus(&dll_spec, &mut dll2), "emit aarch64 dll #2");
            assert!(sum1 == sum2);
            assert!(dll1.as_slice() == dll2.as_slice());

            let facts = ok(verify_pe32plus(&dll1), "verify aarch64 dll");
            assert!(facts.arch == PeArch::Aarch64);
            assert!(facts.is_dll);
            assert!(facts.image_base == DEFAULT_DLL_IMAGE_BASE);
            assert!(facts.timestamp == 0);
            assert!(facts.dll_characteristics == DEFAULT_DLL_CHARACTERISTICS);
            assert!(facts.import_dll_count == 2);
            assert!(facts.import_symbol_count == 4);
            assert!(facts.export_count == 3);
            assert!(facts.unwind_count == 2);
            assert!(facts.reloc_block_count == 1); // Both relocs on same .rdata page
            assert!(facts.reloc_dir64_count == 2);

            // Also verify an ARM64 EXE without exports
            let exe_spec = PeSpec {
                arch: PeArch::Aarch64,
                kind: PeKind::Executable,
                subsystem: PeSubsystem::WindowsCui,
                image_base: 0,
                entry_offset: Some(0),
                text: &text,
                rdata: &rdata,
                data: &[],
                bss_size: 0,
                imports: &imports,
                exports: None,
                unwind: &unwind,
                relocs: &relocs,
            };
            let mut exe = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
            let _ = ok(emit_pe32plus(&exe_spec, &mut exe), "emit aarch64 exe");
            let exe_facts = ok(verify_pe32plus(&exe), "verify aarch64 exe");
            let opt = DOS_HEADER_AND_STUB_LEN + PE_SIG_LEN + COFF_HEADER_LEN;
            assert_eq!(bytes::get64(&exe, opt + 72), 16 << 20);
            assert_eq!(bytes::get64(&exe, opt + 80), 4096);
            assert_eq!(bytes::get64(&dll1, opt + 72), 1 << 20);
            assert!(exe_facts.arch == PeArch::Aarch64);
            assert!(!exe_facts.is_dll);
            assert!(exe_facts.export_count == 0);
            assert!(exe_facts.unwind_count == 2);
            assert!(exe_facts.reloc_dir64_count == 2);
        }
        counting.assert_empty();
    }

    #[test]
    fn pe32plus_planted_bug_controls() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let text = [0xC3u8; 8];
            let rdata = [0u8; 16];
            let imports = sample_imports();
            let relocs = [PeBaseReloc { section: PeSectionKind::Rdata, offset: 0 }];
            let spec = PeSpec {
                arch: PeArch::X86_64,
                kind: PeKind::Executable,
                subsystem: PeSubsystem::WindowsCui,
                image_base: 0,
                entry_offset: Some(0),
                text: &text,
                rdata: &rdata,
                data: &[],
                bss_size: 0,
                imports: &imports,
                exports: None,
                unwind: &[],
                relocs: &relocs,
            };

            let mut good = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
            let summary = ok(emit_pe32plus(&spec, &mut good), "emit good PE");
            assert!(verify_pe32plus(&good).is_ok());

            // Control 1: Bad DOS magic
            let mut bad_magic = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
            bad_magic.extend_from_slice(&good);
            bad_magic[0] = b'X';
            assert!(matches!(
                verify_pe32plus(&bad_magic),
                Err(PeVerifyError::Field { what: "dos.e_magic", .. })
            ));

            // Control 2: Unaligned section VirtualAddress
            let mut bad_align = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
            bad_align.extend_from_slice(&good);
            let sec0_va_off = DOS_HEADER_AND_STUB_LEN + PE_SIG_LEN + COFF_HEADER_LEN + OPTIONAL_HEADER_LEN + 12;
            bytes::set32(&mut bad_align, sec0_va_off, 0x1004);
            assert!(matches!(
                verify_pe32plus(&bad_align),
                Err(PeVerifyError::Align { what: "section.virtual_address", .. })
            ));

            // Control 3: Corrupted base relocation entry type (unsupported type 0xF) with recomputed checksum
            let mut bad_reloc = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
            bad_reloc.extend_from_slice(&good);
            // Locate .reloc raw offset from last section header
            let last_sec_off = DOS_HEADER_AND_STUB_LEN
                + PE_SIG_LEN
                + COFF_HEADER_LEN
                + OPTIONAL_HEADER_LEN
                + usize::from(summary.section_count - 1) * SECTION_HEADER_LEN;
            let Ok(reloc_raw) = usize::try_from(bytes::get32(&bad_reloc, last_sec_off + 20)) else {
                panic!(".reloc file offset does not fit usize");
            };
            // Corrupt first relocation entry (offset +8 inside block) to type 0xF
            bad_reloc[reloc_raw + 8] = 0x00;
            bad_reloc[reloc_raw + 9] = 0xF0;
            let csum_off = DOS_HEADER_AND_STUB_LEN + PE_SIG_LEN + COFF_HEADER_LEN + CHECKSUM_OPT_OFFSET;
            let Some(new_csum) = compute_pe_checksum(&bad_reloc, csum_off) else {
                panic!("failed to recompute checksum after corrupting .reloc");
            };
            bytes::set32(&mut bad_reloc, csum_off, new_csum);
            assert!(matches!(
                verify_pe32plus(&bad_reloc),
                Err(PeVerifyError::InvalidReloc { what: "unsupported_reloc_entry_type", .. })
            ));

            // Control 4: Corrupted checksum caught by verify_pe32plus
            let mut bad_csum = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
            bad_csum.extend_from_slice(&good);
            bytes::set32(&mut bad_csum, csum_off, summary.checksum ^ 1);
            assert!(matches!(
                verify_pe32plus(&bad_csum),
                Err(PeVerifyError::BadChecksum { .. })
            ));

            // Control 5: Mutated IAT without matching ILT caught by verify_pe32plus
            let mut bad_iat = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
            bad_iat.extend_from_slice(&good);
            // .idata is section index 2 (.text=0, .rdata=1, .idata=2)
            let idata_sec_off = DOS_HEADER_AND_STUB_LEN
                + PE_SIG_LEN
                + COFF_HEADER_LEN
                + OPTIONAL_HEADER_LEN
                + 2 * SECTION_HEADER_LEN;
            let Ok(idata_raw) = usize::try_from(bytes::get32(&bad_iat, idata_sec_off + 20)) else {
                panic!(".idata file offset does not fit usize");
            };
            bad_iat[idata_raw] ^= 0xFF;
            let Some(new_csum2) = compute_pe_checksum(&bad_iat, csum_off) else {
                panic!("failed to recompute checksum after corrupting the IAT");
            };
            bytes::set32(&mut bad_iat, csum_off, new_csum2);
            assert!(matches!(
                verify_pe32plus(&bad_iat),
                Err(PeVerifyError::InvalidImport { what: "ilt_iat_mismatch", .. })
            ));
        }
        counting.assert_empty();
    }

    fn arm64_framed_main() -> [u8; 24] {
        use blaze_code::a64::{self, Reg};
        let mut code = [0; 24];
        bytes::set32(&mut code, 0, a64::STP_FP_LR);
        bytes::set32(&mut code, 4, a64::MOV_FP_SP);
        bytes::set32(&mut code, 8, 0x5280_0540); // mov w0, #42
        bytes::set32(&mut code, 12, a64::mov_sp(Reg::SP, Reg::FP));
        bytes::set32(&mut code, 16, a64::LDP_FP_LR);
        bytes::set32(&mut code, 20, a64::RET);
        code
    }

    fn check_arm64_tables(code: &[u8], check: impl FnOnce(&[u8], &[u8])) {
        check_arm64_saved_tables(code, Arm64Saves::Pairs(0), check);
    }

    fn check_arm64_saved_tables(code: &[u8], saves: Arm64Saves, check: impl FnOnce(&[u8], &[u8])) {
        assert!(Arm64Unwind::canonical(code, saves));
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let mut rows = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
            let mut scopes = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
            let mut pdata = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
            let mut xdata = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
            ok(Arm64Unwind::plan_frame(code, saves, 0x40, None, &mut rows, &mut scopes), "plan ARM64 frame");
            ok(build_unwind_tables(PeArch::Aarch64, 0x1000, 0x200000, &rows, &scopes, &mut pdata, &mut xdata),
                "write ARM64 frame");
            let mut verified = 0u32;
            let mut previous: &[u8] = &[];
            for entry in pdata.chunks_exact(8) {
                assert_eq!(bytes::get32(entry, 0), 0x1040 + verified);
                let offset = u32_to_usize(bytes::get32(entry, 4) - 0x200000);
                let frame = verify_arm64_xdata(&xdata[offset..], previous).expect("valid ARM64 xdata");
                verified += frame.words * 4;
                previous = frame.recipe;
            }
            assert_eq!(u32_to_usize(verified), code.len());
            check(&pdata, &xdata);
        }
        counting.assert_empty();
    }

    #[test]
    fn windows_arm64_loader_cannot_overwrite_unwind_data_through_imports() {
        let sections = [VerifiedSection {
            virtual_address: 0x5000, pointer_to_raw_data: 0, virtual_size: 80,
            size_of_raw_data: 80, characteristics: IMAGE_SCN_MEM_READ,
        }];
        let mut file = [0; 80];
        bytes::set32(&mut file, 0, 0x5028); // ILT
        bytes::set32(&mut file, 12, 0x5048); // DLL name
        bytes::set32(&mut file, 16, 0x5038); // IAT
        bytes::set64(&mut file, 40, ORDINAL_IMPORT_FLAG_64 | 1);
        bytes::set64(&mut file, 56, ORDINAL_IMPORT_FLAG_64 | 1);
        file[72] = b'x';
        let verify = |tables: &Arm64Tables| {
            verify_imports(&file, &sections, (0x5000, 40), (0x5038, 16), tables, &mut |dll, name| {
                assert_eq!(dll, b"x");
                assert!(name.is_none());
            })
        };
        assert_eq!(verify(&Arm64Tables::default()), Ok((1, 1)));
        let overlap = Arm64Tables { pdata: (0, 0), xdata: (0x503c, 0x5040) };
        assert!(matches!(verify(&overlap),
            Err(PeVerifyError::InvalidImport { what: "iat_overwrites_arm64_unwind", at: 0x5038 })));
    }

    #[test]
    fn windows_arm64_unwind_rejects_bad_function_and_record_bounds() {
        let section = |rva, offset, size, flags| VerifiedSection {
            virtual_address: rva, pointer_to_raw_data: offset, virtual_size: size,
            size_of_raw_data: size, characteristics: flags,
        };
        let mut sections = [
            section(0x1000, 32, 32, IMAGE_SCN_MEM_EXECUTE),
            section(0x2000, 0, 16, IMAGE_SCN_MEM_READ),
            section(0x3000, 16, 16, IMAGE_SCN_MEM_READ),
        ];
        let verify = |file: &[u8], secs: &[VerifiedSection]| {
            verify_exceptions(file, secs, PeArch::Aarch64, (0x2000, 16)).map(|(count, _)| count)
        };
        let mut file = [0; 64];
        for i in [0, 8] {
            bytes::set32(&mut file, i, if i == 0 { 0x1000 } else { 0x1010 });
            bytes::set32(&mut file, i + 4, if i == 0 { 0x3000 } else { 0x3008 });
            bytes::set32(&mut file, i + 16, 0x0820_0004);
            file[i + 20..i + 24].copy_from_slice(&[0xe4, 0xe3, 0xe3, 0xe3]);
        }
        assert_eq!(verify(&file, &sections), Ok(2));
        for section in [0, 1, 2] {
            for forbidden in [IMAGE_SCN_MEM_DISCARDABLE, IMAGE_SCN_MEM_WRITE] {
                let mut bad = sections;
                bad[section].characteristics |= forbidden;
                assert!(verify(&file, &bad).is_err());
            }
        }
        // A trailing packed entry cannot hide unconsumed .xdata.
        let mut packed = file;
        bytes::set32(&mut packed, 12, (4 << 2) | 1);
        assert!(verify(&packed, &sections).is_err());
        let mut shortened = sections;
        shortened[2].virtual_size = 8;
        assert_eq!(verify(&packed, &shortened), Ok(2));

        let (_, tables) = ok(verify_exceptions(&file, &sections, PeArch::Aarch64, (0x2000, 16)), "tables");
        for target in [0x2000, 0x3000] {
            let mut relocated = file;
            bytes::set32(&mut relocated, 32, target);
            bytes::set32(&mut relocated, 36, 12);
            bytes::set32(&mut relocated, 40, 0xa000); // DIR64 at offset zero, then ABSOLUTE
            assert!(matches!(
                verify_relocs(&relocated, &sections, (0x1000, 12), 0x4000, &tables),
                Err(PeVerifyError::InvalidReloc { what: "reloc_overwrites_arm64_unwind", .. })
            ));
        }
        for (off, value) in [
            (0, 0x1001), (4, 0x3003), (4, 1), (8, 0x100c), (8, 0x2000),
            (16, 0x0820_0000), (16, 0x0824_0004), (16, 0x0830_0004),
            (16, 0x0860_0004), (16, 0x0800_0004), (24, 0x0820_0005),
            (24, 0x1020_0004), (28, 0xe3e3_e3e3),
        ] {
            let mut bad = file;
            bytes::set32(&mut bad, off, value);
            assert!(matches!(verify(&bad, &sections), Err(PeVerifyError::InvalidException { .. })));
        }
        // File padding cannot supply a missing code byte or instruction.
        for i in [0, 1, 2] {
            sections[i].virtual_size -= 1;
            assert!(verify(&file, &sections).is_err());
            sections[i].virtual_size += 1;
        }
    }

    #[test]
    fn windows_arm64_unwind_rejects_bad_scope_and_opcode_boundaries() {
        // Two epilogues share add_fp, save_regp_x, save_fplr_x, end.
        let mut data = [0; 20];
        bytes::set32(&mut data, 0, 0x1080_000a);
        bytes::set32(&mut data, 4, 3);
        bytes::set32(&mut data, 8, (2 << 22) | 7);
        data[12..].copy_from_slice(&[0xe2, 2, 0xcc, 1, 0x81, 0xe4, 0xe3, 0xe3]);
        assert!(verify_arm64_xdata(&data, &[]).is_some());
        for len in 0..data.len() {
            assert!(verify_arm64_xdata(&data[..len], &[]).is_none());
        }
        for scope in [2, 6, 7, (2 << 22) | 8, (1 << 22) | 7, (2 << 22) | (1 << 18) | 7] {
            let mut bad = data;
            bytes::set32(&mut bad, 8, scope);
            assert!(verify_arm64_xdata(&bad, &[]).is_none());
        }
        for (at, byte) in [(12, 0xe5), (13, 4), (14, 0xff), (15, 2), (16, 0x89), (17, 0xe3), (19, 0)] {
            let mut bad = data;
            bad[at] = byte;
            assert!(verify_arm64_xdata(&bad, &[]).is_none());
        }
    }

    #[test]
    fn windows_arm64_unwind_matches_single_terminal_epilogues() {
        use blaze_code::a64;

        // Clang's .seh_set_fp / .seh_save_fplr_x 16 with a full .xdata record.
        let mut code = arm64_framed_main();
        let frame = [0xe1, 0x81, 0xe4, 0xe3];
        check_arm64_tables(&code, |_, data| {
            assert_eq!(bytes::get32(data, 0), 0x0820_0006);
            assert_eq!(&data[4..], &frame);
        });
        bytes::set32(&mut code, 12, a64::NOP);
        check_arm64_tables(&code, |_, data| {
            assert_eq!(bytes::get32(data, 0), 0x0860_0006);
            assert_eq!(&data[4..], &frame);
        });

        // Extra return site, noncanonical frame save, missing epilogue and truncated code.
        for (off, op) in [(8, a64::RET), (8, a64::LDP_FP_LR), (0, a64::NOP), (16, a64::NOP), (20, a64::NOP)] {
            let mut other = arm64_framed_main();
            bytes::set32(&mut other, off, op);
            assert!(!Arm64Unwind::canonical(&other, Arm64Saves::Pairs(0)));
        }
        assert!(!Arm64Unwind::canonical(&code[..15], Arm64Saves::Pairs(0)));
    }

    #[test]
    fn long_arm64_leaves_cover_the_last_instruction_without_a_gap() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let mut rows = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
            let range = PeUnwindEntry { begin_offset: 16, end_offset: 16 + (1 << 20), prolog_size: 0 };
            ok(Arm64Unwind::plan_leaf(PeArch::Aarch64, range, &mut rows), "plan ARM64 leaf");
            assert_eq!(rows.len(), 2);
            assert_eq!(rows[0].range.begin_offset, 16);
            assert_eq!(rows[0].range.end_offset, range.end_offset - 4);
            assert_eq!(rows[1].range.begin_offset, rows[0].range.end_offset);
            assert_eq!(rows[1].range.end_offset, range.end_offset);
        }
        counting.assert_empty();
    }

    #[test]
    fn windows_arm64_jit_tables_follow_the_run_view_and_validate_placed_code() {
        use blaze_code::record::Symbol;
        use blaze_code::unwind::Frame;
        use blaze_tier::record::{Emitted, encoded, read, seal};

        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let code = arm64_framed_main();
            let symbol = Symbol::of_name("hot");
            let mut emitted = Emitted::new_in(alloc);
            emitted.code.extend_from_slice(&code);
            emitted.unwind_frame = Some(Frame::PLAIN);
            let sealed = ok(seal(emitted), "seal frame");
            let bytes = encoded(&sealed, alloc);
            let record = ok(read(bytes.as_slice()), "read frame");
            let mut out = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
            for (body, table) in [(0x1000, 0x2000), (0x7000_0000, 0x3000)] {
                assert_eq!(arm64_jit_unwind(symbol, record, &code, body, table, &mut out), Ok(1));
                assert_eq!(out.len(), 16);
                assert_eq!(bytes::get32(&out, 0), body);
                assert_eq!(bytes::get32(&out, 4), table + 8);
                assert_eq!(bytes::get32(&out, 8), 0x0820_0006);
                assert_eq!(&out[12..], &[0xe1, 0x81, 0xe4, 0xe3]);
            }
            let mut bad = code;
            bytes::set32(&mut bad, 0, blaze_code::a64::NOP);
            assert_eq!(arm64_jit_unwind(symbol, record, &bad, 0x1000, 0x2000, &mut out),
                Err(PeEmitError::InvalidArm64Frame { symbol }));
            assert_eq!(arm64_jit_unwind(symbol, record, &code, 0x1000, 0x1008, &mut out),
                Err(PeEmitError::UnwindOverlap));
            assert_eq!(arm64_jit_unwind(symbol, record, &code, 0x1000, 0xffff_fff8, &mut out),
                Err(PeEmitError::ImageTooLarge));
        }
        counting.assert_empty();
    }

    #[test]
    fn windows_arm64_requires_a_local_personality_for_language_landing_pads() {
        use crate::input::{Entry, Panic, RecordFunction, RecordsProgramIn, Tier};
        use blaze_code::record::Symbol;
        use blaze_code::unwind::{Action, Frame, Row};
        use blaze_tier::record::{Emitted, encoded, read, seal};

        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        let symbol = Symbol::of_name("cleanup");
        for action in [Action::Cleanup, Action::Catch, Action::Terminate] {
            let mut emitted = Emitted::new_in(alloc);
            emitted.unwind_frame = Some(Frame::PLAIN);
            let row = Row { start: 8, len: 4, landing: 12, action };
            with alloc = alloc {
                emitted.code.extend_from_slice(&arm64_framed_main());
                emitted.unwind.push(row);
                emitted.pads.push(row.pad());
            }
            let sealed = ok(seal(emitted), "seal record with landing pad");
            let bytes = encoded(&sealed, alloc);
            let record = ok(read(bytes.as_slice()), "read landing pad");
            let member = Member { record, symbol, tier: Some(crate::input::Tier::Fast) };
            assert_eq!(Arm64Unwind::frame(&member, false), Err(PeEmitError::UnsupportedArm64LandingPad { symbol }));
            with alloc = alloc {
                let mut jit = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
                assert_eq!(
                    arm64_jit_unwind(symbol, record, record.code(), 0x1000, 0x2000, &mut jit),
                    Err(PeEmitError::UnsupportedArm64LandingPad { symbol })
                );
                assert!(jit.is_empty());
                assert_eq!(
                    arm64_jit_unwind_with_handler(symbol, record, record.code(), 0x1000, 0x2000, Some(0x800), &mut jit),
                    Ok(1)
                );
                let data = verify_arm64_xdata(&jit[8..], &[]).expect("JIT handler");
                assert_eq!(data.handler, 0x800);
                assert_eq!(data.rows.len(), 16);
                assert_eq!(bytes::get32(data.rows, 0), 0x1008);
                assert_eq!(bytes::get32(data.rows, 4), 4);
                assert_eq!(bytes::get32(data.rows, 8), 0x100c);
                assert_eq!(bytes::get32(data.rows, 12), action.code());
            }

            let personality = Symbol::of_name("rust_eh_personality");
            let mut leaf = Emitted::new_in(alloc);
            with alloc = alloc { leaf.code.extend_from_slice(&blaze_code::a64::RET.to_le_bytes()); }
            let routine = ok(seal(leaf), "seal personality");
            let body = encoded(&routine, alloc);
            let functions = [
                RecordFunction { symbol, record, tier: Tier::Fast },
                RecordFunction { symbol: personality, record: ok(read(body.as_slice()), "read personality"), tier: Tier::Fast },
            ];
            let program = RecordsProgramIn {
                name: "win_unwind", functions: &functions, data: &[], entry: Entry::RustMain { main: symbol },
                panic: Panic::Unwind, personality: Some(personality), tls: None, profile: None, natives: None,
                exports: &[], inits: &[], bootstrap_init: None, symbol_names: &[], producer: None,
            };
            let mut exe = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
            for bad in [
                RecordsProgramIn { personality: Some(symbol), ..program },
                RecordsProgramIn { panic: Panic::Abort, ..program },
                RecordsProgramIn { functions: &functions[..1], ..program },
            ] {
                with alloc = alloc {
                    assert!(crate::export_records(&bad, Platform::WindowsArm64, &mut exe).is_err());
                }
                assert!(exe.is_empty());
            }
            with alloc = alloc {
                ok(crate::export_records(&program, Platform::WindowsArm64, &mut exe), "export protected function");
            }
            ok(verify_pe32plus(&exe), "verify protected function");
            // X=1, E=1, one unwind word, one row. The landing instruction
            // follows the protected instruction even after image placement.
            let table = exe.windows(32).find(|bytes| bytes::get32(bytes, 0) == 0x0830_0006
                && bytes[4..8] == [0xe1, 0x81, 0xe4, 0xe3]).expect("protected frame");
            assert_eq!(bytes::get32(table, 12), 1);
            assert_eq!(bytes::get32(table, 20), 4);
            assert_eq!(bytes::get32(table, 24), bytes::get32(table, 16) + 4);
            assert_eq!(bytes::get32(table, 28), action.code());
        }
        counting.assert_empty();
    }

    #[test]
    fn windows_arm64_unwind_includes_variadic_argument_homes_in_caller_sp() {
        use blaze_code::{a64, record::Symbol};
        use blaze_tier::record::{Emitted, encoded, read, seal};

        let mut code = [0u8; 40];
        for (i, word) in [
            0xa9bb_7bfd, a64::MOV_FP_SP, // stp fp, lr, [sp, #-80]!; mov fp, sp
            0xa901_07a0, 0xa902_0fa2, 0xa903_17a4, 0xa904_1fa6, // x0-x7 at fp + 16..80
            0xd100_83ff, 0x9100_03bf, // sub sp, sp, #32; mov sp, fp
            0xa8c5_7bfd, a64::RET,
        ].into_iter().enumerate() {
            bytes::set32(&mut code, i * 4, word);
        }
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let mut emitted = Emitted::new_in(alloc);
            emitted.code.extend_from_slice(&code);
            let sealed = ok(seal(emitted), "seal variadic frame without a portable frame word");
            let bytes = encoded(&sealed, alloc);
            let record = ok(read(bytes.as_slice()), "read variadic frame");
            let member = Member { record, symbol: Symbol::of_name("va_start"), tier: Some(crate::input::Tier::Fast) };
            assert_eq!(Arm64Unwind::frame(&member, false), Ok(Some(Arm64Saves::Variadic)));
            // A startup thunk must always carry the expected plain frame.
            let symbol = crate::start::start_symbol("wrapper");
            let malformed = Member { record, symbol, tier: None };
            assert_eq!(Arm64Unwind::frame(&malformed, false), Err(PeEmitError::InvalidArm64Frame { symbol }));
            let mut emitted = Emitted::new_in(alloc);
            emitted.code.extend_from_slice(&code);
            emitted.unwind_frame = Some(blaze_code::unwind::Frame::PLAIN);
            let sealed = ok(seal(emitted), "seal conflicting frame word");
            let bytes = encoded(&sealed, alloc);
            let record = ok(read(bytes.as_slice()), "read conflicting frame word");
            let malformed = Member { record, ..member };
            assert_eq!(Arm64Unwind::frame(&malformed, false), Err(PeEmitError::InvalidArm64Frame { symbol: member.symbol }));
        }
        counting.assert_empty();
        check_arm64_saved_tables(&code, Arm64Saves::Variadic, |_, data| {
            assert_eq!(bytes::get32(data, 0), 0x0820_000a);
            assert_eq!(&data[4..], &[0xe1, 0x89, 0xe4, 0xe3]);
        });
        assert!(!Arm64Unwind::canonical(&code, Arm64Saves::Pairs(0)));
        for (at, wrong) in [(0, a64::STP_FP_LR), (12, a64::NOP), (32, a64::LDP_FP_LR)] {
            let mut malformed = code;
            bytes::set32(&mut malformed, at, wrong);
            assert!(!Arm64Unwind::canonical(&malformed, Arm64Saves::Variadic));
        }
    }

    #[test]
    fn windows_arm64_unwind_restores_sparse_integer_and_vector_pairs() {
        use blaze_code::a64;
        // X19/X20, X27/X28, D14/D15. The frame pointer stays at entry SP - 16.
        let saves = Arm64Saves::Pairs(0x111);
        let mut code = [0u8; 48];
        for (i, word) in [
            a64::STP_FP_LR, 0xa9bf_53f3, 0xa9bf_73fb, 0x6dbf_3fee,
            0x9100_c3fd, // add fp, sp, #48
            0xd100_83ff, // sub sp, sp, #32
            0xd100_c3bf, // sub sp, fp, #48
            0x6cc1_3fee, 0xa8c1_73fb, 0xa8c1_53f3, a64::LDP_FP_LR, a64::RET,
        ].into_iter().enumerate() {
            bytes::set32(&mut code, i * 4, word);
        }
        let frame = [0xe2, 6, 0xdb, 0x81, 0xce, 1, 0xcc, 1, 0x81, 0xe4, 0xe3, 0xe3];
        check_arm64_saved_tables(&code, saves, |_, data| {
            assert_eq!(bytes::get32(data, 0), 0x1820_000c);
            assert_eq!(&data[4..], &frame);
        });
        // An ordinary local deallocation skips the two-byte add_fp in the epilogue.
        bytes::set32(&mut code, 24, 0x9100_83ff); // add sp, sp, #32
        check_arm64_saved_tables(&code, saves, |_, data| {
            assert_eq!(bytes::get32(data, 0), 0x18a0_000c);
            assert_eq!(&data[4..], &frame);
        });
        assert!(!Arm64Unwind::canonical(&code, Arm64Saves::Pairs(0x11)));
        bytes::set32(&mut code, 36, 0xa8c1_4ff4); // reversed pair
        assert!(!Arm64Unwind::canonical(&code, saves));
    }

    #[test]
    fn windows_arm64_unwind_handles_all_nine_pairs() {
        use blaze_code::a64;
        let saves = Arm64Saves::Pairs(0x1ff);
        let mut code = [0u8; 22 * 4];
        bytes::set32(&mut code, 0, a64::STP_FP_LR);
        for bit in 0u8..9 {
            bytes::set32(&mut code, (1 + usize::from(bit)) * 4, Arm64Saves::pair_word(bit, false));
            bytes::set32(&mut code, (19 - usize::from(bit)) * 4, Arm64Saves::pair_word(bit, true));
        }
        bytes::set32(&mut code, 40, 0x9102_43fd); // add fp, sp, #144
        bytes::set32(&mut code, 80, a64::LDP_FP_LR);
        bytes::set32(&mut code, 84, a64::RET);
        check_arm64_saved_tables(&code, saves, |_, data| {
            assert_eq!(bytes::get32(data, 0), 0x30a0_0016);
            assert_eq!(&data[4..], &[
                0xe2, 18, 0xdb, 0x81, 0xdb, 1, 0xda, 0x81, 0xda, 1, 0xce, 1,
                0xcd, 0x81, 0xcd, 1, 0xcc, 0x81, 0xcc, 1, 0x81, 0xe4, 0xe3, 0xe3,
            ]);
        });
    }

    #[test]
    fn windows_arm64_unwind_uses_word_offsets_and_byte_indices() {
        use blaze_code::a64;

        let mut code = [0; 36];
        code[..24].copy_from_slice(&arm64_framed_main());
        bytes::set32(&mut code, 24, a64::LDP_FP_LR);
        bytes::set32(&mut code, 28, a64::BR_X16);
        bytes::set32(&mut code, 32, a64::NOP);
        check_arm64_tables(&code, |_, data| {
            assert_eq!(bytes::get32(data, 0), 0x0880_0009); // E=0, 2 scopes
            assert_eq!(bytes::get32(data, 4), 3); // mov sp, fp
            assert_eq!(bytes::get32(data, 8), (1 << 22) | 6); // ldp, tail branch
            assert_eq!(data[12..], [0xe1, 0x81, 0xe4, 0xe3]);
        });
        bytes::set32(&mut code, 24, a64::NOP);
        check_arm64_tables(&code, |_, data| {
            assert_eq!(bytes::get32(data, 0), 0x0840_0009); // nonterminal epilogue
            assert_eq!(bytes::get32(data, 4), 3);
        });
    }

    #[test]
    fn windows_arm64_unwind_extends_the_header_after_31_scopes() {
        use blaze_code::a64;

        let mut code = [0; 8 + 32 * 8];
        code[..8].copy_from_slice(&arm64_framed_main()[..8]);
        for pair in code[8..].chunks_exact_mut(8) {
            bytes::set32(pair, 0, a64::LDP_FP_LR);
            bytes::set32(pair, 4, a64::RET);
        }
        check_arm64_tables(&code[..8 + 31 * 8], |_, data| {
            assert_eq!(bytes::get32(data, 0), 0x0fc0_0040);
            assert_eq!(bytes::get32(data, 4), (1 << 22) | 2);
            assert_eq!(data[128..], [0xe1, 0x81, 0xe4, 0xe3]);
        });
        check_arm64_tables(&code, |_, data| {
            assert_eq!(bytes::get32(data, 0), 66);
            assert_eq!(bytes::get32(data, 4), (1 << 16) | 32);
            assert_eq!(bytes::get32(data, 8), (1 << 22) | 2);
            assert_eq!(bytes::get32(data, 8 + 31 * 4), (1 << 22) | 64);
            assert_eq!(data[136..], [0xe1, 0x81, 0xe4, 0xe3]);
            let mut bad = [0; 140];
            bad.copy_from_slice(data);
            for extension in [32, (1 << 16) | 33, (2 << 16) | 32, 0x0101_0020] {
                bytes::set32(&mut bad, 4, extension);
                assert!(verify_arm64_xdata(&bad, &[]).is_none());
            }
        });
    }

    #[test]
    fn windows_arm64_protected_fragments_split_rows_and_preserve_cross_fragment_landings() {
        use blaze_code::unwind::{Action, Frame, Row, of_rows};

        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let split = Arm64Unwind::MAX_BYTES;
            let len = split * 2 + 16;
            let personality = 0x1000 + len;
            let rows = [
                Row { start: 8, len: 4, landing: 0, action: Action::Continue },
                Row { start: split - 4, len: 8, landing: len - 12, action: Action::Catch },
                Row { start: split + 4, len: 4, landing: 8, action: Action::Cleanup },
            ];
            let unwind = ok(of_rows(Some(Frame::PLAIN), &rows, len), "validate fragmented function");
            let handler = Arm64Handler { personality, function: 0x1000, unwind, next: 0 };
            let mut file = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
            file.resize(u32_to_usize(len), 0);
            file[..8].copy_from_slice(&arm64_framed_main()[..8]);
            let mut entries = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
            let mut scopes = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
            let mut pdata = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
            let mut xdata = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
            ok(Arm64Unwind::plan_frame(&file, Arm64Saves::Pairs(0), 0, Some(handler), &mut entries, &mut scopes),
                "plan protected fragments");
            bytes::u32(&mut file, blaze_code::a64::RET);
            let leaf = PeUnwindEntry { begin_offset: len, end_offset: len + 4, prolog_size: 0 };
            ok(Arm64Unwind::plan_leaf(PeArch::Aarch64, leaf, &mut entries), "plan ARM64 leaf");
            ok(build_unwind_tables(PeArch::Aarch64, 0x1000, 0x400000, &entries, &scopes, &mut pdata, &mut xdata),
                "emit protected fragments");
            assert_eq!(pdata.len(), 32);
            assert_eq!(xdata.len(), 120); // two 2-row fragments, one empty fragment, personality
            assert_eq!(bytes::get32(&xdata, 36), 4);
            assert_eq!(bytes::get32(&xdata, 64), 0x1000 + split);
            assert_eq!(bytes::get32(&xdata, 68), 4);
            assert_eq!(bytes::get32(&xdata, 72), 0x1000 + len - 12);
            assert_eq!(bytes::get32(&xdata, 108), 0);

            let section = |rva, offset, size, flags| VerifiedSection {
                virtual_address: rva, pointer_to_raw_data: offset, virtual_size: size,
                size_of_raw_data: size, characteristics: flags,
            };
            let sections = [
                section(0x1000, 0, len + 4, IMAGE_SCN_MEM_EXECUTE),
                section(0x300000, len + 4, 32, IMAGE_SCN_MEM_READ),
                section(0x400000, len + 36, 120, IMAGE_SCN_MEM_READ),
            ];
            file.extend_from_slice(&pdata);
            let at = file.len();
            file.extend_from_slice(&xdata);
            let verify = |file: &[u8]| verify_exceptions(file, &sections, PeArch::Aarch64, (0x300000, 32))
                .map(|(count, _)| count);
            assert_eq!(verify(&file), Ok(4));
            for (off, value) in [
                (12, u32::MAX), (12, 1), (12, 3), (16, 0x1004), (20, 0), (20, 6), (24, 0x1008),
                (32, 0x1008), (36, 8), (40, 0), (40, 0x1004), (40, personality), (44, 4), (56, 0x1000),
                (64, 0x1000), (72, 0x1009), (96, 0x0800_0004), (108, 1),
            ] {
                bytes::set32(&mut file, at + off, value);
                assert!(verify(&file).is_err(), "accepted invalid handler word at {off}");
                bytes::set32(&mut file, at + off, bytes::get32(&xdata, off));
            }
            // Consistently naming a nonfunction, self or a continuation must
            // fail even if all fragments agree about the address.
            for target in [0, 0x1000, 0x1008, 0x1000 + split, personality + 1, personality + 4, 0x400000] {
                for off in [8, 56, 104] {
                    bytes::set32(&mut file, at + off, target);
                }
                assert!(verify(&file).is_err());
            }
        }
        counting.assert_empty();
    }

    #[test]
    fn windows_arm64_unwind_keeps_an_epilogue_across_the_length_limit() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let mut code = LinearGuard::new(Vec::<u8>::new(), move |v| v.drop_with(alloc));
            let split = 0x3_fffe * 4;
            code.resize(split, 0);
            code[..8].copy_from_slice(&arm64_framed_main()[..8]);
            code.extend_from_slice(&arm64_framed_main()[12..]);
            check_arm64_tables(&code, |pdata, data| {
                assert_eq!(pdata.len(), 16);
                assert_eq!(bytes::get32(pdata, 0), 0x1040);
                assert_eq!(bytes::get32(pdata, 4), 0x200000);
                assert_eq!(bytes::get32(pdata, 8), 0x1040 + 0x3_fffe * 4);
                assert_eq!(bytes::get32(pdata, 12), 0x200008);
                assert_eq!(bytes::get32(data, 0), 0x0803_fffe);
                assert_eq!(bytes::get32(data, 8), 0x0860_0003);
                assert_eq!(data[12..], [0xe5, 0xe1, 0x81, 0xe4]);
                assert!(verify_arm64_xdata(&data[8..], &[]).is_none());
                assert!(verify_arm64_xdata(&data[8..], &[0xe1, 0x89, 0xe4]).is_none());
            });
        }
        counting.assert_empty();
    }

    /// Run an exported C entry on Windows ARM64. The guest checks the argument count,
    /// vector sentinel and exact UTF-8 bytes, including an empty argument and a surrogate pair.
    #[cfg(all(windows, target_arch = "aarch64"))]
    fn run_arm64_argv_check(prog: &crate::RecordsProgramIn<'_>, alloc: Alloc<'_>) {
        use core::fmt::Write as _;
        use std::io::Write as _;
        use blaze_code::a64::{self, Reg};
        use blaze_tier::record::{Emitted, encoded, read, seal};

        let w4 = Reg::new(4);
        let code = [
            0x7100_101F, 0x5400_0321, // cmp w0, #4; b.ne fail
            0xB400_0301,              // cbz x1, fail
            0xF940_1022, 0xB500_02C2, // ldr x2, [x1, #32]; cbnz x2, fail
            0xF940_0422, 0xB940_0043, // ldr x2, [x1, #8]; ldr w3, [x2]
            a64::movz_w(w4, 0xa9c3, 0), a64::movk_w(w4, 0x7820, 1), // "é x"
            0x6B04_007F, 0x5400_0201, // cmp w3, w4; b.ne fail
            0x3940_1043, 0x3500_01C3, // ldrb w3, [x2, #4]; cbnz w3, fail
            0xF940_0822, 0x3940_0043, // ldr x2, [x1, #16]; ldrb w3, [x2]
            0x3500_0163,              // cbnz w3, fail
            0xF940_0C22, 0xB940_0043, // ldr x2, [x1, #24]; ldr w3, [x2]
            a64::movz_w(w4, 0x9ff0, 0), a64::movk_w(w4, 0x8098, 1), // U+1F600
            0x6B04_007F, 0x5400_00A1, // cmp w3, w4; b.ne fail
            0x3940_1043, 0x3500_0063, // ldrb w3, [x2, #4]; cbnz w3, fail
            a64::movz_w(Reg::new(0), 42, 0), a64::RET,
            a64::movz_w(Reg::new(0), 1, 0), a64::RET, // fail
        ];
        let mut main = Emitted::new_in(alloc);
        for word in code {
            with alloc = alloc { main.code.extend_from_slice(&word.to_le_bytes()); }
        }
        let bytes = encoded(&ok(seal(main), "seal argv main"), alloc);
        let functions = [crate::RecordFunction { record: ok(read(bytes.as_slice()), "read argv main"), ..prog.functions[0] }];
        let input = crate::RecordsProgramIn { functions: &functions, ..*prog };
        let mut image = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
        with alloc = alloc {
            ok(crate::export_records(&input, Platform::WindowsArm64, &mut image), "export argv check");
        }

        let mut name = blaze_own::FixedString::<96>::new();
        write!(&mut name, "blaze argv {}.exe", std::process::id()).expect("test executable name");
        let path = std::env::temp_dir().join(name.as_str());
        let mut file = std::fs::File::create_new(&path).expect("create argv check");
        let written = file.write_all(&image);
        drop(file);
        let status = written.and_then(|()| std::process::Command::new(&path).args(["é x", "", "\u{1f600}"]).status());
        std::fs::remove_file(&path).expect("remove argv check");
        assert_eq!(status.expect("run argv check").code(), Some(42));
    }

    // Both bstd readers need the same 20 bytes (GUID + age). The roster only reads
    // the first 64 KiB, while the running process follows the mapped RVA.
    fn check_build_id(image: &[u8], identity: &[u8; 16]) -> usize {
        let head = &image[..image.len().min(64 << 10)];
        let opt = u32_to_usize(bytes::get32(head, 0x3c)) + 24;
        let debug = opt + 112 + DIR_DEBUG * 8;
        let section = opt + OPTIONAL_HEADER_LEN;
        assert_eq!(&head[section..section + 8], b".buildid");
        let rva = bytes::get32(head, section + 12);
        let raw = u32_to_usize(bytes::get32(head, section + 20));
        assert_eq!(bytes::get32(head, debug), rva);
        assert_eq!(bytes::get32(head, debug + 4), 28);
        let record = u32_to_usize(bytes::get32(head, raw + 24));
        assert_eq!(record, raw + u32_to_usize(bytes::get32(head, raw + 20) - rva));
        assert_eq!(&head[record..record + 4], b"RSDS");
        assert_eq!(&head[record + 4..record + 20], identity);
        assert_eq!(bytes::get32(head, record + 20), 1);
        assert_eq!(head[record + 24], 0);
        raw
    }

    #[test]
    fn export_records_windows_x86_64_and_arm64_end_to_end() {
        use blaze_code::record::{Space, Symbol, Target};
        use blaze_tier::record::{Emitted, encoded, read, seal, seal_x86_64};

        use crate::input::{Data, DataPlace, DataWord, Entry, Panic, Platform, RecordFunction, RecordsProgramIn, Tier};
        use crate::export::{export_records_dylib_inner, export_records_par_vec};
        use crate::{ElfLinkMode, SequentialExportRunner};

        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let alloc = erased.handle();

        // Build a leaf x86-64 main and an ARM64 main with the standard FP/LR frame.
        let main_sym = Symbol::of_name("main");
        let ro_sym = Symbol::of_name("ro_ptr");
        let rw_sym = Symbol::of_name("rw_ptr");
        let bss_sym = Symbol::of_name("bss_buf");

        let mut x64_e = Emitted::new_in(alloc);
        with alloc = alloc {
            x64_e.code.extend_from_slice(&[0xB8, 42, 0, 0, 0, 0xC3]);
        }
        let x64_sealed = ok(seal_x86_64(x64_e), "seal x64 main");
        let x64_rec_bytes = encoded(&x64_sealed, alloc);

        let mut a64_e = Emitted::new_in(alloc);
        with alloc = alloc { a64_e.code.extend_from_slice(&arm64_framed_main()); }
        a64_e.unwind_frame = Some(blaze_code::unwind::Frame::PLAIN);
        let a64_sealed = ok(seal(a64_e), "seal a64 main");
        let a64_rec_bytes = encoded(&a64_sealed, alloc);

        let ro_words = [DataWord {
            at: 0,
            target: Some(Target { space: Space::Func, symbol: main_sym }),
            addend: 0,
        }];
        let rw_words = [DataWord {
            at: 0,
            target: Some(Target { space: Space::Static, symbol: ro_sym }),
            addend: 0,
        }];
        let zero8 = [0u8; 8];
        let data = [
            Data {
                target: Target { space: Space::Static, symbol: ro_sym },
                bytes: &[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0],
                align: 8,
                words: &ro_words,
                outside: &[],
                place: DataPlace::ReadOnly,
            },
            Data {
                target: Target { space: Space::Static, symbol: rw_sym },
                bytes: &zero8,
                align: 8,
                words: &rw_words,
                outside: &[],
                place: DataPlace::Writable,
            },
            Data {
                target: Target { space: Space::Static, symbol: bss_sym },
                bytes: &[],
                align: 16,
                words: &[],
                outside: &[],
                place: DataPlace::Zeroed { len: 64 },
            },
        ];

        for (platform, expected_arch, rec_slice) in [
            (Platform::WindowsX86_64, PeArch::X86_64, x64_rec_bytes.as_slice()),
            (Platform::WindowsArm64, PeArch::Aarch64, a64_rec_bytes.as_slice()),
        ] {
            let view = ok(read(rec_slice), "read record");
            let funcs = [RecordFunction { symbol: main_sym, record: view, tier: Tier::Optimized }];
            let prog = RecordsProgramIn {
                name: "win_smoke",
                functions: &funcs,
                data: &data,
                entry: Entry::CMain { main: main_sym },
                panic: Panic::Abort,
                personality: None,
                tls: None,
                profile: None,
                natives: None,
                exports: &[],
                inits: &[],
                bootstrap_init: None,
                symbol_names: &[],
                producer: None,
            };

            let mut exe1 = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
            let mut exe2 = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
            let write_exe = |input: &RecordsProgramIn<'_>, out: &mut Vec<u8>| {
                with alloc = alloc {
                    export_records_par_vec(
                        input, &[], None, platform, ElfLinkMode::DynamicGlibc, out, None, &[], &SequentialExportRunner,
                    )
                }
            };
            if platform == Platform::WindowsArm64 {
                let unwind = RecordsProgramIn { panic: Panic::Unwind, ..prog };
                assert!(matches!(
                    write_exe(&unwind, &mut exe1),
                    Err(ExportError::PeEmit(PeEmitError::UnsupportedArm64PanicUnwind))
                ));
                assert!(exe1.is_empty());
            }
            let (sum1, _, _) = ok(write_exe(&prog, &mut exe1), "export windows exe #1");
            let runner = crate::tests::ThreadExportRunner::new_forced(4);
            let (sum2, _, _) = with alloc = alloc {
                ok(export_records_par_vec(
                    &prog, &[], None, platform, ElfLinkMode::DynamicGlibc, &mut exe2, None, &[], &runner,
                ), "parallel Windows export")
            };
            assert!(sum1 == sum2);
            assert!(exe1.as_slice() == exe2.as_slice());
            assert!(sum1.platform == platform);
            // ARM64 also imports the wide command-line parser, conversion and storage APIs.
            let (dll_count, symbol_count) = if platform == Platform::WindowsArm64 { (2, 6) } else { (1, 1) };
            assert_eq!(sum1.imports, symbol_count);

            let facts = ok(verify_pe32plus(exe1.as_slice()), "verify windows exe");
            let opt = DOS_HEADER_AND_STUB_LEN + PE_SIG_LEN + COFF_HEADER_LEN;
            let raw = check_build_id(&exe1, &sum1.identity);
            exe2[raw + 32] ^= 1;
            assert!(matches!(verify_pe32plus(&exe2), Err(PeVerifyError::BadChecksum { .. })));
            exe2[raw + 32] ^= 1;
            for field in [12, 16, 20, 24, 28, 48, 52] {
                exe2[raw + field] ^= 1;
                assert!(matches!(verify_pe32plus(&exe2), Err(PeVerifyError::Bounds { what: "debug.codeview", .. })));
                exe2[raw + field] ^= 1;
            }
            bytes::set32(&mut exe2, opt + 112 + DIR_DEBUG * 8 + 4, 27);
            assert!(matches!(verify_pe32plus(&exe2), Err(PeVerifyError::Bounds { what: "debug.directory", .. })));

            // Swapping two u16 words preserves the old header-only identity, including
            // the folded PE checksum. The embedded GUID must still distinguish the images.
            let mut changed_data = data;
            changed_data[0].bytes = &[0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0];
            let changed = RecordsProgramIn { data: &changed_data, ..prog };
            let mut changed_exe = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
            let (changed_sum, _, _) = ok(write_exe(&changed, &mut changed_exe), "export changed Windows data");
            assert_eq!(changed_exe.len(), exe1.len());
            assert_eq!(&changed_exe[..opt + 64], &exe1[..opt + 64]);
            assert_eq!(&changed_exe[opt + 68..raw], &exe1[opt + 68..raw]);
            assert_ne!(changed_sum.identity, sum1.identity);
            assert_eq!(check_build_id(&changed_exe, &changed_sum.identity), raw);
            let reserve = if platform == Platform::WindowsArm64 { 16 << 20 } else { 1 << 20 };
            assert_eq!(bytes::get64(&exe1, opt + 72), reserve);
            assert_eq!(bytes::get64(&exe1, opt + 80), 4096);
            assert!(facts.arch == expected_arch);
            assert!(!facts.is_dll);
            assert_eq!(facts.import_dll_count, dll_count);
            assert_eq!(facts.import_symbol_count, symbol_count);
            assert!(facts.unwind_count >= 2); // main + _start
            assert!(facts.reloc_dir64_count == 2); // ro_ptr + rw_ptr
            if platform == Platform::WindowsArm64 {
                let table = DOS_HEADER_AND_STUB_LEN + PE_SIG_LEN + COFF_HEADER_LEN + OPTIONAL_HEADER_LEN;
                let section = (0..usize::from(facts.section_count))
                    .map(|i| table + i * SECTION_HEADER_LEN)
                    .find(|&at| &exe1[at..at + 8] == b".xdata\0\0")
                    .expect("ARM64 unwind section");
                let at = u32_to_usize(bytes::get32(&exe1, section + 20));
                let len = u32_to_usize(bytes::get32(&exe1, section + 8));
                let xdata = &exe1[at..at + len];
                for name in [
                    "GetCommandLineW", "shell32.dll", "CommandLineToArgvW", "LocalAlloc",
                    "WideCharToMultiByte", "LocalFree", "ExitProcess",
                ] {
                    assert!(exe1.windows(name.len()).any(|window| window == name.as_bytes()), "missing {name}");
                }
                // main restores SP from FP. _start_win_arm64 has 68 words and never returns.
                for header in [0x0820_0006, 0x0800_0044] {
                    assert!(xdata.chunks_exact(8).any(|row| {
                        bytes::get32(row, 0) == header && row[4..] == [0xe1, 0x81, 0xe4, 0xe3]
                    }));
                }
                let no_args = RecordsProgramIn { entry: Entry::RustMain { main: main_sym }, ..prog };
                let mut minimal = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
                let (summary, _, _) = ok(write_exe(&no_args, &mut minimal), "export no-argument Rust entry");
                assert_eq!(summary.imports, 1);
                assert_eq!(ok(verify_pe32plus(&minimal), "verify no-argument Rust entry").import_dll_count, 1);
                #[cfg(all(windows, target_arch = "aarch64"))]
                run_arm64_argv_check(&prog, alloc);
            }

            let mut dll = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
            let (dll_sum, _) = with alloc = alloc {
                ok(export_records_dylib_inner(
                    &prog, &[], platform, &[("blaze_entry", main_sym)], "win_smoke.dll", &mut dll, &SequentialExportRunner,
                ), "export windows dll")
            };
            assert!(dll_sum.platform == platform);
            let dll_facts = ok(verify_pe32plus(dll.as_slice()), "verify windows dll");
            check_build_id(&dll, &dll_sum.identity);
            assert!(dll_facts.arch == expected_arch);
            assert!(dll_facts.is_dll);
            assert!(dll_facts.export_count == 1);
            assert!(dll_facts.reloc_dir64_count == 2);
            if platform == Platform::WindowsArm64 {
                let locals = [Data {
                    target: Target { space: Space::Tls, symbol: Symbol::of_name("thread_counter") },
                    bytes: &[42, 0, 0, 0],
                    align: 4,
                    words: &[],
                    outside: &[],
                    place: DataPlace::Writable,
                }];
                let with_tls = RecordsProgramIn { data: &locals, ..prog };
                let mut image = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
                ok(write_exe(&with_tls, &mut image), "export Windows TLS");
                let verified = ok(verify_pe32plus(&image), "verify Windows TLS");
                assert!(verified.reloc_dir64_count == 4);
                let opt = DOS_HEADER_AND_STUB_LEN + PE_SIG_LEN + COFF_HEADER_LEN;
                let dir = opt + 112 + DIR_TLS * 8;
                assert!(bytes::get32(&image, dir) != 0);
                assert!(bytes::get32(&image, dir + 4) == 40);
                bytes::set32(&mut image, dir + 4, 32);
                assert!(matches!(verify_pe32plus(&image), Err(PeVerifyError::Bounds { what: "tls.directory", .. })));
            }
        }

        drop(x64_rec_bytes);
        drop(a64_rec_bytes);
        drop(x64_sealed);
        drop(a64_sealed);
        counting.assert_empty();
    }
}
